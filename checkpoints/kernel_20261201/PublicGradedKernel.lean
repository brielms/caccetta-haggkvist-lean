import checkpoints.kernel_20261201.kn_GradedKernelBase

/-!
# Plan A — Graded Ball Laws, `2`-Free Ball-Sum, and Pivot-Contraction CH

Public statements (unfolded in the repo's `QFree`, `ball`, and `outN` definitions) and
`#guard_msgs`-pinned axiom checks for the unconditional generic theorems proved in
`checkpoints/kernel_20261201/kn_GradedKernelBase.lean`:

1. **ABCZ harmonic potential (`abcz_harmonic_bound`):**
   Aharoni–Berger–Chudnovsky–Guo–Zerbib (2021) Theorem 2.2: every nonempty sinkless `q`-free
   digraph `W` (`1 ≤ q`) satisfies `(q + 1) / 2 ≤ ∑ x ∈ W, 1 / (d⁺_W(x) + 1)`.
2. **Linear graded ball law (`§2`, cycles allowed, zero `CHAt`):**
   - `graded_linear_T_le_3`: all `T ≤ 3`, all `ρ ≤ q`.
   - `graded_linear_T_le_4_of_q_ge_8`: all `T ≤ 4`, all `q ≥ 8`, all `ρ ≤ q`.
   - `graded_linear_rho_le_4`: all `ρ ≤ 4`, all `T ≤ q - 1`.
   - `graded_linear_of_two_rho_le`: all `2 * ρ ≤ q + 2`, all `T ≤ q - 1`.
   - `graded_linear_of_T_le_half_q_sub_sqrt`: all `ρ ≤ q` and all `T ≤ q / 2 - O(√q)`.
3. **General 1-Lipschitz non-increasing graded ball law:**
   - `graded_lipschitz_of_T_le_half_q_sub_sqrt`: arbitrary non-increasing 1-Lipschitz profile `f`
     with `f 0 ≤ q` and `T ≤ q / 2 - O(√q)`.
   - `graded_const_of_T_le_half_q_sub_sqrt`: constant-degree corollary `1 + T * r ≤ |ball_H(a, T)|`.
4. **`2`-free ball-sum inequality, cut-inequality booster, & `65/144 q² ≈ 0.4514 q²` bound:**
   - `two_free_ball_sum_le`, `two_free_layered_lower_bound`, `graded_linear_full_ge_sqrt_19_96`.
   - `two_free_cut_ball_sum_le`, `two_free_cut_lower_bound`, `two_free_cut_lower_bound_of_ge_sqrt`,
     `graded_linear_full_ge_65_144` (`65/144 q² ≈ 0.4514 q²` unconditionally in one closed-form step).
5. **Sharp un-chopped non-increasing graded ball laws at `T ≤ 3` (NO 1-Lipschitz):**
   - `graded_noninc_T_le_3_lt_q` (`f 0 ≤ q - 1`), `graded_noninc_T_le_3_sharp`
     (`f 0 ≤ q, f 1 ≤ q - 1, f 0 = q → 2 ≤ f 1`).
6. **Depth-`k` in-ball pivot contraction → asymptotic uniform CH `(1 - o(1)) q r`:**
   - `ch_pivot_contraction_bound`: `((q - q0) / (k + 1) + 1) * (1 + k * r) ≤ |W|`.
-/

namespace LeanCH.Results

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-- **ABCZ harmonic potential (Aharoni–Berger–Chudnovsky–Guo–Zerbib 2021, Thm. 2.2):**
every nonempty sinkless `q`-free digraph `W` (`1 ≤ q`) satisfies
`((q + 1 : ℕ) : ℚ) / 2 ≤ ∑ x ∈ W, (1 : ℚ) / ((outN D W x).card + 1 : ℚ)`. -/
theorem abcz_harmonic_bound {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (hfree : QFree D W q) (hne : W.Nonempty)
    (hmin : ∀ x ∈ W, 1 ≤ (outN D W x).card) :
    ((q + 1 : ℕ) : ℚ) / 2 ≤ ∑ x ∈ W, (1 : ℚ) / ((outN D W x).card + 1 : ℚ) :=
  LeanCH.Kernel.GradedLinear.abcz_harmonic_bound hq hfree hne hmin

/-- **Linear graded ball law for `T ≤ 3`** (cycles allowed, free `q, ρ`). -/
theorem graded_linear_T_le_3 {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (hTq : T ≤ q - 1) (hT3 : T ≤ 3) (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_linear_T_le_3 hρ hTq hT3 ha hfree deg

/-- **Linear graded ball law for `T ≤ 4`, `q ≥ 8`** (cycles allowed, free `q, ρ`). -/
theorem graded_linear_T_le_4_of_q_ge_8 {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hq8 : 8 ≤ q) (hρ : ρ ≤ q) (hT4 : T ≤ 4) (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_linear_T_le_4_of_q_ge_8 hq8 hρ hT4 ha hfree deg

/-- **Linear graded ball law for all `2 * ρ ≤ q + 2`** (all `T ≤ q - 1`, cycles allowed). -/
theorem graded_linear_of_two_rho_le {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (h2ρ : 2 * ρ ≤ q + 2) (hTq : T ≤ q - 1)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_linear_of_two_rho_le hρ h2ρ hTq ha hfree deg

/-- **Linear graded ball law for all `ρ ≤ q` and `T ≤ q / 2 - O(√q)`** (cycles allowed). -/
theorem graded_linear_of_T_le_half_q_sub_sqrt {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (hTq : T ≤ q - 1) (hG : 2 * T + 5 ≤ q)
    (hquad : 8 * (q + 3) < (q + 5 - 2 * T) * (q + 5 - 2 * T))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_linear_of_T_le_half_q_sub_sqrt hρ hTq hG hquad ha hfree deg

/-- **General 1-Lipschitz non-increasing graded ball law for `T ≤ q / 2 - O(√q)`**
(cycles allowed, zero extra cap beyond `f 0 ≤ q`). -/
theorem graded_lipschitz_of_T_le_half_q_sub_sqrt {D : CH.Digraph} {H : Finset ℕ} {q a T : ℕ}
    {f : ℕ → ℕ}
    (hf_anti : ∀ i, i + 1 < T → f (i + 1) ≤ f i)
    (hf_lip : ∀ i, i + 1 < T → f i ≤ f (i + 1) + 1)
    (hf0 : f 0 ≤ q) (hTq : T ≤ q - 1) (hG : 2 * T + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * T) * (q + 5 - 2 * T))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_lipschitz_of_T_le_half_q_sub_sqrt
    hf_anti hf_lip hf0 hTq hG hquad ha hfree deg

/-- **Constant-degree ball growth `1 + T * r ≤ |ball_H(a, T)|` for `r ≤ q`, `T ≤ q / 2 - O(√q)`.** -/
theorem graded_const_of_T_le_half_q_sub_sqrt {D : CH.Digraph} {H : Finset ℕ} {q r a T : ℕ}
    (hr : r ≤ q) (hTq : T ≤ q - 1) (hG : 2 * T + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * T) * (q + 5 - 2 * T))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, r ≤ (outN D H x).card) :
    1 + T * r ≤ (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_const_of_T_le_half_q_sub_sqrt hr hTq hG hquad ha hfree deg

/-- **Universal `2`-free ball-sum inequality:** for `2 * m ≤ q` and `QFree D W q`,
`2 * ∑ x ∈ W, (ball D W x m).card ≤ W.card * (W.card + 1)`. -/
theorem two_free_ball_sum_le {D : CH.Digraph} {W : Finset ℕ} {q m : ℕ}
    (h2m : 2 * m ≤ q) (hfree : QFree D W q) :
    2 * ∑ x ∈ W, (ball D W x m).card ≤ W.card * (W.card + 1) :=
  LeanCH.Kernel.GradedLinear.two_free_ball_sum_le h2m hfree

/-- **Universal layered `2`-free booster** (iterable; applies to both linear and multi-exit profiles). -/
theorem two_free_layered_lower_bound {D : CH.Digraph} {H : Finset ℕ} {q a m M T : ℕ}
    {A_lb g : ℕ → ℕ}
    (h2m : 2 * m ≤ q) (hMT : M ≤ T) (ha : a ∈ H) (hfree : QFree D H q)
    (hA_lb : ∀ k ≤ M, A_lb k ≤ (ball D H a k).card)
    (hg_anti : ∀ k < M, g (k + 1) ≤ g k)
    (hg_lb : ∀ i ≤ M, ∀ x ∈ ball D H a i, g i ≤ (ball D (ball D H a T) x m).card) :
    2 * (A_lb M * g M + ∑ k ∈ range M, A_lb k * (g k - g (k + 1))) ≤
      (ball D H a T).card * ((ball D H a T).card + 1) :=
  LeanCH.Kernel.GradedLinear.two_free_layered_lower_bound h2m hMT ha hfree hA_lb hg_anti hg_lb

/-- **Unconditional `√(19/96) q² ≈ 0.4449 q²` full-radius graded ball bound (`ρ = q, T = q - 1`).** -/
theorem graded_linear_full_ge_sqrt_19_96 {D : CH.Digraph} {H : Finset ℕ} {q a R : ℕ}
    (hR : 2 * R + 5 ≤ q)
    (hquad : 8 * (q + 3) < (q + 5 - 2 * R) * (q + 5 - 2 * R))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < q - 1, ∀ x ∈ ball D H a t, q - t ≤ (outN D H x).card) :
    R * R * (12 * q * q + 7 * R * R - 18 * q * R) ≤
      6 * (ball D H a (q - 1)).card * ((ball D H a (q - 1)).card + 1) :=
  LeanCH.Kernel.GradedLinear.graded_linear_full_ge_sqrt_19_96 hR hquad ha hfree deg

/-- **Asymptotic uniform Caccetta–Häggkvist via iterated depth-`k` pivot contraction:**
`((q - q0) / (k + 1) + 1) * (1 + k * r) ≤ W.card` (`(1 - o(1)) q r` as `q → ∞`). -/
theorem ch_pivot_contraction_bound {q0 r k : ℕ}
    (hr1 : 1 ≤ r) (hrq0 : r ≤ q0) (hQ0 : 2 * k + 5 ≤ q0)
    (hquad0 : 16 * (q0 + 3) < (q0 + 5 - 2 * k) * (q0 + 5 - 2 * k))
    {q : ℕ} (hq0 : q0 ≤ q) (D : CH.Digraph) (W : Finset ℕ)
    (hne : W.Nonempty) (hfree : QFree D W q) (hmin : ∀ x ∈ W, r ≤ (outN D W x).card) :
    ((q - q0) / (k + 1) + 1) * (1 + k * r) ≤ W.card :=
  LeanCH.Kernel.GradedLinear.ch_pivot_contraction_bound hr1 hrq0 hQ0 hquad0 q hq0 D W hne hfree hmin

/-- **Cut-split `2`-free ball-sum inequality:** for `2 * m ≤ q`, `QFree D W q`, and `P ⊆ W`,
`2 * ∑ x ∈ P, (ball D W x m).card + P.card * (P.card - 1) ≤ 2 * P.card * W.card`. -/
theorem two_free_cut_ball_sum_le {D : CH.Digraph} {W P : Finset ℕ} {q m : ℕ}
    (h2m : 2 * m ≤ q) (hfree : QFree D W q) (hPW : P ⊆ W) :
    2 * ∑ x ∈ P, (ball D W x m).card + P.card * (P.card - 1) ≤ 2 * P.card * W.card :=
  LeanCH.Kernel.GradedLinear.two_free_cut_ball_sum_le h2m hfree hPW

/-- **Universal cut-inequality `2`-free booster** (strictly dominates unweighted `2`-free at every cut `M`). -/
theorem two_free_cut_lower_bound {D : CH.Digraph} {H : Finset ℕ} {q a m M T : ℕ}
    {A_lb g : ℕ → ℕ}
    (h2m : 2 * m ≤ q) (hMT : M ≤ T) (ha : a ∈ H) (hfree : QFree D H q)
    (hA_lb : ∀ k < M, A_lb k ≤ (ball D H a k).card)
    (hg_anti : ∀ k < M, g (k + 1) ≤ g k)
    (hg_lb : ∀ i ≤ M, ∀ x ∈ ball D H a i, g i ≤ (ball D (ball D H a T) x m).card) :
    2 * (∑ k ∈ range M, A_lb k * (g k - g (k + 1))) +
        (ball D H a M).card * (2 * g M + ((ball D H a M).card - 1)) ≤
      2 * (ball D H a M).card * (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.two_free_cut_lower_bound h2m hMT ha hfree hA_lb hg_anti hg_lb

/-- **Minimized cut-inequality booster (`2 * S ≤ A_M²` regime, eliminating unknown `N₁`).** -/
theorem two_free_cut_lower_bound_of_ge_sqrt {D : CH.Digraph} {H : Finset ℕ} {q a m M T : ℕ}
    {A_lb g : ℕ → ℕ}
    (h2m : 2 * m ≤ q) (hMT : M ≤ T) (ha : a ∈ H) (hfree : QFree D H q)
    (hA_lb : ∀ k ≤ M, A_lb k ≤ (ball D H a k).card)
    (hg_anti : ∀ k < M, g (k + 1) ≤ g k)
    (hg_lb : ∀ i ≤ M, ∀ x ∈ ball D H a i, g i ≤ (ball D (ball D H a T) x m).card)
    (hsqrt : 2 * (∑ k ∈ range M, A_lb k * (g k - g (k + 1))) ≤ A_lb M * A_lb M) :
    2 * (∑ k ∈ range M, A_lb k * (g k - g (k + 1))) + A_lb M * (2 * g M + (A_lb M - 1)) ≤
      2 * A_lb M * (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.two_free_cut_lower_bound_of_ge_sqrt h2m hMT ha hfree hA_lb hg_anti hg_lb hsqrt

/-- **Unconditional `65 / 144 q² ≈ 0.4514 q²` full-radius graded ball bound (`ρ = q, T = q - 1`).** -/
theorem graded_linear_full_ge_65_144 {D : CH.Digraph} {H : Finset ℕ} {q a R : ℕ}
    (hR : 2 * R + 5 ≤ q)
    (hquad : 8 * (q + 3) < (q + 5 - 2 * R) * (q + 5 - 2 * R))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < q - 1, ∀ x ∈ ball D H a t, q - t ≤ (outN D H x).card) :
    R * R * (36 * q * q + 17 * R * R - 48 * q * R) ≤
      24 * (1 + ∑ j ∈ range R, (q - j)) * (ball D H a (q - 1)).card :=
  LeanCH.Kernel.GradedLinear.graded_linear_full_ge_65_144 hR hquad ha hfree deg

/-- **Un-chopped non-increasing graded ball law at `T ≤ 3` (`f 0 ≤ q - 1`, NO 1-Lipschitz).** -/
theorem graded_noninc_T_le_3_lt_q {D : CH.Digraph} {H : Finset ℕ} {q a T : ℕ} {f : ℕ → ℕ}
    (hf_anti : ∀ i, i + 1 < T → f (i + 1) ≤ f i)
    (hf0 : f 0 ≤ q - 1) (hTq : T ≤ q - 1) (hT3 : T ≤ 3)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_noninc_T_le_3_lt_q hf_anti hf0 hTq hT3 ha hfree deg

/-- **Sharp non-increasing graded ball law at `T ≤ 3` (`f 0 ≤ q, f 1 ≤ q - 1, f 0 = q → 2 ≤ f 1`, NO 1-Lipschitz).** -/
theorem graded_noninc_T_le_3_sharp {D : CH.Digraph} {H : Finset ℕ} {q a T : ℕ} {f : ℕ → ℕ}
    (hf_anti : ∀ i, i + 1 < T → f (i + 1) ≤ f i)
    (hf0 : f 0 ≤ q) (hf1 : T = 3 → f 1 ≤ q - 1) (hno1 : T = 3 → f 0 = q → 2 ≤ f 1)
    (hTq : T ≤ q - 1) (hT3 : T ≤ 3)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_noninc_T_le_3_sharp hf_anti hf0 hf1 hno1 hTq hT3 ha hfree deg

/-- **Layer-restricted `2`-free pincer (`B_W(x, m) ⊆ B_{min(T, i + m)}(a)`):**
tight on `Core(q, q, q - 1)` (`27/384 + 11/384 = 38/384`), breaking past the `0.4621 q²` unweighted ceiling. -/
theorem two_free_layer_restricted_bound {D : CH.Digraph} {H : Finset ℕ} {q a m M T : ℕ}
    (h2m : 2 * m ≤ q) (hmM : m ≤ M) (hMT : M ≤ T) (ha : a ∈ H) (hfree : QFree D H q) :
    2 * ∑ x ∈ ball D H a M, (ball D (ball D H a T) x m).card ≤
      (ball D H a M).card * ((ball D H a M).card + 1) +
        2 * ∑ i ∈ Icc 1 M,
          ((ball D H a i).card - (ball D H a (i - 1)).card) *
            ((ball D H a (min T (i + m))).card - (ball D H a M).card) :=
  LeanCH.Kernel.GradedLinear.two_free_layer_restricted_bound h2m hmM hMT ha hfree

/-- **SCC-hybrid `2`-free ball-sum inequality:** strictly upgrades `two_free_ball_sum_le` to
unrestricted reachability outside each vertex's own strongly connected component. -/
theorem two_free_scc_hybrid_bound {D : CH.Digraph} {W : Finset ℕ} {q m : ℕ}
    (h2m : 2 * m ≤ q) (hfree : QFree D W q) :
    2 * ∑ x ∈ W, (LeanCH.Kernel.GradedLinear.hybridBall D W m x).card ≤ W.card * (W.card + 1) :=
  LeanCH.Kernel.GradedLinear.two_free_scc_hybrid_bound h2m hfree

/-- **Unconditional open-ball Section 12 ODE step (`A'(t) + A(t) ≥ f(t)`):**
links `ball_growth_step` to `ch_pivot_contraction_bound` to prevent empty/thin mid-layers. -/
theorem open_ball_layer_growth_of_pivot_ch {D : CH.Digraph} {H : Finset ℕ} {q q0 s a k fk : ℕ}
    (hq0 : q0 ≤ q) (hQ0 : 2 * s + 5 ≤ q0)
    (hquad0 : 16 * (q0 + 3) < (q0 + 5 - 2 * s) * (q0 + 5 - 2 * s))
    (ha : a ∈ H) (hfree : QFree D H q)
    (hdeg : ∀ x ∈ ball D H a k, fk ≤ (outN D H x).card)
    (hd1 : 1 ≤ fk - (ball D H a (k + 1) \ ball D H a k).card)
    (hdq0 : fk - (ball D H a (k + 1) \ ball D H a k).card ≤ q0) :
    ((q - q0) / (s + 1) + 1) * (1 + s * (fk - (ball D H a (k + 1) \ ball D H a k).card)) ≤
      (ball D H a k).card :=
  LeanCH.Kernel.GradedLinear.open_ball_layer_growth_of_pivot_ch hq0 hQ0 hquad0 ha hfree hdeg hd1 hdq0

/-- **Diagonal `f 0 = f 1 = q`, `d = 1` elimination (`|W'| ≥ 2 * q + 1`).** -/
theorem sl0_t2_f0_eq_q_eq_f1_d1 {D : CH.Digraph} {W' X : Finset ℕ} {q : ℕ}
    (hq : 4 ≤ q) (hfree : QFree D W' q)
    (hXsub : X ⊆ W') (hXcard : q ≤ X.card)
    (hXdeg : ∀ x ∈ X, q ≤ (outN D W' x).card)
    (hmin : ∀ y ∈ W', 1 ≤ (outN D W' y).card) :
    2 * q + 1 ≤ W'.card :=
  LeanCH.Kernel.GradedLinear.sl0_t2_f0_eq_q_eq_f1_d1 hq hfree hXsub hXcard hXdeg hmin

/-- **Vertex blow-up transfer (`blowup_minOut_transfer`):** lifts any weighted out-dominating
function `∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v` (`1 ≤ M`) to a `q`-free digraph of order `∑ w`
with uniform minimum out-degree `≥ M`. -/
theorem blowup_minOut_transfer {D : CH.Digraph} {W : Finset ℕ} {q M : ℕ} {w : ℕ → ℕ}
    (hM : 1 ≤ M) (hWne : W.Nonempty) (hfree : QFree D W q)
    (hdom : ∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v) :
    ∃ (DB : CH.Digraph) (VB : Finset ℕ),
      VB.Nonempty ∧ QFree DB VB q ∧
      (∀ x ∈ VB, M ≤ (outN DB VB x).card) ∧
      VB.card = ∑ v ∈ W, w v :=
  LeanCH.Kernel.GradedLinear.blowup_minOut_transfer hM hWne hfree hdom

/-- **CH ⇒ strict fractional out-domination (`γ*_strict(W) > q`):** under `CHAt q M`,
`q * M + 1 ≤ ∑ v ∈ W, w v`. -/
theorem blowup_ch_implies_weighted_dom_gt {D : CH.Digraph} {W : Finset ℕ} {q M : ℕ} {w : ℕ → ℕ}
    (hCH : LeanCH.Kernel.GradedLinear.CHAt q M) (hM : 1 ≤ M) (hWne : W.Nonempty)
    (hfree : QFree D W q) (hdom : ∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v) :
    q * M + 1 ≤ ∑ v ∈ W, w v :=
  LeanCH.Kernel.GradedLinear.blowup_ch_implies_weighted_dom_gt hCH hM hWne hfree hdom

/-- **Unconditional asymptotic fractional out-domination (`γ*_strict(W) ≥ (1 - o(1)) q`)**
via vertex blow-up + Section 12 pivot contraction. -/
theorem blowup_unconditional_weighted_dom_pivot {D : CH.Digraph} {W : Finset ℕ} {q q0 s M : ℕ}
    {w : ℕ → ℕ}
    (hM1 : 1 ≤ M) (hMq0 : M ≤ q0) (hQ0 : 2 * s + 5 ≤ q0)
    (hquad0 : 16 * (q0 + 3) < (q0 + 5 - 2 * s) * (q0 + 5 - 2 * s))
    (hq0 : q0 ≤ q) (hWne : W.Nonempty) (hfree : QFree D W q)
    (hdom : ∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v) :
    ((q - q0) / (s + 1) + 1) * (1 + s * M) ≤ ∑ v ∈ W, w v :=
  LeanCH.Kernel.GradedLinear.blowup_unconditional_weighted_dom_pivot
    hM1 hMq0 hQ0 hquad0 hq0 hWne hfree hdom

/-- **Power-graph blow-up fractional `k`-ball domination (`γ*_strict(W^{(k)}) > ⌊q/k⌋`).** -/
theorem power_blowup_ch_implies_weighted_dom_gt {D : CH.Digraph} {W : Finset ℕ} {q k M : ℕ}
    {w : ℕ → ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hCH : LeanCH.Kernel.GradedLinear.CHAt (q / k) M)
    (hWne : W.Nonempty) (hfree : QFree D W q)
    (hdom : ∀ u ∈ W, M ≤ ∑ v ∈ (ball D W u k).erase u, w v) :
    (q / k) * M + 1 ≤ ∑ v ∈ W, w v :=
  LeanCH.Kernel.GradedLinear.power_blowup_ch_implies_weighted_dom_gt hk hM hCH hWne hfree hdom

/-- **Unconditional graded boundary-bleed `B_K` theorem:** couples the boundary exit bleed
`|L_{K+1}|` directly into the 1-Lipschitz inner envelope inside `ball D H a K`
(pushes unconditional open constant-degree balls to `0.8882 q·v` and flat `v = 0.50` to `0.4476 q·r`). -/
theorem graded_boundary_bleed_bound {D : CH.Digraph} {H : Finset ℕ} {q a K m : ℕ}
    {f A_lb : ℕ → ℕ}
    (hf_anti : ∀ i j, i ≤ j → f j ≤ f i)
    (hf_lip : ∀ i, f i ≤ f (i + 1) + 1)
    (hf0 : f 0 ≤ q) (hmq : m ≤ q - 1) (hG : 2 * m + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * m) * (q + 5 - 2 * m))
    (ha : a ∈ H) (hfree : QFree D H q)
    (hdeg : ∀ i ≤ K, ∀ x ∈ ball D H a i, f i ≤ (outN D H x).card)
    (hA_lb : ∀ k ≤ K, A_lb k ≤ (ball D H a k).card) :
    let dK := f K - (ball D H a (K + 1) \ ball D H a K).card
    let g : ℕ → ℕ := fun i => 1 + ∑ s ∈ range m, min (f (min K (i + s))) (dK + (K - (i + s)))
    2 * (A_lb K * g K + ∑ k ∈ range K, A_lb k * (g k - g (k + 1))) ≤
      (ball D H a K).card * ((ball D H a K).card + 1) :=
  LeanCH.Kernel.GradedLinear.graded_boundary_bleed_bound
    hf_anti hf_lip hf0 hmq hG hquad ha hfree hdeg hA_lb

/-- **Unconditional `3/4 q r` open constant-degree ball growth (`2 + (R + T) * r ≤ 2 * |B_T(a)|`).**
At `T = 2 * R ≈ q - 1`, beats the `(1 - e⁻¹) ≈ 0.6321 q r` full-`CHAt` open-ball ODE by `+11.8` pp. -/
theorem graded_const_ge_mid {D : CH.Digraph} {H : Finset ℕ} {q r a R T : ℕ}
    (hr : r ≤ q) (hRT : R ≤ T) (hT2R : T ≤ 2 * R) (hTq : T ≤ q - 1)
    (hG : 2 * R + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * R) * (q + 5 - 2 * R))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, r ≤ (outN D H x).card) :
    2 + (R + T) * r ≤ 2 * (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_const_ge_mid hr hRT hT2R hTq hG hquad ha hfree deg

/-- **Unconditional `19/24 q r ≈ 0.7917 q r` open constant-degree ball bound (`T = q - 1`).**
Exact closed-form polynomial bound achieving `19/24 q r - O(r √q)` at `K = 2 * R / 3`. -/
theorem graded_const_full_ge_19_24 {D : CH.Digraph} {H : Finset ℕ} {q r a R K : ℕ}
    (hr : r ≤ q) (hKR : 3 * K ≤ 2 * R)
    (hG : 2 * R + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * R) * (q + 5 - 2 * R))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < q - 1, ∀ x ∈ ball D H a t, r ≤ (outN D H x).card) :
    let N1 := 1 + ((2 * R + K) * r) / 2
    r * (2 * K + r * (4 * R * K + K * (K - 1))) +
        2 * N1 * (2 * (1 + (R - K) * r) + (N1 - 1)) ≤
      4 * N1 * (ball D H a (q - 1)).card :=
  LeanCH.Kernel.GradedLinear.graded_const_full_ge_19_24 hr hKR hG hquad ha hfree deg

/-- **Complete non-increasing `T ≤ 2` ball law (`f 0 ≤ q`, including `f 0 = f 1 = q`).** -/
theorem graded_noninc_T_le_2_complete {D : CH.Digraph} {H : Finset ℕ} {q a T : ℕ} {f : ℕ → ℕ}
    (hf_anti : ∀ i, i + 1 < T → f (i + 1) ≤ f i)
    (hf0 : f 0 ≤ q) (hTq : T ≤ q - 1) (hT2 : T ≤ 2)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card :=
  LeanCH.Kernel.GradedLinear.graded_noninc_T_le_2_complete hf_anti hf0 hTq hT2 ha hfree deg

/-- **Diagonal `f 0 = f 1 = q`, `f 2 ≤ 1` closure at `T = 3` (`4 ≤ q`).** -/
theorem graded_noninc_T_le_3_diag_f2_le_1 {D : CH.Digraph} {H : Finset ℕ} {q a f2 : ℕ}
    (hq : 4 ≤ q) (hf2 : f2 ≤ 1) (ha : a ∈ H) (hfree : QFree D H q)
    (deg0 : q ≤ (outN D H a).card)
    (deg1 : ∀ x ∈ ball D H a 1, q ≤ (outN D H x).card)
    (deg2 : ∀ x ∈ ball D H a 2, f2 ≤ (outN D H x).card) :
    1 + q + q + f2 ≤ (ball D H a 3).card :=
  LeanCH.Kernel.GradedLinear.graded_noninc_T_le_3_diag_f2_le_1 hq hf2 ha hfree deg0 deg1 deg2

end LeanCH.Results

/-- info: 'LeanCH.Results.abcz_harmonic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.abcz_harmonic_bound
/-- info: 'LeanCH.Results.graded_linear_T_le_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_linear_T_le_3
/-- info: 'LeanCH.Results.graded_linear_T_le_4_of_q_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_linear_T_le_4_of_q_ge_8
/-- info: 'LeanCH.Results.graded_linear_of_two_rho_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_linear_of_two_rho_le
/-- info: 'LeanCH.Results.graded_linear_of_T_le_half_q_sub_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_linear_of_T_le_half_q_sub_sqrt
/-- info: 'LeanCH.Results.graded_lipschitz_of_T_le_half_q_sub_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_lipschitz_of_T_le_half_q_sub_sqrt
/-- info: 'LeanCH.Results.graded_const_of_T_le_half_q_sub_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_const_of_T_le_half_q_sub_sqrt
/-- info: 'LeanCH.Results.two_free_ball_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.two_free_ball_sum_le
/-- info: 'LeanCH.Results.two_free_layered_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.two_free_layered_lower_bound
/-- info: 'LeanCH.Results.graded_linear_full_ge_sqrt_19_96' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_linear_full_ge_sqrt_19_96
/-- info: 'LeanCH.Results.ch_pivot_contraction_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_pivot_contraction_bound
/-- info: 'LeanCH.Results.two_free_cut_ball_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.two_free_cut_ball_sum_le
/-- info: 'LeanCH.Results.two_free_cut_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.two_free_cut_lower_bound
/-- info: 'LeanCH.Results.two_free_cut_lower_bound_of_ge_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.two_free_cut_lower_bound_of_ge_sqrt
/-- info: 'LeanCH.Results.graded_linear_full_ge_65_144' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_linear_full_ge_65_144
/-- info: 'LeanCH.Results.graded_noninc_T_le_3_lt_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_noninc_T_le_3_lt_q
/-- info: 'LeanCH.Results.graded_noninc_T_le_3_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_noninc_T_le_3_sharp
/-- info: 'LeanCH.Results.two_free_layer_restricted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.two_free_layer_restricted_bound
/-- info: 'LeanCH.Results.two_free_scc_hybrid_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.two_free_scc_hybrid_bound
/-- info: 'LeanCH.Results.open_ball_layer_growth_of_pivot_ch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.open_ball_layer_growth_of_pivot_ch
/-- info: 'LeanCH.Results.sl0_t2_f0_eq_q_eq_f1_d1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.sl0_t2_f0_eq_q_eq_f1_d1
/-- info: 'LeanCH.Results.blowup_minOut_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.blowup_minOut_transfer
/-- info: 'LeanCH.Results.blowup_ch_implies_weighted_dom_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.blowup_ch_implies_weighted_dom_gt
/-- info: 'LeanCH.Results.blowup_unconditional_weighted_dom_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.blowup_unconditional_weighted_dom_pivot
/-- info: 'LeanCH.Results.power_blowup_ch_implies_weighted_dom_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.power_blowup_ch_implies_weighted_dom_gt
/-- info: 'LeanCH.Results.graded_boundary_bleed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_boundary_bleed_bound
/-- info: 'LeanCH.Results.graded_const_ge_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_const_ge_mid
/-- info: 'LeanCH.Results.graded_const_full_ge_19_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_const_full_ge_19_24
/-- info: 'LeanCH.Results.graded_noninc_T_le_2_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_noninc_T_le_2_complete
/-- info: 'LeanCH.Results.graded_noninc_T_le_3_diag_f2_le_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.graded_noninc_T_le_3_diag_f2_le_1
