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
4. **`2`-free ball-sum inequality & `√(19/96) q² ≈ 0.4449 q²` full-radius bound:**
   - `two_free_ball_sum_le`, `two_free_layered_lower_bound`, `graded_linear_full_ge_sqrt_19_96`.
5. **Depth-`k` in-ball pivot contraction → asymptotic uniform CH `(1 - o(1)) q r`:**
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
