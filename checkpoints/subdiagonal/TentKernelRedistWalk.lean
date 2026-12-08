import checkpoints.subdiagonal.TentKernelWalk
import checkpoints.subdiagonal.TentKernelRedist

/-!
# Tent kernel with redistribution on punctured balls
(`checkpoints/subdiagonal/TentKernelRedistWalk.lean`)

Instantiates `TentKernelRedist` with the ball family `puncture D V`.

* `tent_uniform_walk_order_redist`: uniform window `a, …, a + m - 1`, `q = 2a + m + 1`, any `g`.
* `tent_even_walk_order_redist`: even `q = 2a + 2`, weights `(2/3, 1/3)` on radii `(a, a + 1)`.
* `tent_odd_walk_order_redist`: odd `q = 2b + 1`, the pair `(b, b + 1)`.
* `tent_even_slack_order`, `tent_odd_slack_order`: slack profiles (ball excess, missing tilt,
  redistribution, one budget inequality per vertex) give `q r < |V|`.

No out-regularity, no conservation hypothesis, no logarithm in any hypothesis.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal

/-- Uniform window with redistribution, margin form against `q r`. -/
theorem tent_uniform_walk_order_redist {D : CH.Digraph} {V : Finset ℕ} {q a m r : ℕ}
    {ψ g : ℕ → ℝ}
    (hm : 0 < m) (hq : q = 2 * a + m + 1) (ne : V.Nonempty) (free : QFree D V q)
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < ∑ i ∈ range m, ∑ u ∈ puncture D V v (a + i), ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * ((m : ℝ) * (((q * r : ℕ) : ℝ) - 1) -
          ∑ i ∈ range m, ((puncture D V v (a + 2 + i)).card : ℝ)) +
        (∑ i ∈ range m, ∑ u ∈ puncture D V v (a + i), ψ u) * g v <
      ∑ i ∈ range m, ∑ u ∈ puncture D V v (a + i), ψ u * (1 + g u)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVcard
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine tent_uniform_no_host_redist (V := V) (Pk := fun k v => puncture D V v k) (ψ := ψ)
    (g := g) hm hq (fun k v hv => puncture_sub hv)
    (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2) hψ hZ (fun v hv => ?_)
  have hmV := mul_le_mul_of_nonneg_left hVR hmR
  have hmono := mul_le_mul_of_nonneg_left
    (show (m : ℝ) * ((V.card : ℝ) - 1) -
        ∑ i ∈ range m, ((puncture D V v (a + 2 + i)).card : ℝ) ≤
      (m : ℝ) * (((q * r : ℕ) : ℝ) - 1) -
        ∑ i ∈ range m, ((puncture D V v (a + 2 + i)).card : ℝ) by linarith only [hmV])
    (hψ v hv).le
  have hmar := hmargin v hv
  show ψ v * ((m : ℝ) * ((V.card : ℝ) - 1) -
        ∑ i ∈ range m, ((puncture D V v (a + 2 + i)).card : ℝ)) +
      (∑ i ∈ range m, ∑ u ∈ puncture D V v (a + i), ψ u) * g v <
    ∑ i ∈ range m, ∑ u ∈ puncture D V v (a + i), ψ u * (1 + g u)
  linarith only [hmono, hmar]

/-- Even `q = 2a + 2`, weights `(2/3, 1/3)` on walk radii `(a, a + 1)`, with redistribution. -/
theorem tent_even_walk_order_redist {D : CH.Digraph} {V : Finset ℕ} {q a r : ℕ}
    {ψ g : ℕ → ℝ}
    (hq : q = 2 * a + 2) (ne : V.Nonempty) (free : QFree D V q)
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < 2 * ∑ u ∈ puncture D V v a, ψ u + ∑ u ∈ puncture D V v (a + 1), ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * (3 * (((q * r : ℕ) : ℝ) - 1) - 2 * ((puncture D V v (a + 2)).card : ℝ) -
          ((puncture D V v (a + 1)).card : ℝ)) +
        (2 * ∑ u ∈ puncture D V v a, ψ u + ∑ u ∈ puncture D V v (a + 1), ψ u) * g v <
      2 * ∑ u ∈ puncture D V v a, ψ u * (1 + g u) +
        ∑ u ∈ puncture D V v (a + 1), ψ u * (1 + g u)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVcard
  refine tent_even_no_host_redist (V := V) (Pk := fun k v => puncture D V v k) (ψ := ψ)
    (g := g) hq (fun k v hv => puncture_sub hv)
    (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2) hψ hZ (fun v hv => ?_)
  have hmono := mul_le_mul_of_nonneg_left
    (show 3 * ((V.card : ℝ) - 1) - 2 * ((puncture D V v (a + 2)).card : ℝ) -
        ((puncture D V v (a + 1)).card : ℝ) ≤
      3 * (((q * r : ℕ) : ℝ) - 1) - 2 * ((puncture D V v (a + 2)).card : ℝ) -
        ((puncture D V v (a + 1)).card : ℝ) by linarith only [hVR])
    (hψ v hv).le
  have hmar := hmargin v hv
  show ψ v * (3 * ((V.card : ℝ) - 1) - 2 * ((puncture D V v (a + 2)).card : ℝ) -
        ((puncture D V v (a + 1)).card : ℝ)) +
      (2 * ∑ u ∈ puncture D V v a, ψ u + ∑ u ∈ puncture D V v (a + 1), ψ u) * g v <
    2 * ∑ u ∈ puncture D V v a, ψ u * (1 + g u) +
      ∑ u ∈ puncture D V v (a + 1), ψ u * (1 + g u)
  linarith only [hmono, hmar]

/-- Odd `q = 2b + 1`, the pair `(b, b + 1)`, with redistribution. -/
theorem tent_odd_walk_order_redist {D : CH.Digraph} {V : Finset ℕ} {q b r : ℕ}
    {ψ g : ℕ → ℝ}
    (hq : q = 2 * b + 1) (ne : V.Nonempty) (free : QFree D V q)
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ puncture D V v b, ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * (((q * r : ℕ) : ℝ) - 1 - ((puncture D V v (b + 1)).card : ℝ)) +
        (∑ u ∈ puncture D V v b, ψ u) * g v <
      ∑ u ∈ puncture D V v b, ψ u * (1 + g u)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVcard
  refine tent_odd_no_host_redist (V := V) (Pk := fun k v => puncture D V v k) (ψ := ψ)
    (g := g) hq (fun k v hv => puncture_sub hv)
    (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2) hψ hZ (fun v hv => ?_)
  have hmono := mul_le_mul_of_nonneg_left
    (show (V.card : ℝ) - 1 - ((puncture D V v (b + 1)).card : ℝ) ≤
      ((q * r : ℕ) : ℝ) - 1 - ((puncture D V v (b + 1)).card : ℝ) by linarith only [hVR])
    (hψ v hv).le
  have hmar := hmargin v hv
  show ψ v * ((V.card : ℝ) - 1 - ((puncture D V v (b + 1)).card : ℝ)) +
      (∑ u ∈ puncture D V v b, ψ u) * g v <
    ∑ u ∈ puncture D V v b, ψ u * (1 + g u)
  linarith only [hmono, hmar]

/-- **Even `q`, slack-profile form.** `q = 2a + 2`. If every vertex of a `q`-free digraph has an
even slack profile on radii `a, a + 1, a + 2` for the one-bit tilt on `F` and a redistribution
`g`, then `q r < |V|`. -/
theorem tent_even_slack_order {D : CH.Digraph} {V F : Finset ℕ} {q a r : ℕ} {g : ℕ → ℝ}
    (hq : q = 2 * a + 2) (hr : 2 ≤ r) (ne : V.Nonempty) (free : QFree D V q)
    (hne : ∀ v ∈ V, (puncture D V v (a + 1)).Nonempty)
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentEvenNonfanSlack (fun k v => puncture D V v k) F a (r : ℝ) g v) ∨
      (v ∈ F ∧ TentEvenFanSlack (fun k v => puncture D V v k) F a (r : ℝ) g v)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast hVcard
  have hr1 : 1 < r := by omega
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  exact tent_even_slack_no_small_host (V := V) (F := F) (Pk := fun k v => puncture D V v k)
    (r := (r : ℝ)) (g := g) hq hrR hVR
    (fun k v hv => puncture_sub hv) (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2)
    (fun v hv => add_pos_of_nonneg_of_pos
      (mul_nonneg zero_le_two (sum_nonneg fun u _ => (tentTilt_pos hrR u).le))
      (sum_pos (fun u _ => tentTilt_pos hrR u) (hne v hv)))
    hprof

/-- **Odd `q`, slack-profile form.** `q = 2b + 1`, radii `b`, `b + 1`. -/
theorem tent_odd_slack_order {D : CH.Digraph} {V F : Finset ℕ} {q b r : ℕ} {g : ℕ → ℝ}
    (hq : q = 2 * b + 1) (hr : 2 ≤ r) (ne : V.Nonempty) (free : QFree D V q)
    (hne : ∀ v ∈ V, (puncture D V v b).Nonempty)
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentOddNonfanSlack (fun k v => puncture D V v k) F b (r : ℝ) g v) ∨
      (v ∈ F ∧ TentOddFanSlack (fun k v => puncture D V v k) F b (r : ℝ) g v)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast hVcard
  have hr1 : 1 < r := by omega
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  exact tent_odd_slack_no_small_host (V := V) (F := F) (Pk := fun k v => puncture D V v k)
    (r := (r : ℝ)) (g := g) hq hrR hVR
    (fun k v hv => puncture_sub hv) (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2)
    (fun v hv => sum_pos (fun u _ => tentTilt_pos hrR u) (hne v hv))
    hprof

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.tent_uniform_walk_order_redist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_uniform_walk_order_redist
/-- info: 'LeanCH.Subdiagonal.tent_even_walk_order_redist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_even_walk_order_redist
/-- info: 'LeanCH.Subdiagonal.tent_odd_walk_order_redist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_odd_walk_order_redist
/-- info: 'LeanCH.Subdiagonal.tent_even_slack_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_even_slack_order
/-- info: 'LeanCH.Subdiagonal.tent_odd_slack_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_odd_slack_order
