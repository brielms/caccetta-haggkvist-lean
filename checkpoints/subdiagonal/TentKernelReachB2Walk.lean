import checkpoints.subdiagonal.TentKernelRedistWalk
import checkpoints.subdiagonal.TentKernelReachB2

/-!
# Tent kernel at reach `b + 2` on punctured balls
(`checkpoints/subdiagonal/TentKernelReachB2Walk.lean`)

Instantiates `TentKernelReachB2` with the ball family `puncture D V`.

* Odd `q = 2a + 3` (`b = a + 1`): `tent_odd_b2_walk_order_redist`, `tent_odd_b2_slack_order`.
* Even `q = 2a + 4` (`b = a + 2`): `tent_even_b2_walk_order_redist`, `tent_even_b2_slack_order`.

The slack profiles use clean ball and fan data out to radius `b + 1` and only the bare layer floor
at radius `b + 2`. No out-regularity, no conservation hypothesis, no logarithm.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal

/-- Odd `q = 2a + 3`, uniform weights on walk radii `(a, a + 1)`, with redistribution. -/
theorem tent_odd_b2_walk_order_redist {D : CH.Digraph} {V : Finset ℕ} {q a r : ℕ}
    {ψ g : ℕ → ℝ}
    (hq : q = 2 * a + 3) (ne : V.Nonempty) (free : QFree D V q)
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ puncture D V v a, ψ u + ∑ u ∈ puncture D V v (a + 1), ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * (2 * (((q * r : ℕ) : ℝ) - 1) - ((puncture D V v (a + 2)).card : ℝ) -
          ((puncture D V v (a + 3)).card : ℝ)) +
        (∑ u ∈ puncture D V v a, ψ u + ∑ u ∈ puncture D V v (a + 1), ψ u) * g v <
      ∑ u ∈ puncture D V v a, ψ u * (1 + g u) +
        ∑ u ∈ puncture D V v (a + 1), ψ u * (1 + g u)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVcard
  refine tent_odd_b2_no_host_redist (V := V) (Pk := fun k v => puncture D V v k) (ψ := ψ)
    (g := g) hq (fun k v hv => puncture_sub hv)
    (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2) hψ hZ (fun v hv => ?_)
  have hmono := mul_le_mul_of_nonneg_left
    (show 2 * ((V.card : ℝ) - 1) - ((puncture D V v (a + 2)).card : ℝ) -
        ((puncture D V v (a + 3)).card : ℝ) ≤
      2 * (((q * r : ℕ) : ℝ) - 1) - ((puncture D V v (a + 2)).card : ℝ) -
        ((puncture D V v (a + 3)).card : ℝ) by linarith only [hVR])
    (hψ v hv).le
  have hmar := hmargin v hv
  show ψ v * (2 * ((V.card : ℝ) - 1) - ((puncture D V v (a + 2)).card : ℝ) -
        ((puncture D V v (a + 3)).card : ℝ)) +
      (∑ u ∈ puncture D V v a, ψ u + ∑ u ∈ puncture D V v (a + 1), ψ u) * g v <
    ∑ u ∈ puncture D V v a, ψ u * (1 + g u) +
      ∑ u ∈ puncture D V v (a + 1), ψ u * (1 + g u)
  linarith only [hmono, hmar]

/-- **Odd `q = 2a + 3`, reach `b + 2`, slack-profile form.** -/
theorem tent_odd_b2_slack_order {D : CH.Digraph} {V F : Finset ℕ} {q a r : ℕ} {g : ℕ → ℝ}
    (hq : q = 2 * a + 3) (hr : 2 ≤ r) (ne : V.Nonempty) (free : QFree D V q)
    (hne : ∀ v ∈ V, (puncture D V v (a + 1)).Nonempty)
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentOddB2NonfanSlack (fun k v => puncture D V v k) F a (r : ℝ) g v) ∨
      (v ∈ F ∧ TentOddB2FanSlack (fun k v => puncture D V v k) F a (r : ℝ) g v)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast hVcard
  have hr1 : 1 < r := by omega
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  exact tent_odd_b2_slack_no_small_host (V := V) (F := F) (Pk := fun k v => puncture D V v k)
    (r := (r : ℝ)) (g := g) hq hrR hVR
    (fun k v hv => puncture_sub hv) (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2)
    (fun v hv => add_pos_of_nonneg_of_pos
      (sum_nonneg fun u _ => (tentTilt_pos hrR u).le)
      (sum_pos (fun u _ => tentTilt_pos hrR u) (hne v hv)))
    hprof

/-- Even `q = 2a + 4`, uniform weights on walk radii `(a, a + 1, a + 2)`, with redistribution. -/
theorem tent_even_b2_walk_order_redist {D : CH.Digraph} {V : Finset ℕ} {q a r : ℕ}
    {ψ g : ℕ → ℝ}
    (hq : q = 2 * a + 4) (ne : V.Nonempty) (free : QFree D V q)
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ puncture D V v a, ψ u + ∑ u ∈ puncture D V v (a + 1), ψ u +
      ∑ u ∈ puncture D V v (a + 2), ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * (3 * (((q * r : ℕ) : ℝ) - 1) - ((puncture D V v (a + 2)).card : ℝ) -
          ((puncture D V v (a + 3)).card : ℝ) - ((puncture D V v (a + 4)).card : ℝ)) +
        (∑ u ∈ puncture D V v a, ψ u + ∑ u ∈ puncture D V v (a + 1), ψ u +
          ∑ u ∈ puncture D V v (a + 2), ψ u) * g v <
      ∑ u ∈ puncture D V v a, ψ u * (1 + g u) +
        ∑ u ∈ puncture D V v (a + 1), ψ u * (1 + g u) +
        ∑ u ∈ puncture D V v (a + 2), ψ u * (1 + g u)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVcard
  refine tent_even_b2_no_host_redist (V := V) (Pk := fun k v => puncture D V v k) (ψ := ψ)
    (g := g) hq (fun k v hv => puncture_sub hv)
    (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2) hψ hZ (fun v hv => ?_)
  have hmono := mul_le_mul_of_nonneg_left
    (show 3 * ((V.card : ℝ) - 1) - ((puncture D V v (a + 2)).card : ℝ) -
        ((puncture D V v (a + 3)).card : ℝ) - ((puncture D V v (a + 4)).card : ℝ) ≤
      3 * (((q * r : ℕ) : ℝ) - 1) - ((puncture D V v (a + 2)).card : ℝ) -
        ((puncture D V v (a + 3)).card : ℝ) - ((puncture D V v (a + 4)).card : ℝ) by
      linarith only [hVR])
    (hψ v hv).le
  have hmar := hmargin v hv
  show ψ v * (3 * ((V.card : ℝ) - 1) - ((puncture D V v (a + 2)).card : ℝ) -
        ((puncture D V v (a + 3)).card : ℝ) - ((puncture D V v (a + 4)).card : ℝ)) +
      (∑ u ∈ puncture D V v a, ψ u + ∑ u ∈ puncture D V v (a + 1), ψ u +
        ∑ u ∈ puncture D V v (a + 2), ψ u) * g v <
    ∑ u ∈ puncture D V v a, ψ u * (1 + g u) +
      ∑ u ∈ puncture D V v (a + 1), ψ u * (1 + g u) +
      ∑ u ∈ puncture D V v (a + 2), ψ u * (1 + g u)
  linarith only [hmono, hmar]

/-- **Even `q = 2a + 4`, reach `b + 2`, slack-profile form.** -/
theorem tent_even_b2_slack_order {D : CH.Digraph} {V F : Finset ℕ} {q a r : ℕ} {g : ℕ → ℝ}
    (hq : q = 2 * a + 4) (hr : 2 ≤ r) (ne : V.Nonempty) (free : QFree D V q)
    (hne : ∀ v ∈ V, (puncture D V v (a + 2)).Nonempty)
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentEvenB2NonfanSlack (fun k v => puncture D V v k) F a (r : ℝ) g v) ∨
      (v ∈ F ∧ TentEvenB2FanSlack (fun k v => puncture D V v k) F a (r : ℝ) g v)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast hVcard
  have hr1 : 1 < r := by omega
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  exact tent_even_b2_slack_no_small_host (V := V) (F := F) (Pk := fun k v => puncture D V v k)
    (r := (r : ℝ)) (g := g) hq hrR hVR
    (fun k v hv => puncture_sub hv) (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2)
    (fun v hv => add_pos_of_nonneg_of_pos
      (add_nonneg (sum_nonneg fun u _ => (tentTilt_pos hrR u).le)
        (sum_nonneg fun u _ => (tentTilt_pos hrR u).le))
      (sum_pos (fun u _ => tentTilt_pos hrR u) (hne v hv)))
    hprof

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.tent_odd_b2_walk_order_redist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_odd_b2_walk_order_redist
/-- info: 'LeanCH.Subdiagonal.tent_odd_b2_slack_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_odd_b2_slack_order
/-- info: 'LeanCH.Subdiagonal.tent_even_b2_walk_order_redist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_even_b2_walk_order_redist
/-- info: 'LeanCH.Subdiagonal.tent_even_b2_slack_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_even_b2_slack_order
