import checkpoints.direct_capstone.DirectCH.TransportEndpoints

/-! # The variance available from endpoint imbalance -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

open UnitLoads SeymourCuts

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} {w : V → ℝ}

/-- Outgoing and incoming loads measured in units of the allowance. -/
def scaleOut (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) (i : V) :=
  (q - 2 : ℝ) * (∑ j ∈ outN D i, w j) / allowance D q w i

def scaleIn (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) (i : V) :=
  (q - 2 : ℝ) * (∑ j ∈ inN D i, w j) / allowance D q w i

def tilt (w f : V → ℝ) (i : V) := w i * f i ^ 2

def spread (x : ℝ) := (x + 1) * (x - 1) ^ 2

def varianceCost (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) :=
  ∑ i, w i * allowance D q w i *
    (spread (scaleOut D q w i) + spread (scaleIn D q w i))

def tiltedLoss (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) (d : ℕ → ℝ) :=
  (q - 2 : ℝ) * (crossMass (tilt w (scaleOut D q w)) w (arrows D) +
    crossMass w (tilt w (scaleIn D q w)) (arrows D)) - ∑ t ∈ positions q, d t

private lemma by_head (D : V → V → Prop) [DecidableRel D] (w b : V → ℝ) :
    crossMass w b (arrows D) = ∑ i, b i * ∑ j ∈ inN D i, w j := by
  have eq : arrows (revAdj D) = flipSet (arrows D) := by
    ext ⟨i, j⟩
    rw [mem_arrows, flip_mem, mem_arrows]
    rfl
  rw [← flip_mass, ← eq, cross_arrows]
  rfl

private lemma spread_id (o r s x y q : ℝ) (hs : s = (q - 1) * o - r)
    (hx : x * s = (q - 2) * o) (hy : y * s = (q - 2) * r) :
    (q - 2) * (x ^ 2 * o + y ^ 2 * r) =
    (x ^ 2 + y ^ 2) * s + s * (spread x + spread y) + q * (r - o) := by
  unfold spread
  linarith only [congrArg (fun z => x ^ 2 * z) hx, congrArg (fun z => y ^ 2 * z) hy,
    hx, hy, hs]

theorem variance_identity (pos : ∀ i, 0 < allowance D q w i) (d : ℕ → ℝ) :
    let a := tilt w (scaleOut D q w)
    let b := tilt w (scaleIn D q w)
    tiltedLoss D q w d - varianceCost D q w =
      (∑ i, (a i + b i) * allowance D q w i) - ∑ t ∈ positions q, d t := by
  dsimp only
  have zero : (∑ i, (q : ℝ) * w i *
      ((∑ j ∈ inN D i, w j) - ∑ j ∈ outN D i, w j)) = 0 := by
    simp only [mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
    rw [← by_head, ← cross_arrows, sub_self]
  unfold tiltedLoss varianceCost
  rw [cross_arrows, by_head, ← sum_add_distrib, mul_sum]
  suffices h : (∑ i, (q - 2 : ℝ) * (tilt w (scaleOut D q w) i * (∑ j ∈ outN D i, w j) +
        tilt w (scaleIn D q w) i * (∑ j ∈ inN D i, w j))) =
      (∑ i, (tilt w (scaleOut D q w) i + tilt w (scaleIn D q w) i) * allowance D q w i) +
      (∑ i, w i * allowance D q w i * (spread (scaleOut D q w i) + spread (scaleIn D q w i))) +
      (∑ i, (q : ℝ) * w i * ((∑ j ∈ inN D i, w j) - ∑ j ∈ outN D i, w j)) by
    rw [h, zero]
    ring
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := spread_id (∑ j ∈ outN D i, w j) (∑ j ∈ inN D i, w j)
    (allowance D q w i) (scaleOut D q w i) (scaleIn D q w i) q rfl
    (div_mul_cancel₀ _ (pos i).ne') (div_mul_cancel₀ _ (pos i).ne')
  unfold tilt
  linarith only [congrArg (fun z => w i * z) h]

/-- On a strict shifted failure every allowance is positive. -/
theorem allowance_pos (hf : IsQFree D q) (hq : 3 ≤ q) (pw : ∀ i, 0 < w i)
    (strict : ∀ i, (∑ j, w j) < w i + q * ∑ j ∈ outN D i, w j) (i : V) :
    0 < allowance D q w i := by
  have free : IsQFree D 3 := fun k hk le => hf k hk (le.trans hq)
  have non : 0 ≤ ∑ j ∈ holes D i, w j := sum_nonneg fun j _ => (pw j).le
  unfold allowance
  linarith only [mass free w i, non, strict i]

/-- The tested rule fixes the two outer prices, so only the cut scores
remain to be supplied. -/
def VariancePass (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) : Prop :=
  ∃ d : ℕ → ℝ, (∀ t ∈ positions q, EndpointPays D q t
    (tilt w (scaleOut D q w)) w w (tilt w (scaleIn D q w)) (d t)) ∧
    tiltedLoss D q w d ≤ varianceCost D q w

theorem VariancePass.row [Nonempty V] (pay : VariancePass D q w)
    (hf : IsQFree D q) (hq : 3 ≤ q) (pw : ∀ i, 0 < w i) :
    ∃ i, w i + q * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  by_contra! bad
  have pos := allowance_pos hf hq pw bad
  obtain ⟨d, score, low⟩ := pay
  have le := sub_nonpos.mpr low
  rw [variance_identity pos d] at le
  have nn (f : V → ℝ) (i : V) : 0 ≤ tilt w f i := mul_nonneg (pw i).le (sq_nonneg _)
  have some : ∃ i, 0 < tilt w (scaleOut D q w) i + tilt w (scaleIn D q w) i := by
    obtain ⟨i⟩ := ‹Nonempty V›
    refine ⟨i, add_pos_of_pos_of_nonneg ?_ (nn _ i)⟩
    have out : 0 < ∑ j ∈ outN D i, w j := by
      by_contra! neg
      have small := single_le_sum (s := univ) (f := w) (fun j _ => (pw j).le) (mem_univ i)
      linarith only [small, bad i, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q : (0 : ℝ) ≤ q) neg]
    have q2 : (2 : ℝ) < q := by exact_mod_cast (show 2 < q by omega)
    exact mul_pos (pw i) (sq_pos_of_pos (div_pos (mul_pos (sub_pos.mpr q2) out) (pos i)))
  obtain ⟨i, _, hi⟩ := endpoint_row hf hq (nn _) pw (nn _) some score (sub_nonpos.mp le)
  exact (bad i).not_ge hi

theorem VariancePass.excludes [Nonempty V] (P : ShiftFirst D q)
    (pass : VariancePass D q (weights D q)) : False := by
  obtain ⟨i, low⟩ := pass.row P.free P.hq (weights_positive P)
  have eq : weights D q i + q * (∑ j ∈ outN D i, weights D q j) -
      (∑ j, weights D q j) = 1 := P.row_sum i
  linarith only [low, eq]

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open UnitLoads SquareRate

/-- It suffices to prove the endpoint variance bound in either direction
on a stable first failure where both original transport tests miss. -/
theorem literal_CH_of_endpoint_variance
    (test : ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D q → ShortReturnComplete D q → Stable D q →
      ∀ d e, Misses D q (weights (revAdj D) q) (weights D q) d e →
      VariancePass D q (weights D q) ∨ VariancePass (revAdj D) q (weights (revAdj D) q)) :
    CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q, m, hm, D, _, first, sat, best⟩ := stable_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨d, e, miss⟩ := optimal_misses first
  rcases test q m hm D first sat best d e miss with f | r
  · exact f.excludes first
  exact r.excludes first.reverse

end LeanCH.DirectCapstone
