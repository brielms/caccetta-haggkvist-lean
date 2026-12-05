import Mathlib.Tactic

/-! An exact certificate for the finite shell inequalities. The only
parity correction comes from the last shell of a power ball when the
first window has length 2m-1. -/

namespace LeanCH.Fisher.Growth

/-- Clearing the positive denominator gives a polynomial certificate. -/
def ShellCertificate (m L : ℕ) (d : ℝ) : Prop :=
  2 * d^(m-1) + (if 2*m ≤ L then 0 else d-1) ≤ d^m * d^(m-1)

private theorem chain {d : ℝ} (hd : 0 ≤ d) (E : ℕ → ℝ) (i h : ℕ)
    (step : ∀ k, i ≤ k → k < i + h → d * E (k + 1) ≤ E k) :
    d^h * E (i+h) ≤ E i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.add_succ, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step (i+h) (by omega) (by omega)) (pow_nonneg hd _)).trans
      (ih (fun k lo hi => step k lo (by omega)))

/-- A strictly failing first window and the weak deletion windows force the
outer m layers to be smaller than the inner m layers. -/
theorem shell_contradiction {m L : ℕ} {d R : ℝ} (hm : 0 < m) (hL : 2 * m ≤ L + 1)
    (hd : 1 < d) (scale : (d - 1) * R = d) (cert : ShellCertificate m L d)
    (F : ℕ → ℝ) (mono : Monotone F)
    (first : F L - F 0 < R * (F 1 - F 0))
    (windows : ∀ k, F (k + L) - F k ≤ R * (F (k + 1) - F k))
    (doubling : F m - F 0 ≤ F (2 * m) - F m) : False := by
  let E k := F (2*m)-F k
  let δ : ℝ := if 2*m ≤ L then 0 else d-1
  have hd0 := (lt_trans zero_lt_one hd).le
  have hp : 0 < d-1 := sub_pos.mpr hd
  have delta : 0 ≤ δ := by dsimp [δ]; split <;> linarith
  have row (X Y e : ℝ) :
      (d-1)*(R*(X-Y)-(X-e)) = X + (d-1)*e - d*Y := by
    linear_combination (X-Y)*scale
  have steps (k : ℕ) (hk : 1 ≤ k) : d * E (k+1) ≤ E k := by
    have lim := mono (show 2*m ≤ k+L by omega)
    have h : E k - 0 ≤ R*(E k - E (k+1)) := by
      dsimp [E]
      linarith only [windows k, lim]
    have pay := mul_nonneg hp.le (sub_nonneg.mpr h)
    rw [row] at pay
    linarith
  have middle := chain hd0 E 1 (m-1) (fun k lo _ => steps k lo)
  rw [show 1+(m-1) = m by omega] at middle
  have tail := chain hd0 E m (m-1) (fun k lo _ => steps k (by omega))
  rw [show m+(m-1) = 2*m-1 by omega] at tail
  have head : d * E 1 < E 0 + δ * E (2*m-1) := by
    by_cases large : 2*m ≤ L
    · have h : E 0 - 0 < R*(E 0-E 1) := by
        dsimp [E]
        linarith only [first, mono large]
      have pay := mul_pos hp (sub_pos.mpr h)
      rw [row] at pay
      simpa [δ, large] using (show d*E 1 < E 0 by linarith)
    · have eq : L = 2*m-1 := by omega
      have h : E 0 - E (2*m-1) < R*(E 0-E 1) := by
        dsimp [E]
        rw [eq] at first
        linarith only [first]
      have pay := mul_pos hp (sub_pos.mpr h)
      rw [row] at pay
      simpa [δ, large] using (show d*E 1 < E 0 + (d-1)*E (2*m-1) by linarith)
  have join : d^m * E m < E 0 + δ * E (2*m-1) := by
    calc
      d^m * E m = d*(d^(m-1)*E m) := by
        have p : d^m = d^(m-1)*d := by
          calc d^m = d^((m-1)+1) := congrArg (d ^ ·) (by omega)
               _ = _ := pow_succ _ _
        rw [p]
        ring
      _ ≤ d*E 1 := mul_le_mul_of_nonneg_left middle hd0
      _ < _ := head
  have em : 0 ≤ E m := sub_nonneg.mpr (mono (by omega))
  have whole : E 0 ≤ 2*E m := by dsimp [E]; linarith only [doubling]
  have mult := mul_lt_mul_of_pos_right join (pow_pos (lt_trans zero_lt_one hd) (m-1))
  change 2*d^(m-1)+δ ≤ d^m*d^(m-1) at cert
  linarith only [mult, mul_le_mul_of_nonneg_right cert em,
    mul_le_mul_of_nonneg_left tail delta, mul_le_mul_of_nonneg_right whole (pow_nonneg hd0 (m-1))]

end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.shell_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.shell_contradiction
