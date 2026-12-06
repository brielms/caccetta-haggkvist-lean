import checkpoints.shen_extension.SingleArcNeighbourWitness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# All-`3 ≤ q` Interval Arc Recurrence Sign Law (`AllQIntervalSignLaw.lean`, Module #35)

Zero-`sorry`, zero-`native_decide`, zero-`Complex`, zero-matrix-inversion, `autoImplicit = false`
Lean 4.35.0 formalization of `SingleArcNeighbourWitness.SignLaw q (q * r + 1)` for ALL `3 ≤ q`
and ALL `1 ≤ r` (plus `r = 1` for ALL `2 ≤ q`), unlocking `hIntervalNeighbourExit` and
`hTriangleIntervalExcluded` across all `3 ≤ q`:

1. **Section 1 (Markov Poisson Reformulation & Maximum Principle, ALL `2 ≤ q`, `1 ≤ r`)**:
   Under `u g j = g 0 - g j`, `IntervalArcRecurrence.Equation q n g` is identically the
   un-divided Markov Poisson equation `L_op q (u g) i = q * (pulse n (i + 1 + q) - pulse n (i + 1))`.
   Proves the discrete Maximum Principle (`max_principle_nonneg`), strict positivity
   (`u_pos_of_nonzero`), and the Superharmonic Upper Bound Principle (`superharmonic_le`).
2. **Section 2 (Case `r = 1`, `n = q + 1`, ALL `2 ≤ q`)**:
   Exact closed form `u(j) = A * (1 - (-1/q)^j)`, discharging `signLaw_r1`.
3. **Section 3 (Case `r = 2`, `n = 2 * q + 1`, ALL `3 ≤ q`)**:
   6-line backward induction reducing `SignLaw q (2 * q + 1)` to `∀ k < q, u k < 1`,
   discharged for `10 ≤ q` by the explicit superharmonic barrier `V(j) = 1 - r^j` (`j ≤ q`),
   `1 + r^{j - q}` (`q + 1 ≤ j ≤ 2 * q`) with `r = (q - 2) / q`, and for `3 ≤ q ≤ 9` by
   7 exact `D = 100` integer superharmonic barriers verified by `decide`.
4. **Section 4 (Case `3 ≤ r`, `n = q * r + 1`, ALL `3 ≤ q`)**:
   10-line telescoping Green's identity to the uniform `(q - 1)`-step averaging operator `T`,
   linear-ramp subtraction (`n`- and `r`-independent RHS), exact 2-block profile `w_0 + w_1`,
   matrix-free strong-induction harmonic pullback `y_m` with 6-line proof of `y_m < 18 / 25`,
   exact 1-line closed form `Ew1` for `r = 3`, convexity propagation, scalar Maximum Principle,
   and master reduction `signLaw_of_r_ge_3_bounds`.
5. **Section 5 (Elementary `exp`/`log` Taylor Envelopes)**:
   Self-contained derivative-free/MVT proofs of `p_5 ≤ e^{-x} ≤ p_6`, `q_5 ≤ (1 - e^{-x})/x ≤ q_4`,
   `1 - u / 2 ≤ (q - 1) * log (1 + u) ≤ 1 - u / 2 + u ^ 2 / 3`, and
   `e * (1 + u / 2 - u ^ 2 / 20) ≤ (1 + u) ^ q ≤ e * (1 + u / 2 + u ^ 2 / 6)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.AllQIntervalSignLaw

open Finset IntervalArcRecurrence SingleArcNeighbourWitness

/-! ### Section 1: Markov Poisson Reformulation, Maximum Principle & Strict Positivity -/

/-- Shifted periodic potential `u g j = g 0 - g j` (`u g 0 = 0`). -/
def uPot (g : ℕ → ℝ) (j : ℕ) : ℝ := g 0 - g j

/-- Un-divided Markov Poisson operator `q * (I - P) v(i + 1)`. -/
def LOp (q : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  (q : ℝ) * v (i + 1) - ((q : ℝ) - 1) * v i - v (i + q)

theorem uPot_zero (g : ℕ → ℝ) : uPot g 0 = 0 := by simp [uPot]

theorem uPot_periodic {g : ℕ → ℝ} {n : ℕ} (pg : Function.Periodic g n) :
    Function.Periodic (uPot g) n := by
  intro i; simp [uPot, pg i]

theorem LOp_uPot {q n : ℕ} {g : ℕ → ℝ} (eg : Equation q n g) (i : ℕ) :
    LOp q (uPot g) i = (q : ℝ) * (pulse n (i + 1 + q) - pulse n (i + 1)) := by
  have h := eg i
  dsimp only [LOp, uPot]
  linarith only [h]

theorem LOp_sub (q : ℕ) (v w : ℕ → ℝ) (i : ℕ) :
    LOp q (fun j => v j - w j) i = LOp q v i - LOp q w i := by
  dsimp only [LOp]; ring

theorem LOp_smul (q : ℕ) (c : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    LOp q (fun j => c * v j) i = c * LOp q v i := by
  dsimp only [LOp]; ring

/-- **Discrete Maximum Principle**: any `n`-periodic function `v` with `v 0 = 0` and
`0 ≤ LOp q v i` whenever `(i + 1) % n ≠ 0` satisfies `0 ≤ v j` for all `j`. -/
theorem max_principle_nonneg {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) {v : ℕ → ℝ}
    (pv : Function.Periodic v n) (hv0 : v 0 = 0)
    (hsuper : ∀ i, (i + 1) % n ≠ 0 → 0 ≤ LOp q v i) (j : ℕ) :
    0 ≤ v j := by
  obtain ⟨m, hm_mem, hm_min⟩ := exists_min_image (range n) v ⟨0, mem_range.mpr hn⟩
  have hm_lt : m < n := mem_range.mp hm_mem
  have hmin : ∀ k, v m ≤ v k := fun k =>
    pv.map_mod_nat k ▸ hm_min _ (mem_range.mpr (Nat.mod_lt k hn))
  have hvm_le : v m ≤ 0 := hv0 ▸ hmin 0
  suffices h0 : v m = 0 by linarith only [h0, hmin j]
  have hback : ∀ k ≤ m, v (m - k) = v m := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev : v (m - k) = v m := ih (by omega)
      set i := m - (k + 1)
      have hi1 : i + 1 = m - k := by omega
      have hmod : (i + 1) % n ≠ 0 := by
        rw [hi1, Nat.mod_eq_of_lt (by omega : m - k < n)]
        omega
      have hL := hsuper i hmod
      dsimp only [LOp] at hL
      rw [hi1, hprev] at hL
      have h1 : v m ≤ v i := hmin i
      have h2 : v m ≤ v (i + q) := hmin (i + q)
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < q))
      by_contra hne
      have hlt : v m < v i := lt_of_le_of_ne h1 (Ne.symm hne)
      nlinarith only [hL, h2, hlt, hq1]
  have hz := hback m le_rfl
  rw [Nat.sub_self, hv0] at hz
  exact hz.symm

/-- **Superharmonic Upper Bound Principle (Corollary 1.2)**:
if `U` is `n`-periodic with `U 0 = 0` and `LOp q U i ≥ q * pulse n (i + 1 + q)` whenever
`(i + 1) % n ≠ 0`, then `uPot g j ≤ U j` for all `j`. -/
theorem superharmonic_le {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) {g U : ℕ → ℝ}
    (pg : Function.Periodic g n) (eg : Equation q n g)
    (pU : Function.Periodic U n) (hU0 : U 0 = 0)
    (hU : ∀ i, (i + 1) % n ≠ 0 → (q : ℝ) * pulse n (i + 1 + q) ≤ LOp q U i) (j : ℕ) :
    uPot g j ≤ U j := by
  have hdiff : 0 ≤ U j - uPot g j := by
    apply max_principle_nonneg hq hn (v := fun k => U k - uPot g k)
    · intro i; simp [pU i, uPot_periodic pg i]
    · simp [hU0, uPot_zero]
    · intro i hi
      rw [LOp_sub, LOp_uPot eg i]
      have hp0 : pulse n (i + 1) = 0 := by simp [pulse, hi]
      rw [hp0, sub_zero]
      linarith only [hU i hi]
  linarith only [hdiff]

/-- Nonnegativity of `uPot g` everywhere (`2 ≤ q`, `0 < r`). -/
theorem uPot_nonneg {q r : ℕ} (hq : 2 ≤ q) (_hr : 0 < r) {g : ℕ → ℝ}
    (pg : Function.Periodic g (q * r + 1)) (eg : Equation q (q * r + 1) g) (j : ℕ) :
    0 ≤ uPot g j := by
  apply max_principle_nonneg hq (by omega) (uPot_periodic pg) (uPot_zero g)
  intro i hi
  rw [LOp_uPot eg i]
  have hp0 : pulse (q * r + 1) (i + 1) = 0 := by simp [pulse, hi]
  rw [hp0, sub_zero]
  have hp_nn : 0 ≤ pulse (q * r + 1) (i + 1 + q) := by unfold pulse; split_ifs <;> norm_num
  exact mul_nonneg (Nat.cast_nonneg q) hp_nn

/-- **Strict positivity** of `uPot g j` at every `0 < j < q * r + 1`. -/
theorem uPot_pos {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) {g : ℕ → ℝ}
    (pg : Function.Periodic g (q * r + 1)) (eg : Equation q (q * r + 1) g)
    {j : ℕ} (hj0 : 0 < j) (hjn : j < q * r + 1) :
    0 < uPot g j := by
  set n := q * r + 1
  set L := n - q
  have hqr : q ≤ q * r := Nat.le_mul_of_pos_right q hr
  have hnn : ∀ k, 0 ≤ uPot g k := uPot_nonneg hq hr pg eg
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < q))
  have hstep : ∀ k, 0 < k → k < n → uPot g k = 0 →
      k ≠ L ∧ uPot g (k - 1) = 0 ∧ uPot g (k - 1 + q) = 0 := by
    intro k hk0 hkn hkz
    have hmod : ((k - 1) + 1) % n ≠ 0 := by
      rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hkn]
      omega
    have hL := LOp_uPot eg (k - 1)
    have hp0 : pulse n (k - 1 + 1) = 0 := by simp [pulse, hmod]
    rw [hp0, sub_zero] at hL
    dsimp only [LOp] at hL
    rw [show k - 1 + 1 = k by omega, hkz, mul_zero, zero_sub] at hL
    have hp_nn : 0 ≤ pulse n (k + q) := by unfold pulse; split_ifs <;> norm_num
    have h1 := hnn (k - 1)
    have h2 := hnn (k - 1 + q)
    have hneqL : k ≠ L := by
      intro hEq
      have hp1 : pulse n (k + q) = 1 := by
        unfold pulse
        have hsum : k + q = n := by omega
        simp [hsum]
      rw [hp1, mul_one] at hL
      nlinarith only [hL, h1, h2, hqpos, hq1pos]
    have hzero1 : uPot g (k - 1) = 0 := by nlinarith only [hL, h1, h2, hqpos, hq1pos, hp_nn]
    have hzero2 : uPot g (k - 1 + q) = 0 := by nlinarith only [hL, h1, h2, hqpos, hq1pos, hp_nn]
    exact ⟨hneqL, hzero1, hzero2⟩
  have hdown : ∀ m, 0 < m → m < n → uPot g m = 0 → ∀ k ≤ m, uPot g k = 0 := by
    intro m hm0 hmn hmz
    have aux : ∀ d ≤ m, uPot g (m - d) = 0 := by
      intro d hd
      induction d with
      | zero => simpa using hmz
      | succ d ih =>
        have hp := ih (by omega)
        have hpos : 0 < m - d := by omega
        have hst := (hstep (m - d) hpos (by omega) hp).2.1
        simpa [show m - (d + 1) = m - d - 1 by omega] using hst
    intro k hk
    simpa [show m - (m - k) = k by omega] using aux (m - k) (by omega)
  by_contra! hle
  have hzj : uPot g j = 0 := le_antisymm hle (hnn j)
  have hz1 : uPot g 1 = 0 := hdown j hj0 hjn hzj 1 (by omega)
  have hcontra : ∀ d, ∀ m, 0 < m → m ≤ L → L - m = d → uPot g m = 0 → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro m hm0 hmL hdm hmz
      have hst := hstep m hm0 (by omega) hmz
      by_cases hm_eq : m = L
      · exact hst.1 hm_eq
      · set m' := m - 1 + q
        by_cases hm'L : m' ≤ L
        · exact ih (L - m') (by omega) m' (by omega) hm'L rfl hst.2.2
        · have hm'lt : m' < n := by omega
          have hzL : uPot g L = 0 := hdown m' (by omega) hm'lt hst.2.2 L (by omega)
          exact (hstep L (by omega) (by omega) hzL).1 rfl
  exact hcontra (L - 1) 1 (by omega) (by omega) rfl hz1

/-! ### Section 2: Case `r = 1` (`n = q + 1`, ALL `2 ≤ q`) — Exact Closed Form -/

/-- Exact `SignLaw q (q + 1)` for EVERY `2 ≤ q`. -/
theorem signLaw_r1 {q : ℕ} (hq : 2 ≤ q) : SignLaw q (q * 1 + 1) := by
  intro g pg eg t ht0 htn
  have hn_eq : q * 1 + 1 = q + 1 := by omega
  rw [hn_eq] at pg eg htn ⊢
  set r : ℝ := -1 / (q : ℝ)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hqr : (q : ℝ) * r = -1 := by dsimp [r]; field_simp [hqne]
  have hrabs : |r| = 1 / (q : ℝ) := by
    dsimp [r]; rw [abs_div, abs_neg, abs_one, abs_of_pos hqpos]
  have hrlt1 : |r| ≤ 1 / 2 := by
    rw [hrabs]
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hpow_le : ∀ k, 1 ≤ k → |r ^ k| ≤ (1 / (q : ℝ)) ^ k := by
    intro k _; rw [abs_pow, hrabs]
  have hr_q1_lt : |r ^ (q + 1)| < 1 := by
    rw [abs_pow, hrabs]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hinv : 1 / (q : ℝ) < 1 := (div_lt_one hqpos).mpr hq1
    exact pow_lt_one₀ (by positivity) hinv (by omega)
  have hden_pos : 0 < 1 - r ^ (q + 1) := by
    have := (abs_lt.mp hr_q1_lt).2; linarith only [this]
  set A : ℝ := 1 / (1 - r ^ (q + 1))
  let f : ℕ → ℝ := fun j => A * (1 - r ^ (j % (q + 1)))
  let g' : ℕ → ℝ := fun j => -f j
  have pf : Function.Periodic f (q + 1) := by
    intro i; simp [f, Nat.add_mod_right]
  have pg' : Function.Periodic g' (q + 1) := fun i => by simp [g', pf i]
  have eg' : Equation q (q + 1) g' := by
    intro i
    have hLf : LOp q f i = (q : ℝ) * (pulse (q + 1) (i + 1 + q) - pulse (q + 1) (i + 1)) := by
      set k := i % (q + 1)
      have hk : k < q + 1 := Nat.mod_lt i (by omega)
      have hmod1 : (i + 1) % (q + 1) = if k = q then 0 else k + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
        change (k + 1) % (q + 1) = _
        split_ifs with hkq
        · simp [hkq]
        · exact Nat.mod_eq_of_lt (by omega)
      have hmodq : (i + q) % (q + 1) = if k = 0 then q else k - 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q < q + 1)]
        change (k + q) % (q + 1) = _
        split_ifs with hk0
        · simp [hk0, Nat.mod_eq_of_lt (by omega : q < q + 1)]
        · have hsub : k + q = (k - 1) + (q + 1) := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmod1q : (i + 1 + q) % (q + 1) = k := by
        rw [show i + 1 + q = i + (q + 1) by omega, Nat.add_mod_right]
      dsimp only [LOp, f, pulse]
      rw [hmod1, hmodq, hmod1q]
      change (q : ℝ) * (A * (1 - r ^ (if k = q then 0 else k + 1))) -
          ((q : ℝ) - 1) * (A * (1 - r ^ k)) -
          A * (1 - r ^ (if k = 0 then q else k - 1)) =
        (q : ℝ) * ((if k = 0 then (1 : ℝ) else 0) - (if (if k = q then 0 else k + 1) = 0 then 1 else 0))
      by_cases hk0 : k = 0
      · rw [hk0]
        have hq0 : (0 : ℕ) ≠ q := by omega
        simp only [hq0, ite_false, ite_true, pow_zero, pow_one, sub_self, mul_zero, sub_zero,
          zero_add, show (1 : ℕ) ≠ 0 by omega]
        have hrq1 : r ^ (q + 1) = r ^ q * r := pow_succ r q
        have hA : A * (1 - r ^ (q + 1)) = 1 := one_div_mul_cancel hden_pos.ne'
        have hqA : (q : ℝ) * (A * (1 - r)) - A * (1 - r ^ q) = (q : ℝ) * (A * (1 - r ^ (q + 1))) := by
          rw [hrq1]
          linear_combination A * (r ^ q - 1) * hqr
        rw [hqA, hA, mul_one]
      · by_cases hkq : k = q
        · rw [hkq]
          simp only [show q ≠ 0 by omega, ite_false, ite_true, pow_zero, sub_self, mul_zero, zero_sub]
          have hrq1 : r ^ (q + 1) = r ^ q * r := pow_succ r q
          have hrq : r ^ q = r ^ (q - 1) * r := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
          have hA : A * (1 - r ^ (q + 1)) = 1 := one_div_mul_cancel hden_pos.ne'
          have hqA : -(((q : ℝ) - 1) * (A * (1 - r ^ q))) - A * (1 - r ^ (q - 1)) =
              -((q : ℝ) * (A * (1 - r ^ (q + 1)))) := by
            rw [hrq1, hrq]
            linear_combination A * r ^ (q - 1) * (1 - r) * hqr
          rw [hqA, hA, mul_one]; ring
        · simp only [hk0, hkq, ite_false, show k + 1 ≠ 0 by omega, sub_self, mul_zero]
          have hrk : r ^ k = r ^ (k - 1) * r := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          have hrk1 : r ^ (k + 1) = r ^ k * r := pow_succ r k
          rw [hrk1, hrk]
          linear_combination -A * r ^ (k - 1) * (r - 1) * hqr
    dsimp only [g']
    dsimp only [LOp] at hLf
    linarith only [hLf]
  have hu_eq : ∀ j, g j - g 0 = -f j := by
    intro j
    have h := IntervalArcRecurrence.unique hq (by omega) pg pg' eg eg' j
    have hf0 : f 0 = 0 := by simp [f]
    dsimp only [g'] at h
    rw [hf0, neg_zero, sub_zero] at h
    exact h
  rw [hu_eq t, hu_eq (q + 1 - t)]
  suffices hsum : 1 < f t + f (q + 1 - t) by linarith only [hsum]
  dsimp only [f]
  rw [Nat.mod_eq_of_lt htn, Nat.mod_eq_of_lt (by omega : q + 1 - t < q + 1)]
  have hsum_eq : A * (1 - r ^ t) + A * (1 - r ^ (q + 1 - t)) =
      (2 - r ^ t - r ^ (q + 1 - t)) / (1 - r ^ (q + 1)) := by
    dsimp [A]; ring
  rw [hsum_eq, one_lt_div hden_pos]
  by_cases hq2 : q = 2
  · subst hq2
    have ht12 : t = 1 ∨ t = 2 := by omega
    rcases ht12 with rfl | rfl <;> norm_num [r]
  · have hq3 : 3 ≤ q := by omega
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hrt : r ^ t ≤ 1 / (q : ℝ) := by
      have h1 : |r ^ t| ≤ (1 / (q : ℝ)) ^ 1 := by
        rw [abs_pow, hrabs]
        exact pow_le_pow_of_le_one (by positivity) ((div_le_one hqpos).mpr (by linarith)) ht0
      rw [pow_one] at h1
      exact (abs_le.mp h1).2
    have hrnt : r ^ (q + 1 - t) ≤ 1 / (q : ℝ) := by
      have h1 : |r ^ (q + 1 - t)| ≤ (1 / (q : ℝ)) ^ 1 := by
        rw [abs_pow, hrabs]
        exact pow_le_pow_of_le_one (by positivity) ((div_le_one hqpos).mpr (by linarith)) (by omega)
      rw [pow_one] at h1
      exact (abs_le.mp h1).2
    have hrq1 : -((1 / (q : ℝ)) ^ 2) ≤ r ^ (q + 1) := by
      have h1 : |r ^ (q + 1)| ≤ (1 / (q : ℝ)) ^ 2 := by
        rw [abs_pow, hrabs]
        exact pow_le_pow_of_le_one (by positivity) ((div_le_one hqpos).mpr (by linarith)) (by omega)
      exact (abs_le.mp h1).1
    have hinv_le : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    have hinv_nn : 0 ≤ 1 / (q : ℝ) := by positivity
    have hinv_sq : (1 / (q : ℝ)) ^ 2 ≤ 1 / 9 := by nlinarith only [hinv_le, hinv_nn]
    linarith only [hrt, hrnt, hrq1, hinv_le, hinv_sq]

/-! ### Section 3: Case `r = 2` (`n = 2 * q + 1`, ALL `3 ≤ q`) -/

/-- **6-line backward induction**: for `r = 2` (`n = 2 * q + 1`), if `uPot g k < 1` for all
`k < q`, then `1 < uPot g j` for all `q + 1 ≤ j ≤ 2 * q`, hence `SignLaw q (2 * q + 1)`. -/
theorem signLaw_r2_of_lt_one {q : ℕ} (hq : 3 ≤ q) {g : ℕ → ℝ}
    (pg : Function.Periodic g (q * 2 + 1)) (eg : Equation q (q * 2 + 1) g)
    (hlt : ∀ k < q, uPot g k < 1) :
    ∀ t, 0 < t → t < q * 2 + 1 → 1 + (g t - g 0) + (g (q * 2 + 1 - t) - g 0) < 0 := by
  set n := q * 2 + 1
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < q))
  have hpu : Function.Periodic (uPot g) n := uPot_periodic pg
  -- Step 1: evaluate `LOp` at `i = 2 * q` (so `i + 1 = n`, `(i + 1) % n = 0`, `i + q = 3 * q ≡ q - 1`).
  have h2q : 1 < uPot g (2 * q) := by
    have hL := LOp_uPot eg (2 * q)
    dsimp only [LOp] at hL
    have hm1 : uPot g (2 * q + 1) = 0 := by
      have := hpu 0; rw [zero_add, uPot_zero] at this
      rwa [show 2 * q + 1 = n by omega]
    have hmq : uPot g (2 * q + q) = uPot g (q - 1) := by
      rw [show 2 * q + q = (q - 1) + n by omega, hpu (q - 1)]
    have hp1 : pulse n (2 * q + 1) = 1 := by
      unfold pulse; simp [show 2 * q + 1 = n by omega]
    have hpq : pulse n (2 * q + 1 + q) = 0 := by
      unfold pulse
      rw [show 2 * q + 1 + q = q + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : q < n)]
      simp [show q ≠ 0 by omega]
    rw [hm1, hmq, hp1, hpq] at hL
    have hqm1 := hlt (q - 1) (by omega)
    nlinarith only [hL, hqm1, hq1pos]
  -- Step 2: backward induction `1 < uPot g (2 * q - d)` for `0 ≤ d ≤ q - 1`.
  have hhi : ∀ d ≤ q - 1, 1 < uPot g (2 * q - d) := by
    intro d hd
    induction d with
    | zero => simpa using h2q
    | succ d ih =>
      have hprev : 1 < uPot g (2 * q - d) := ih (by omega)
      set i := 2 * q - (d + 1)
      have hi1 : i + 1 = 2 * q - d := by omega
      have hL := LOp_uPot eg i
      dsimp only [LOp] at hL
      rw [hi1] at hL
      have hp1 : pulse n (2 * q - d) = 0 := by
        unfold pulse; rw [Nat.mod_eq_of_lt (by omega : 2 * q - d < n)]
        simp [show 2 * q - d ≠ 0 by omega]
      have hpq : pulse n (2 * q - d + q) = 0 := by
        unfold pulse
        rw [show 2 * q - d + q = (q - 1 - d) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : q - 1 - d < n)]
        by_cases hdz : q - 1 - d = 0
        · omega
        · simp [hdz]
      have hwrap : uPot g (i + q) = uPot g (q - 2 - d) := by
        rw [show i + q = (q - 2 - d) + n by omega, hpu (q - 2 - d)]
      rw [hp1, hpq, hwrap, sub_self, mul_zero] at hL
      have hlo := hlt (q - 2 - d) (by omega)
      nlinarith only [hL, hprev, hlo, hq1pos]
  -- Step 3: combine `0 < uPot g` on `1..q` and `1 < uPot g` on `q+1..2q`.
  intro t ht0 htn
  have hpos : ∀ {j : ℕ}, 0 < j → j < n → 0 < uPot g j :=
    fun hj0 hjn => uPot_pos (by omega : 2 ≤ q) (by omega : 0 < 2) pg eg hj0 hjn
  suffices hsum : 1 < uPot g t + uPot g (n - t) by
    dsimp only [uPot] at hsum; linarith only [hsum]
  by_cases htq : t ≤ q
  · have h1 := hpos ht0 htn
    have h2 := hhi (2 * q - (n - t)) (by omega)
    rw [show 2 * q - (2 * q - (n - t)) = n - t by omega] at h2
    linarith only [h1, h2]
  · have h1 := hhi (2 * q - t) (by omega)
    rw [show 2 * q - (2 * q - t) = t by omega] at h1
    have h2 := hpos (by omega : 0 < n - t) (by omega : n - t < n)
    linarith only [h1, h2]

private theorem nonneg_on_Ici_of_deriv {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont : ∀ x ∈ Set.Ici (0 : ℝ), ContinuousAt f x)
    (hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f' x) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hcont x hx).continuousWithinAt)
      (fun x hx => (hderiv x (by simpa [interior_Ici] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' : x ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ici] using hx
        rw [(hderiv x hx').deriv]
        exact hnn x hx')
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  linarith only [hle, hf0]

private theorem nonneg_on_Icc_of_deriv {b : ℝ} (hb : 0 ≤ b) {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont : ∀ x ∈ Set.Icc (0 : ℝ) b, ContinuousAt f x)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 ≤ f' x) {u : ℝ} (hu0 : 0 ≤ u) (hub : u ≤ b) :
    0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun x hx => (hcont x hx).continuousWithinAt)
      (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' : x ∈ Set.Ioo (0 : ℝ) b := by simpa [interior_Icc] using hx
        rw [(hderiv x hx').deriv]
        exact hnn x hx')
  have hle := hmono ⟨le_rfl, hb⟩ ⟨hu0, hub⟩ hu0
  linarith only [hle, hf0]

private theorem hasDerivAt_log_one_add {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    exact h.congr_deriv (by norm_num)
  exact (h1.log hx.ne').congr_deriv (by ring)

private theorem hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
  simpa using h1.exp

/-- Elementary `log`/`exp` helper: `0 ≤ u → Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3`. -/
theorem log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  suffices h : 0 ≤ u - u ^ 2 / 2 + u ^ 3 / 3 - Real.log (1 + u) by linarith only [h]
  refine nonneg_on_Ici_of_deriv (f := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
    (f' := fun x => 1 - x + x ^ 2 - 1 / (1 + x)) (by simp) ?_ ?_ ?_ hu
  · intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    fun_prop (disch := positivity)
  · intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hp : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3) (1 - x + x ^ 2) x := by
      have h := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 3)
      refine h.congr_deriv ?_
      norm_num
    exact hp.sub (hasDerivAt_log_one_add h1x)
  · intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1x : 0 < 1 + x := by linarith
    have heq : 1 - x + x ^ 2 - 1 / (1 + x) = x ^ 3 / (1 + x) := by field_simp [h1x.ne']; ring
    rw [heq]; positivity

/-- Elementary `log` lower bound: `0 ≤ u → u - u ^ 2 / 2 ≤ Real.log (1 + u)`. -/
theorem sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  suffices h : 0 ≤ Real.log (1 + u) - (u - u ^ 2 / 2) by linarith only [h]
  refine nonneg_on_Ici_of_deriv (f := fun x => Real.log (1 + x) - (x - x ^ 2 / 2))
    (f' := fun x => 1 / (1 + x) - (1 - x)) (by simp) ?_ ?_ ?_ hu
  · intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    fun_prop (disch := positivity)
  · intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hp : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
      have h := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
      refine h.congr_deriv ?_
      norm_num
    exact (hasDerivAt_log_one_add h1x).sub hp
  · intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1x : 0 < 1 + x := by linarith
    have heq : 1 / (1 + x) - (1 - x) = x ^ 2 / (1 + x) := by field_simp [h1x.ne']; ring
    rw [heq]; positivity

/-- Elementary `log` degree-4 lower bound: `0 ≤ u → u - u^2/2 + u^3/3 - u^4/4 ≤ Real.log (1 + u)`. -/
theorem quartic_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) := by
  suffices h : 0 ≤ Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) by linarith only [h]
  refine nonneg_on_Ici_of_deriv
    (f := fun x => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4))
    (f' := fun x => 1 / (1 + x) - (1 - x + x ^ 2 - x ^ 3)) (by simp) ?_ ?_ ?_ hu
  · intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    fun_prop (disch := positivity)
  · intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hp : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
        (1 - x + x ^ 2 - x ^ 3) x := by
      have h := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 4)
      refine h.congr_deriv ?_
      norm_num
    exact (hasDerivAt_log_one_add h1x).sub hp
  · intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1x : 0 < 1 + x := by linarith
    have heq : 1 / (1 + x) - (1 - x + x ^ 2 - x ^ 3) = x ^ 4 / (1 + x) := by
      field_simp [h1x.ne']; ring
    rw [heq]; positivity

/-- Elementary `exp(-x)` alternating Taylor bounds (degrees 1 through 6) for ALL `0 ≤ x`. -/
theorem exp_neg_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    (1 - x ≤ Real.exp (-x)) ∧
    (Real.exp (-x) ≤ 1 - x + x ^ 2 / 2) ∧
    (1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x)) ∧
    (Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) ∧
    (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ Real.exp (-x)) ∧
    (Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) := by
  have step : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ t, HasDerivAt f (f' t) t) →
      (∀ t, 0 ≤ t → 0 ≤ f' t) → ∀ t, 0 ≤ t → 0 ≤ f t := fun f f' hf0 hd hnn t ht =>
    nonneg_on_Ici_of_deriv hf0 (fun y _ => (hd y).continuousAt) (fun y _ => hd y)
      (fun y hy => hnn y (le_of_lt (Set.mem_Ioi.mp hy))) ht
  have h1 : ∀ t, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
    step (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (fun t => Real.exp (-t) - (1 - t))
      (by norm_num)
      (fun t => by
        have hp : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
          have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)
          refine h.congr_deriv ?_; norm_num
        exact (hp.sub (hasDerivAt_exp_neg t)).congr_deriv (by ring))
      h1
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
    step (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
      (by norm_num)
      (fun t => by
        have hp : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + t - t ^ 2 / 2) t := by
          have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)
          refine h.congr_deriv ?_; norm_num; ring
        exact ((hasDerivAt_exp_neg t).sub hp).congr_deriv (by ring))
      h2
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) :=
    step (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (by norm_num)
      (fun t => by
        have hp : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24)
            (-1 + t - t ^ 2 / 2 + t ^ 3 / 6) t := by
          have h := ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 4 t).div_const 24)
          refine h.congr_deriv ?_; norm_num; ring
        exact (hp.sub (hasDerivAt_exp_neg t)).congr_deriv (by ring))
      h3
  have h5 : ∀ t, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) :=
    step (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
      (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (by norm_num)
      (fun t => by
        have hp : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120)
            (-1 + t - t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 / 24) t := by
          have h := (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 5 t).div_const 120)
          refine h.congr_deriv ?_; norm_num; ring
        exact ((hasDerivAt_exp_neg t).sub hp).congr_deriv (by ring))
      h4
  have h6 : ∀ t, 0 ≤ t → 0 ≤
      (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720) - Real.exp (-t) :=
    step (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720) - Real.exp (-t))
      (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
      (by norm_num)
      (fun t => by
        have hp : HasDerivAt
            (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120 + s ^ 6 / 720)
            (-1 + t - t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 / 24 + t ^ 5 / 120) t := by
          have h := ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 5 t).div_const 120)).add
            ((hasDerivAt_pow 6 t).div_const 720)
          refine h.congr_deriv ?_; norm_num; ring
        exact (hp.sub (hasDerivAt_exp_neg t)).congr_deriv (by ring))
      h5
  refine ⟨by linarith [h1 x hx], by linarith [h2 x hx], by linarith [h3 x hx],
    by linarith [h4 x hx], by linarith [h5 x hx], by linarith [h6 x hx]⟩

/-- Elementary positive-argument `exp` bounds:
`1 + t + t ^ 2 / 2 ≤ exp t` for `0 ≤ t`, and `exp t ≤ 1 + t + (2 / 3) * t ^ 2` for `0 ≤ t ≤ 1 / 4`. -/
theorem exp_pos_quad_bounds {t : ℝ} (ht0 : 0 ≤ t) :
    1 + t + t ^ 2 / 2 ≤ Real.exp t ∧ (t ≤ 1 / 4 → Real.exp t ≤ 1 + t + (2 / 3) * t ^ 2) := by
  constructor
  · suffices h : 0 ≤ Real.exp t - (1 + t + t ^ 2 / 2) by linarith only [h]
    refine nonneg_on_Ici_of_deriv (f := fun s => Real.exp s - (1 + s + s ^ 2 / 2))
      (f' := fun s => Real.exp s - (1 + s)) (by norm_num) ?_ ?_ ?_ ht0
    · intro x _; fun_prop
    · intro x _
      have hp : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2) (1 + x) x := by
        have h := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)
        refine h.congr_deriv ?_; norm_num
      exact (Real.hasDerivAt_exp x).sub hp
    · intro x _; linarith [Real.add_one_le_exp x]
  · intro ht14
    have he14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 4 : ℝ), sq_nonneg (Real.exp (1 / 4 : ℝ) - 4 / 3),
        sq_nonneg ((Real.exp (1 / 4 : ℝ)) ^ 2 - (4 / 3 : ℝ) ^ 2)]
    have hg_nn : ∀ s, 0 ≤ s → s ≤ 1 / 4 → 0 ≤ 1 + (4 / 3) * s - Real.exp s := by
      intro s hs0 hs14
      refine nonneg_on_Icc_of_deriv (b := 1 / 4) (by norm_num)
        (f := fun y => 1 + (4 / 3) * y - Real.exp y) (f' := fun y => 4 / 3 - Real.exp y)
        (by norm_num) ?_ ?_ ?_ hs0 hs14
      · intro x _; fun_prop
      · intro x _
        have hp : HasDerivAt (fun y : ℝ => 1 + (4 / 3) * y) (4 / 3) x := by
          have h := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (4 / 3))
          refine h.congr_deriv ?_; norm_num
        exact hp.sub (Real.hasDerivAt_exp x)
      · intro x hx
        have hex : Real.exp x ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (Set.mem_Ioo.mp hx).2.le
        linarith only [hex, he14]
    suffices h : 0 ≤ 1 + t + (2 / 3) * t ^ 2 - Real.exp t by linarith only [h]
    refine nonneg_on_Icc_of_deriv (b := 1 / 4) (by norm_num)
      (f := fun y => 1 + y + (2 / 3) * y ^ 2 - Real.exp y)
      (f' := fun y => 1 + (4 / 3) * y - Real.exp y) (by norm_num) ?_ ?_ ?_ ht0 ht14
    · intro x _; fun_prop
    · intro x _
      have hp : HasDerivAt (fun y : ℝ => 1 + y + (2 / 3) * y ^ 2) (1 + (4 / 3) * x) x := by
        have h := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).const_mul (2 / 3))
        refine h.congr_deriv ?_; norm_num; ring
      exact hp.sub (Real.hasDerivAt_exp x)
    · intro x hx
      have hm := Set.mem_Ioo.mp hx
      exact hg_nn x hm.1.le hm.2.le

/-- Explicit superharmonic barrier for `r = 2`, ALL `10 ≤ q` (`uPot g k < 1` for `k < q`). -/
theorem uPot_lt_one_r2_ge_10 {q : ℕ} (hq : 10 ≤ q) {g : ℕ → ℝ}
    (pg : Function.Periodic g (q * 2 + 1)) (eg : Equation q (q * 2 + 1) g)
    {k : ℕ} (hk : k < q) :
    uPot g k < 1 := by
  set n := q * 2 + 1
  set r : ℝ := ((q : ℝ) - 2) / (q : ℝ)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq10 : (10 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hrpos : 0 < r := div_pos (by linarith only [hq10]) hqpos
  have hr_ge : (4 / 5 : ℝ) ≤ r := by
    dsimp [r]; rw [le_div_iff₀ hqpos]; linarith only [hq10]
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [div_lt_one hqpos]; linarith only [hq10]
  have hrq_pos : 0 < r * (1 + r ^ q) := mul_pos hrpos (by positivity)
  let V : ℕ → ℝ := fun j =>
    let u := j % n
    if u ≤ q then 1 - r ^ u else 1 + r ^ (u - q)
  let U : ℕ → ℝ := fun j => V j / (r * (1 + r ^ q))
  have pV : Function.Periodic V n := fun i => by simp [V, Nat.add_mod_right]
  have pU : Function.Periodic U n := fun i => by simp [U, pV i]
  have hU0 : U 0 = 0 := by simp [U, V]
  have hL_V : ∀ i, (i + 1) % n ≠ 0 →
      (q : ℝ) * (r * (1 + r ^ q)) * pulse n (i + 1 + q) ≤ LOp q V i := by
    intro i hi
    set j := (i + 1) % n
    have hj0 : 0 < j := Nat.pos_of_ne_zero hi
    have hjn : j < n := Nat.mod_lt _ (by omega)
    have himod : i % n = j - 1 := by
      have h1 : (i % n + 1) % n = j := by
        change (i % n + 1) % n = (i + 1) % n
        rw [Nat.add_mod i 1 n, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hlt : i % n < n := Nat.mod_lt i (by omega)
      by_cases he : i % n + 1 = n
      · rw [he, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega : i % n + 1 < n)] at h1; omega
    have hiqmod : (i + q) % n = if j ≤ q + 1 then j + q - 1 else j - q - 2 := by
      have h1 : (i + q) % n = (i % n + q) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q < n)]
      rw [h1, himod]
      split_ifs with hjq
      · rw [show j - 1 + q = j + q - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · rw [show j - 1 + q = (j - q - 2) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hpiq : pulse n (i + 1 + q) = if j = q + 1 then 1 else 0 := by
      unfold pulse
      have h1 : (i + 1 + q) % n = (j + q) % n := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q < n)]
      rw [h1]
      by_cases hje : j = q + 1
      · rw [hje]; simp [show q + 1 + q = n by omega]
      · simp only [hje, ite_false]
        by_cases hjlt : j < q + 1
        · rw [Nat.mod_eq_of_lt (by omega : j + q < n)]
          exact ite_eq_right (by omega)
        · rw [show j + q = (j - q - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : j - q - 1 < n)]
          exact ite_eq_right (by omega)
    dsimp only [LOp, V]
    change (q : ℝ) * (r * (1 + r ^ q)) * pulse n (i + 1 + q) ≤
      (q : ℝ) * (if j ≤ q then 1 - r ^ j else 1 + r ^ (j - q)) -
      ((q : ℝ) - 1) * (if i % n ≤ q then 1 - r ^ (i % n) else 1 + r ^ (i % n - q)) -
      (if (i + q) % n ≤ q then 1 - r ^ ((i + q) % n) else 1 + r ^ ((i + q) % n - q))
    rw [himod, hiqmod, hpiq]
    have hqr : (q : ℝ) * r = (q : ℝ) - 2 := by dsimp [r]; field_simp [hqpos.ne']
    by_cases hj1 : j = 1
    · rw [hj1]
      simp only [show 1 ≤ q by omega, show 1 - 1 = 0 by omega, show 0 ≤ q by omega,
        show 1 ≤ q + 1 by omega, show 1 + q - 1 = q by omega, show ¬(1 = q + 1) by omega,
        le_rfl, ite_true, ite_false, pow_zero, pow_one, mul_zero, sub_self, sub_zero]
      have : (q : ℝ) * (1 - r) - (1 - r ^ q) = 1 + r ^ q := by linarith only [hqr]
      linarith only [this, pow_nonneg hrpos.le q]
    · by_cases hjq : j ≤ q
      · simp only [hjq, show j - 1 ≤ q by omega, show j ≤ q + 1 by omega,
          show ¬(j + q - 1 ≤ q) by omega, show ¬(j = q + 1) by omega, ite_true, ite_false,
          mul_zero, show j + q - 1 - q = j - 1 by omega]
        have hrj : r ^ j = r ^ (j - 1) * r := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        rw [hrj]
        have hzero : (q : ℝ) * (1 - r ^ (j - 1) * r) - ((q : ℝ) - 1) * (1 - r ^ (j - 1)) -
            (1 + r ^ (j - 1)) = 0 := by linear_combination -(r ^ (j - 1)) * hqr
        linarith only [hzero]
      · by_cases hjq1 : j = q + 1
        · rw [hjq1]
          simp only [show ¬(q + 1 ≤ q) by omega, show q + 1 - 1 = q by omega, le_rfl,
            show ¬(q + 1 + q - 1 ≤ q) by omega, show q + 1 - q = 1 by omega,
            show q + 1 + q - 1 - q = q by omega, ite_true, ite_false, pow_one, mul_one]
          have heq : (q : ℝ) * (1 + r) - ((q : ℝ) - 1) * (1 - r ^ q) - (1 + r ^ q) =
              (q : ℝ) * (r * (1 + r ^ q)) := by linear_combination -(r ^ q) * hqr
          linarith only [heq]
        · have hjge : q + 2 ≤ j := by omega
          simp only [show ¬(j ≤ q) by omega, show ¬(j - 1 ≤ q) by omega,
            show ¬(j ≤ q + 1) by omega, show j - q - 2 ≤ q by omega,
            show ¬(j = q + 1) by omega, ite_true, ite_false, mul_zero]
          set m := j - q - 2
          have hm1 : j - 1 - q = m + 1 := by omega
          have hm2 : j - q = m + 2 := by omega
          rw [hm1, hm2, pow_succ r (m + 1), pow_succ r m]
          have heq : (q : ℝ) * (1 + r ^ m * r * r) - ((q : ℝ) - 1) * (1 + r ^ m * r) -
              (1 - r ^ m) = r ^ m * (2 / (q : ℝ)) := by
            have hqr2 : (q : ℝ) * r ^ 2 - ((q : ℝ) - 1) * r + 1 = 2 / (q : ℝ) := by
              dsimp [r]; field_simp [hqpos.ne']; ring
            linear_combination r ^ m * hqr2
          rw [heq]; positivity
  have hle : uPot g k ≤ U k := by
    apply superharmonic_le (by omega) (by omega) pg eg pU hU0
    intro i hi
    dsimp only [U]
    have hdiv : LOp q (fun j => V j / (r * (1 + r ^ q))) i = LOp q V i / (r * (1 + r ^ q)) := by
      dsimp only [LOp]; ring
    rw [hdiv, le_div_iff₀ hrq_pos]
    linarith only [hL_V i hi]
  -- Now prove `U k < 1` via `r ^ (q - 1) > 1 / 8` and `2 / q ≤ 1 / 5 < (1 / 8) * (41 / 25)`.
  have hUk : U k = (1 - r ^ k) / (r * (1 + r ^ q)) := by
    dsimp only [U, V]
    rw [Nat.mod_eq_of_lt (by omega : k < n), ite_eq_left (by omega : k ≤ q)]
  have hrk : r ^ (q - 1) ≤ r ^ k := pow_le_pow_of_le_one hrpos.le hr_lt1.le (by omega)
  suffices hstrict : 1 - r ^ (q - 1) < r * (1 + r ^ q) by
    refine lt_of_le_of_lt hle ?_
    rw [hUk, div_lt_one hrq_pos]; linarith only [hstrict, hrk]
  -- Reduce to `2 / q < r ^ (q - 1) * (1 + r ^ 2)` and prove `1 / 8 < r ^ (q - 1)`.
  have hinv_r : r ^ (q - 1) > 1 / 8 := by
    set x : ℝ := 2 / ((q : ℝ) - 2)
    have hqm2 : (8 : ℝ) ≤ (q : ℝ) - 2 := by linarith only [hq10]
    have hxpos : 0 < x := by dsimp [x]; positivity
    have hx14 : x ≤ 1 / 4 := by dsimp [x]; rw [div_le_iff₀ (by linarith)]; linarith only [hqm2]
    have h1x : 1 + x = 1 / r := by dsimp [x, r]; field_simp [hqpos.ne', (by linarith : (q : ℝ) - 2 ≠ 0)]; ring
    have hlog := log_one_add_le_cubic hxpos.le
    have hmul_log : ((q - 1 : ℕ) : ℝ) * Real.log (1 + x) ≤ 2 + 1 / 64 := by
      have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      rw [hq1]
      have h1 : ((q : ℝ) - 1) * Real.log (1 + x) ≤ ((q : ℝ) - 1) * (x - x ^ 2 / 2 + x ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left hlog (by linarith)
      have h2 : ((q : ℝ) - 1) * (x - x ^ 2 / 2 + x ^ 3 / 3) =
          2 + (2 / 3) * (1 / ((q : ℝ) - 2) ^ 2) + (8 / 3) * (1 / ((q : ℝ) - 2) ^ 3) := by
        dsimp [x]; field_simp [(by linarith : (q : ℝ) - 2 ≠ 0)]; ring
      have h3 : 1 / ((q : ℝ) - 2) ^ 2 ≤ 1 / 64 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have h4 : 1 / ((q : ℝ) - 2) ^ 3 ≤ 1 / 512 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith only [h1, h2, h3, h4]
    have hexp_lt : Real.exp (2 + 1 / 64 : ℝ) < 8 := by
      have h1 : Real.exp (2 + 1 / 64 : ℝ) = (Real.exp 1) ^ 2 * Real.exp (1 / 64) := by
        rw [Real.exp_add, show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have he1 := Real.exp_one_lt_d9
      have he164 := (exp_pos_quad_bounds (by norm_num : (0 : ℝ) ≤ 1 / 64)).2 (by norm_num)
      rw [h1]
      nlinarith only [he1, he164, Real.exp_pos 1, Real.exp_pos (1 / 64)]
    have hpow_eq : (1 / r) ^ (q - 1) = Real.exp (((q - 1 : ℕ) : ℝ) * Real.log (1 + x)) := by
      rw [← h1x, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hlt8 : (1 / r) ^ (q - 1) < 8 := by
      rw [hpow_eq]; exact (Real.exp_le_exp.mpr hmul_log).trans_lt hexp_lt
    rw [one_div, inv_pow, inv_lt_comm₀ (pow_pos hrpos _) (by norm_num)] at hlt8
    simpa [one_div] using hlt8
  have h1r2 : (41 / 25 : ℝ) ≤ 1 + r ^ 2 := by nlinarith only [hr_ge]
  have h2q : 2 / (q : ℝ) ≤ 1 / 5 := by rw [div_le_iff₀ hqpos]; linarith only [hq10]
  have hrq_eq : r * r ^ q = r ^ (q - 1) * r ^ 2 := by
    rw [← pow_succ', ← pow_add, show (q - 1) + 2 = q + 1 by omega]
  have h1mr : 1 - r = 2 / (q : ℝ) := by dsimp [r]; field_simp [hqpos.ne']; ring
  nlinarith only [hinv_r, h1r2, h2q, hrq_eq, h1mr, hrpos]

/-- Generic `ℤ`-table superharmonic verifier for `r = 2` finite base cases (`3 ≤ q ≤ 9`). -/
theorem uPot_lt_one_r2_of_int_table {q : ℕ} (hq : 3 ≤ q) (D : ℕ) (hD : 0 < D)
    (U : List ℤ) (_hlen : U.length = 2 * q + 1)
    (h0 : U.getD 0 0 = 0)
    (hlo : (List.range q).all (fun k => decide (U.getD k 0 < (D : ℤ))) = true)
    (hsup : (List.range (2 * q)).all (fun i =>
      let j := i + 1
      let iq := (i + q) % (2 * q + 1)
      let rhs : ℤ := if j = q + 1 then (q : ℤ) * (D : ℤ) else 0
      decide (rhs ≤ (q : ℤ) * U.getD j 0 - ((q : ℤ) - 1) * U.getD i 0 - U.getD iq 0)) = true)
    {g : ℕ → ℝ} (pg : Function.Periodic g (q * 2 + 1)) (eg : Equation q (q * 2 + 1) g)
    {k : ℕ} (hk : k < q) :
    uPot g k < 1 := by
  set n := q * 2 + 1
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let Uf : ℕ → ℝ := fun j => (U.getD (j % n) 0 : ℝ) / (D : ℝ)
  have pUf : Function.Periodic Uf n := fun i => by simp [Uf, Nat.add_mod_right]
  have hUf0 : Uf 0 = 0 := by
    dsimp only [Uf]
    rw [Nat.zero_mod, h0]
    simp
  have hle : uPot g k ≤ Uf k := by
    apply superharmonic_le (by omega) (by omega) pg eg pUf hUf0
    intro i hi
    have hi_mod : i % n < 2 * q := by
      have h1 : i % n < n := Nat.mod_lt i (by omega)
      by_contra! hge
      have heq : i % n = 2 * q := by omega
      have h2 : (i + 1) % n = (i % n + 1) % n := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [heq, show 2 * q + 1 = n by omega, Nat.mod_self] at h2
      exact hi h2
    set i0 := i % n
    have hcheck := List.all_eq_true.mp hsup i0 (List.mem_range.mpr hi_mod)
    have hZ : (if i0 + 1 = q + 1 then (q : ℤ) * (D : ℤ) else 0) ≤
        (q : ℤ) * U.getD (i0 + 1) 0 - ((q : ℤ) - 1) * U.getD i0 0 -
          U.getD ((i0 + q) % (2 * q + 1)) 0 := of_decide_eq_true hcheck
    have hR : ((if i0 + 1 = q + 1 then (q : ℤ) * (D : ℤ) else 0 : ℤ) : ℝ) ≤
        (((q : ℤ) * U.getD (i0 + 1) 0 - ((q : ℤ) - 1) * U.getD i0 0 -
          U.getD ((i0 + q) % (2 * q + 1)) 0 : ℤ) : ℝ) := by exact_mod_cast hZ
    have hmod1 : (i + 1) % n = i0 + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : i0 + 1 < n)]
    have hmodq : (i + q) % n = (i0 + q) % (2 * q + 1) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q < n)]; congr 1; omega
    have hpq : pulse n (i + 1 + q) = if i0 + 1 = q + 1 then 1 else 0 := by
      unfold pulse
      have h1 : (i + 1 + q) % n = (i0 + 1 + q) % n := by
        rw [Nat.add_mod, hmod1, Nat.mod_eq_of_lt (by omega : q < n)]
      rw [h1]
      by_cases he : i0 + 1 = q + 1
      · simp [he, show q + 1 + q = n by omega]
      · simp only [he, ite_false]
        by_cases hlt : i0 + 1 < q + 1
        · rw [Nat.mod_eq_of_lt (by omega : i0 + 1 + q < n)]; exact ite_eq_right (by omega)
        · rw [show i0 + 1 + q = (i0 - q) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i0 - q < n)]
          exact ite_eq_right (by omega)
    dsimp only [LOp, Uf]
    rw [hmod1, hmodq, hpq]
    have hdiv : (q : ℝ) * ((U.getD (i0 + 1) 0 : ℝ) / (D : ℝ)) -
        ((q : ℝ) - 1) * ((U.getD i0 0 : ℝ) / (D : ℝ)) -
        (U.getD ((i0 + q) % (2 * q + 1)) 0 : ℝ) / (D : ℝ) =
      (((q : ℤ) * U.getD (i0 + 1) 0 - ((q : ℤ) - 1) * U.getD i0 0 -
        U.getD ((i0 + q) % (2 * q + 1)) 0 : ℤ) : ℝ) / (D : ℝ) := by
      push_cast; ring
    rw [hdiv, le_div_iff₀ hDpos]
    by_cases he : i0 + 1 = q + 1
    · simp only [he, ite_true] at hR ⊢
      push_cast at hR ⊢
      linarith only [hR]
    · simp only [he, ite_false] at hR ⊢
      push_cast at hR ⊢
      linarith only [hR]
  have hlt_k : U.getD k 0 < (D : ℤ) :=
    of_decide_eq_true (List.all_eq_true.mp hlo k (List.mem_range.mpr hk))
  have hUf_lt : Uf k < 1 := by
    dsimp only [Uf]
    rw [Nat.mod_eq_of_lt (by omega : k < n), div_lt_one hDpos]
    exact_mod_cast hlt_k
  exact lt_of_le_of_lt hle hUf_lt

/-- **Complete `r = 2` Sign Law for EVERY `3 ≤ q`** (`n = 2 * q + 1`). -/
theorem signLaw_r2 {q : ℕ} (hq : 3 ≤ q) : SignLaw q (q * 2 + 1) := by
  intro g pg eg
  apply signLaw_r2_of_lt_one hq pg eg
  intro k hk
  by_cases h10 : 10 ≤ q
  · exact uPot_lt_one_r2_ge_10 h10 pg eg hk
  · interval_cases q
    · exact uPot_lt_one_r2_of_int_table (by omega) 100 (by omega)
        [0, 36, 93, 108, 207, 138, 104] (by decide) (by decide) (by decide) (by decide) pg eg hk
    · exact uPot_lt_one_r2_of_int_table (by omega) 100 (by omega)
        [0, 27, 73, 94, 103, 206, 156, 124, 113] (by decide) (by decide) (by decide) (by decide) pg eg hk
    · exact uPot_lt_one_r2_of_int_table (by omega) 100 (by omega)
        [0, 19, 56, 77, 88, 94, 198, 159, 131, 117, 109] (by decide) (by decide) (by decide) (by decide) pg eg hk
    · exact uPot_lt_one_r2_of_int_table (by omega) 100 (by omega)
        [0, 17, 49, 70, 84, 92, 98, 202, 169, 145, 130, 121, 116] (by decide) (by decide) (by decide) (by decide) pg eg hk
    · exact uPot_lt_one_r2_of_int_table (by omega) 100 (by omega)
        [0, 15, 43, 62, 76, 86, 93, 98, 202, 174, 152, 138, 128, 122, 117] (by decide) (by decide) (by decide) (by decide) pg eg hk
    · exact uPot_lt_one_r2_of_int_table (by omega) 100 (by omega)
        [0, 13, 38, 56, 70, 80, 88, 94, 99, 202, 178, 158, 144, 134, 127, 122, 119] (by decide) (by decide) (by decide) (by decide) pg eg hk
    · exact uPot_lt_one_r2_of_int_table (by omega) 100 (by omega)
        [0, 12, 34, 52, 65, 75, 84, 90, 95, 99, 203, 181, 163, 150, 140, 133, 127, 124, 121] (by decide) (by decide) (by decide) (by decide) pg eg hk

/-! ### Section 4: Case `3 ≤ r` (`n = q * r + 1`, ALL `3 ≤ q`) — Green's Identity, `w_0 + w_1`, & Pullback `y_m` -/

/-- Uniform `(q - 1)`-step averaging operator `(I - T) v(i)`. -/
noncomputable def TOp (q : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  v i - (∑ j ∈ range (q - 1), v (i + 1 + j)) / ((q : ℝ) - 1)

/-- Telescoping bridge between `TOp` and `LOp`:
`((q - 1) : ℝ) * (TOp q v (i + 1) - TOp q v i) = LOp q v i`. -/
theorem TOp_step {q : ℕ} (hq : 2 ≤ q) (v : ℕ → ℝ) (i : ℕ) :
    ((q : ℝ) - 1) * (TOp q v (i + 1) - TOp q v i) = LOp q v i := by
  have hq1ne : ((q : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have htel : ∑ j ∈ range (q - 1), v (i + 1 + 1 + j) - ∑ j ∈ range (q - 1), v (i + 1 + j) =
      v (i + q) - v (i + 1) := by
    have h1 := Finset.sum_range_succ (fun j => v (i + 1 + j)) (q - 1)
    have h2 := Finset.sum_range_succ' (fun j => v (i + 1 + j)) (q - 1)
    have heq1 : v (i + 1 + (q - 1)) = v (i + q) := by congr 1; omega
    have heq2 : ∑ k ∈ range (q - 1), v (i + 1 + (k + 1)) = ∑ j ∈ range (q - 1), v (i + 1 + 1 + j) :=
      Finset.sum_congr rfl (fun k _ => by congr 1; omega)
    rw [heq1] at h1
    rw [heq2, Nat.add_zero] at h2
    linarith only [h1, h2]
  dsimp only [TOp, LOp]
  field_simp [hq1ne]
  linarith only [htel]

/-- **10-Line Exact Green's Identity** for `TOp q (uPot g)` (ALL `2 ≤ q`, `1 ≤ r`):
`TOp q (uPot g) i = -(q^2 / ((q - 1) * n)) + (if L ≤ i % n then q / (q - 1) else 0)`. -/
theorem green_identity_TOp {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) {g : ℕ → ℝ}
    (pg : Function.Periodic g (q * r + 1)) (eg : Equation q (q * r + 1) g) (i : ℕ) :
    let n := q * r + 1
    let L := n - q
    TOp q (uPot g) i =
      -((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (n : ℝ))) +
        (if L ≤ i % n then (q : ℝ) / ((q : ℝ) - 1) else 0) := by
  intro n L
  have hqr : q ≤ q * r := Nat.le_mul_of_pos_right q hr
  have hq1ne : ((q : ℝ) - 1) ≠ 0 := by
    have hgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpu : Function.Periodic (uPot g) n := uPot_periodic pg
  have hpT : Function.Periodic (TOp q (uPot g)) n := by
    intro k; dsimp only [TOp]
    rw [hpu k]
    congr 2
    exact Finset.sum_congr rfl (fun j _ => by rw [show k + n + 1 + j = (k + 1 + j) + n by omega, hpu])
  -- Step 1: exact recurrence on `k ∈ {0, ..., n - 1}`:
  have hval : ∀ k < n,
      TOp q (uPot g) k = TOp q (uPot g) 0 + (if L ≤ k then (q : ℝ) / ((q : ℝ) - 1) else 0) := by
    intro k hk
    induction k with
    | zero =>
      have hL0 : ¬(L ≤ 0) := by omega
      simp [hL0]
    | succ k ih =>
      have hprev := ih (by omega)
      have hst := TOp_step hq (uPot g) k
      rw [LOp_uPot eg k] at hst
      have hp1 : pulse n (k + 1) = 0 := by
        unfold pulse; rw [Nat.mod_eq_of_lt hk]; exact ite_eq_right (by omega)
      have hpq : pulse n (k + 1 + q) = if k + 1 = L then 1 else 0 := by
        unfold pulse
        by_cases hL : k + 1 = L
        · simp [hL, show L + q = n by omega]
        · simp only [hL, ite_false]
          by_cases hlt : k + 1 < L
          · rw [Nat.mod_eq_of_lt (by omega : k + 1 + q < n)]; exact ite_eq_right (by omega)
          · rw [show k + 1 + q = (k + 1 - L) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : k + 1 - L < n)]
            exact ite_eq_right (by omega)
      rw [hp1, hpq, sub_zero] at hst
      have hdiff : TOp q (uPot g) (k + 1) - TOp q (uPot g) k =
          (if k + 1 = L then (q : ℝ) / ((q : ℝ) - 1) else 0) := by
        split_ifs at hst ⊢
        · rw [mul_one] at hst; exact (eq_div_iff hq1ne).mpr (by linarith only [hst])
        · rw [mul_zero] at hst; exact (mul_eq_zero.mp hst).resolve_left hq1ne
      by_cases hL : k + 1 = L
      · simp only [hL, ite_true, le_rfl, show ¬(L ≤ k) by omega, ite_false, add_zero] at hprev hdiff ⊢
        linarith only [hprev, hdiff]
      · simp only [hL, ite_false] at hdiff
        by_cases hLk : L ≤ k
        · have hLk1 : L ≤ k + 1 := by omega
          simp only [hLk, hLk1, ite_true] at hprev ⊢
          linarith only [hprev, hdiff]
        · have hLk1 : ¬(L ≤ k + 1) := by omega
          simp only [hLk, hLk1, ite_false] at hprev ⊢
          linarith only [hprev, hdiff]
  -- Step 2: `∑ k ∈ range n, TOp q (uPot g) k = 0` determines `TOp q (uPot g) 0 = -q^2 / ((q - 1) * n)`.
  have hsum_zero : ∑ k ∈ range n, TOp q (uPot g) k = 0 := by
    dsimp only [TOp]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm]
    have hshift : ∀ j ∈ range (q - 1), ∑ k ∈ range n, uPot g (k + 1 + j) = ∑ k ∈ range n, uPot g k := by
      intro j _
      have hstep1 : ∀ m, ∑ k ∈ range n, uPot g (k + m) = ∑ k ∈ range n, uPot g k := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [← ihm]
          have h1 := Finset.sum_range_succ (fun k => uPot g (k + m)) n
          have h2 := Finset.sum_range_succ' (fun k => uPot g (k + m)) n
          have hper : uPot g (n + m) = uPot g (0 + m) := by
            rw [Nat.add_comm n m, hpu m, zero_add]
          have heq : ∑ k ∈ range n, uPot g (k + (m + 1)) = ∑ k ∈ range n, uPot g (k + 1 + m) :=
            Finset.sum_congr rfl (fun k _ => by congr 1; omega)
          rw [heq]; linarith only [h1, h2, hper]
      simpa [Nat.add_assoc] using hstep1 (1 + j)
    rw [Finset.sum_congr rfl hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hq1, mul_div_cancel_left₀ _ hq1ne, sub_self]
  have hsum_eval : ∑ k ∈ range n, TOp q (uPot g) k =
      (n : ℝ) * TOp q (uPot g) 0 + (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) := by
    rw [Finset.sum_congr rfl (fun k hk => hval k (mem_range.mp hk)),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    have hfilter : ∑ k ∈ range n, (if L ≤ k then (q : ℝ) / ((q : ℝ) - 1) else 0) =
        (((range n).filter (fun k => L ≤ k)).card : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((range n).filter (fun k => L ≤ k)).card = q := by
      have heq : (range n).filter (fun k => L ≤ k) = Finset.Ico L n := by
        ext k; simp [Finset.mem_Ico]; omega
      rw [heq, Nat.card_Ico]; omega
    rw [hfilter, hcard]
  have hT0 : TOp q (uPot g) 0 = -((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (n : ℝ))) := by
    have h0 : (n : ℝ) * TOp q (uPot g) 0 + (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) = 0 := by
      linarith only [hsum_zero, hsum_eval]
    field_simp [hq1ne, hnpos.ne'] at h0 ⊢
    linarith only [h0]
  rw [← hpT.map_mod_nat i, hval (i % n) (Nat.mod_lt i (by omega)), hT0]

/-- Exact pullback parameter `y_m = λ^m - 1 - (m / (q - 1)) * λ^{m - q}` (`1 ≤ m ≤ q - 1`). -/
noncomputable def yPull (q m : ℕ) : ℝ :=
  let lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  lam ^ m - 1 - (m : ℝ) / ((q : ℝ) - 1) * (lam ^ (q - m))⁻¹

/-- **1-line recurrence** for `yPull`:
`yPull q (m + 1) = λ * yPull q m + (1 / (q - 1)) * (1 - λ^{-(q - (m + 1))})`. -/
theorem yPull_step {q m : ℕ} (hq : 3 ≤ q) (hm : m + 1 < q) :
    let lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    yPull q (m + 1) = lam * yPull q m + (1 - (lam ^ (q - (m + 1)))⁻¹) / ((q : ℝ) - 1) := by
  intro lam
  have hq1ne : ((q : ℝ) - 1) ≠ 0 := by
    have hgt : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
    linarith
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hlam_ne : lam ≠ 0 := div_ne_zero hqne hq1ne
  have hpow : lam * (lam ^ (q - m))⁻¹ = (lam ^ (q - (m + 1)))⁻¹ := by
    have h1 : q - m = (q - (m + 1)) + 1 := by omega
    rw [h1, pow_succ, mul_inv, ← mul_assoc, mul_comm lam, mul_assoc, mul_inv_cancel₀ hlam_ne, mul_one]
  dsimp only [yPull]
  change lam ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℝ) / ((q : ℝ) - 1) * (lam ^ (q - (m + 1)))⁻¹ =
    lam * (lam ^ m - 1 - (m : ℝ) / ((q : ℝ) - 1) * (lam ^ (q - m))⁻¹) +
      (1 - (lam ^ (q - (m + 1)))⁻¹) / ((q : ℝ) - 1)
  rw [pow_succ', Nat.cast_add, Nat.cast_one]
  have hsub : lam - 1 = 1 / ((q : ℝ) - 1) := by dsimp [lam]; field_simp [hq1ne]; ring
  have h2 : lam * ((m : ℝ) / ((q : ℝ) - 1) * (lam ^ (q - m))⁻¹) =
      (m : ℝ) / ((q : ℝ) - 1) * (lam ^ (q - (m + 1)))⁻¹ := by
    calc lam * ((m : ℝ) / ((q : ℝ) - 1) * (lam ^ (q - m))⁻¹)
        = (m : ℝ) / ((q : ℝ) - 1) * (lam * (lam ^ (q - m))⁻¹) := by ring
      _ = (m : ℝ) / ((q : ℝ) - 1) * (lam ^ (q - (m + 1)))⁻¹ := by rw [hpow]
  linear_combination hsub + h2

theorem yPull_zero (q : ℕ) : yPull q 0 = 0 := by simp [yPull]

/-- `yPull q m` is strictly increasing on `0 ≤ m ≤ q - 1`. -/
theorem yPull_mono {q : ℕ} (hq : 3 ≤ q) :
    ∀ {a b}, a ≤ b → b ≤ q - 1 → yPull q a ≤ yPull q b := by
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hgt : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
    linarith
  have hlam_gt1 : 1 < (q : ℝ) / ((q : ℝ) - 1) := by
    rw [one_lt_div hq1pos]; linarith
  have hstep : ∀ m, m + 1 < q → yPull q m ≤ yPull q (m + 1) := by
    intro m hm
    have hnn : ∀ k ≤ q - 1, 0 ≤ yPull q k := by
      intro k hk
      induction k with
      | zero => simp [yPull]
      | succ k ih =>
        have hst := yPull_step hq (by omega : k + 1 < q)
        dsimp only at hst
        have hinv_le1 : (((q : ℝ) / ((q : ℝ) - 1)) ^ (q - (k + 1)))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ hlam_gt1.le)
        have ih' := ih (by omega)
        rw [hst]
        have h1 : 0 ≤ (q : ℝ) / ((q : ℝ) - 1) * yPull q k := mul_nonneg (by linarith) ih'
        have h2 : 0 ≤ (1 - (((q : ℝ) / ((q : ℝ) - 1)) ^ (q - (k + 1)))⁻¹) / ((q : ℝ) - 1) :=
          div_nonneg (by linarith) hq1pos.le
        linarith only [h1, h2]
    have hst := yPull_step hq hm
    dsimp only at hst
    have hinv_le1 : (((q : ℝ) / ((q : ℝ) - 1)) ^ (q - (m + 1)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hlam_gt1.le)
    have hym := hnn m (by omega)
    rw [hst]
    have h1 : yPull q m ≤ (q : ℝ) / ((q : ℝ) - 1) * yPull q m := le_mul_of_one_le_left hym hlam_gt1.le
    have h2 : 0 ≤ (1 - (((q : ℝ) / ((q : ℝ) - 1)) ^ (q - (m + 1)))⁻¹) / ((q : ℝ) - 1) :=
      div_nonneg (by linarith) hq1pos.le
    linarith only [h1, h2]
  intro a b hab hb
  induction hab with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (hstep _ (by omega))

/-- **Book Proof (`yPull q m < 18 / 25` for ALL `3 ≤ q`, ALL `m ≤ q - 1`)**:
uses ONLY `log(1 + u) ≤ u - u^2/2 + u^3/3`, `exp(-t) ≤ 1 - t + t^2/2`, and `e ∈ (2.7, 2.72)`. -/
theorem yPull_lt_18_25 {q m : ℕ} (hq : 3 ≤ q) (hm : m ≤ q - 1) :
    yPull q m < 18 / 25 := by
  refine lt_of_le_of_lt (yPull_mono hq hm le_rfl) ?_
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hgt : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set u : ℝ := 1 / ((q : ℝ) - 1)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le : u ≤ 1 / 2 := by
    dsimp [u]; rw [div_le_iff₀ hq1pos]
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith only [this]
  have hlam : (q : ℝ) / ((q : ℝ) - 1) = 1 + u := by
    dsimp [u]; field_simp [hq1pos.ne']; ring
  have hy_eq : yPull q (q - 1) = (1 + u) ^ (q - 1) - 2 + 1 / (q : ℝ) := by
    dsimp only [yPull]
    rw [show q - (q - 1) = 1 by omega, pow_one, hlam]
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hq1, div_self hq1pos.ne', one_mul]
    have hinv : (1 + u)⁻¹ = ((q : ℝ) - 1) / (q : ℝ) := by
      rw [← hlam, inv_div]
    rw [hinv]
    field_simp [hqpos.ne']; ring
  rw [hy_eq]
  set t : ℝ := u / 2 - u ^ 2 / 3
  have ht_pos : 0 < t := by dsimp [t]; nlinarith only [hu_pos, hu_le]
  have ht_le : t ≤ 1 / 6 := by dsimp [t]; nlinarith only [hu_pos, hu_le]
  have hlog : ((q - 1 : ℕ) : ℝ) * Real.log (1 + u) ≤ 1 - t := by
    have h1 := log_one_add_le_cubic hu_pos.le
    have hq1 : ((q - 1 : ℕ) : ℝ) = 1 / u := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; dsimp [u]; field_simp [hq1pos.ne']
    rw [hq1]
    have h2 : (1 / u) * Real.log (1 + u) ≤ (1 / u) * (u - u ^ 2 / 2 + u ^ 3 / 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 / u) * (u - u ^ 2 / 2 + u ^ 3 / 3) = 1 - t := by
      dsimp [t]; field_simp [hu_pos.ne']; ring
    linarith only [h2, h3]
  have hpow_le : (1 + u) ^ (q - 1) ≤ Real.exp 1 * (1 - t + t ^ 2 / 2) := by
    have heq : (1 + u) ^ (q - 1) = Real.exp (((q - 1 : ℕ) : ℝ) * Real.log (1 + u)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [heq]
    calc Real.exp (((q - 1 : ℕ) : ℝ) * Real.log (1 + u))
        ≤ Real.exp (1 - t) := Real.exp_le_exp.mpr hlog
      _ = Real.exp 1 * Real.exp (-t) := by rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ Real.exp 1 * (1 - t + t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (exp_neg_taylor_bounds ht_pos.le).2.1 (Real.exp_pos 1).le
  have he_lo : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hq_inv : 1 / (q : ℝ) = u / (1 + u) := by
    dsimp [u]; field_simp [hqpos.ne', hq1pos.ne']; ring
  have hmargin : 1 / (q : ℝ) < Real.exp 1 * (t - t ^ 2 / 2) := by
    rw [hq_inv, div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + u)]
    have h1 : (11 / 12 : ℝ) * t ≤ t - t ^ 2 / 2 := by nlinarith only [ht_pos, ht_le]
    have h2 : (27 / 10 : ℝ) * ((11 / 12 : ℝ) * t) * (1 + u) ≤ Real.exp 1 * (t - t ^ 2 / 2) * (1 + u) := by
      have ha : (27 / 10 : ℝ) * ((11 / 12 : ℝ) * t) ≤ Real.exp 1 * (t - t ^ 2 / 2) :=
        mul_le_mul he_lo.le h1 (by positivity) (Real.exp_pos 1).le
      exact mul_le_mul_of_nonneg_right ha (by linarith)
    have h3 : (27 / 10 : ℝ) * ((11 / 12 : ℝ) * t) * (1 + u) =
        (33 / 80 : ℝ) * u * (3 + u - 2 * u ^ 2) := by dsimp [t]; ring
    have h4 : (3 : ℝ) ≤ 3 + u - 2 * u ^ 2 := by nlinarith only [hu_pos, hu_le]
    nlinarith only [h2, h3, h4, hu_pos]
  linarith only [hpow_le, he_hi, hmargin]

/-- Elementary `L = (q / (q - 1))^q` sandwich for ALL `11 ≤ q` (`u = 1 / (q - 1) ≤ 1 / 10`):
`e * (1 + u / 2 - u ^ 2 / 20) ≤ (1 + u) ^ q ≤ e * (1 + u / 2 + u ^ 2 / 6)`. -/
theorem lam_pow_q_bounds {q : ℕ} (hq : 11 ≤ q) :
    let u : ℝ := 1 / ((q : ℝ) - 1)
    Real.exp 1 * (1 + u / 2 - u ^ 2 / 20) ≤ (1 + u) ^ q ∧
    (1 + u) ^ q ≤ Real.exp 1 * (1 + u / 2 + u ^ 2 / 6) := by
  intro u
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hgt : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le : u ≤ 1 / 10 := by
    dsimp [u]; rw [div_le_iff₀ hq1pos]
    have hgt : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_u : (q : ℝ) = (1 + u) / u := by dsimp [u]; field_simp [hq1pos.ne']; ring
  have hpow_eq : (1 + u) ^ q = Real.exp ((q : ℝ) * Real.log (1 + u)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  constructor
  · have hlog := quartic_le_log_one_add hu_pos.le
    have harg : 1 + (u / 2 - u ^ 2 / 6) ≤ (q : ℝ) * Real.log (1 + u) := by
      have h1 : (q : ℝ) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) ≤ (q : ℝ) * Real.log (1 + u) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : (q : ℝ) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) =
          1 + u / 2 - u ^ 2 / 6 + u ^ 3 * (1 - 3 * u) / 12 := by
        rw [hq_u]; field_simp [hu_pos.ne']; ring
      have h3 : 0 ≤ u ^ 3 * (1 - 3 * u) / 12 :=
        div_nonneg (mul_nonneg (pow_nonneg hu_pos.le 3) (by linarith only [hu_le])) (by norm_num)
      linarith only [h1, h2, h3]
    set t : ℝ := u / 2 - u ^ 2 / 6
    have ht0 : 0 ≤ t := by dsimp [t]; nlinarith only [hu_pos, hu_le]
    have hexp := (exp_pos_quad_bounds ht0).1
    have hpoly : 1 + u / 2 - u ^ 2 / 20 ≤ 1 + t + t ^ 2 / 2 := by
      dsimp [t]
      have hdiff : (1 + (u / 2 - u ^ 2 / 6) + (u / 2 - u ^ 2 / 6) ^ 2 / 2) -
          (1 + u / 2 - u ^ 2 / 20) = u ^ 2 * (1 / 120 - u / 12) + u ^ 4 / 72 := by ring
      have hpos1 : 0 ≤ u ^ 2 * (1 / 120 - u / 12) := mul_nonneg (sq_nonneg u) (by linarith only [hu_le])
      linarith only [hdiff, hpos1, pow_nonneg hu_pos.le 4]
    rw [hpow_eq]
    calc Real.exp 1 * (1 + u / 2 - u ^ 2 / 20)
        ≤ Real.exp 1 * Real.exp t := mul_le_mul_of_nonneg_left (hpoly.trans hexp) (Real.exp_pos 1).le
      _ = Real.exp (1 + t) := (Real.exp_add 1 t).symm
      _ ≤ Real.exp ((q : ℝ) * Real.log (1 + u)) := Real.exp_le_exp.mpr harg
  · have hlog := log_one_add_le_cubic hu_pos.le
    have harg : (q : ℝ) * Real.log (1 + u) ≤ 1 + u / 2 := by
      have h1 : (q : ℝ) * Real.log (1 + u) ≤ (q : ℝ) * (u - u ^ 2 / 2 + u ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : (q : ℝ) * (u - u ^ 2 / 2 + u ^ 3 / 3) =
          1 + u / 2 - u ^ 2 * (1 - 2 * u) / 6 := by
        rw [hq_u]; field_simp [hu_pos.ne']; ring
      have h3 : 0 ≤ u ^ 2 * (1 - 2 * u) / 6 := by nlinarith only [hu_pos, hu_le]
      linarith only [h1, h2, h3]
    have hexp := (exp_pos_quad_bounds (by linarith : (0 : ℝ) ≤ u / 2)).2 (by linarith only [hu_le])
    rw [hpow_eq]
    calc Real.exp ((q : ℝ) * Real.log (1 + u))
        ≤ Real.exp (1 + u / 2) := Real.exp_le_exp.mpr harg
      _ = Real.exp 1 * Real.exp (u / 2) := Real.exp_add 1 (u / 2)
      _ ≤ Real.exp 1 * (1 + u / 2 + (2 / 3) * (u / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos 1).le
      _ = Real.exp 1 * (1 + u / 2 + u ^ 2 / 6) := by ring

/-! ### Section 4b: Exact `w_0 + w_1 + e_1` Decomposition, Matrix-Free Pullback & `signLaw_of_r_ge_3_bounds` -/

private theorem sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_Ico_succ_top ham, ih ham]; ring
    · have ha : a = m + 1 := by omega
      subst ha; simp

/-- Exact Block 1 profile `bVal q s = λ^s * (λ^q - λ - (s - 1)/(q - 1)) - 2 * λ`. -/
noncomputable def bVal (q s : ℕ) : ℝ :=
  let lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  lam ^ s * (lam ^ q - lam - ((s : ℝ) - 1) / ((q : ℝ) - 1)) - 2 * lam

/-- Exact Block 2 average `Fq q s = ((q - 1)/(q - s)) * ((L - 1)*(L - λ^s) - ((q - s)/(q - 1))*(λ^s + 2*λ))`. -/
noncomputable def Fq (q s : ℕ) : ℝ :=
  let lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  let L : ℝ := lam ^ q
  (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
    ((L - 1) * (L - lam ^ s) - (((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1)) * (lam ^ s + 2 * lam))

/-- Exact `r = 3` closed-form Block 1 contribution `Ew1 q t` (`3 ≤ t ≤ q`). -/
noncomputable def Ew1 (q t : ℕ) : ℝ :=
  let lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  let L : ℝ := lam ^ q
  if t ≤ 2 then 0
  else (lam ^ (q + 2 - t) / (q : ℝ)) * ((t : ℝ) - 2) *
      (L - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
    2 * lam * (1 - (lam ^ (t - 2))⁻¹)

/-- Exact tail sum of `bVal`: `∑ k ∈ Ico s q, bVal q k = (q - s) * Fq q s` for `1 ≤ s < q`. -/
theorem sum_bVal_eq_Fq {q s : ℕ} (hq : 3 ≤ q) (_hs1 : 1 ≤ s) (hsq : s < q) :
    ∑ k ∈ Finset.Ico s q, bVal q k = ((q : ℝ) - (s : ℝ)) * Fq q s := by
  set lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hgt : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
    linarith
  have hqs_ne : (q : ℝ) - (s : ℝ) ≠ 0 := by
    have hlt : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
    linarith
  have hlam_sub : lam - 1 = 1 / ((q : ℝ) - 1) := by dsimp [lam]; field_simp [hq1pos.ne']; ring
  -- Telescoping sum 1: `∑_{k=s}^{q-1} lam^k = (q - 1) * (lam^q - lam^s)`.
  have hgeom : ∑ k ∈ Finset.Ico s q, lam ^ k = ((q : ℝ) - 1) * (lam ^ q - lam ^ s) := by
    have hmul : (lam - 1) * ∑ k ∈ Finset.Ico s q, lam ^ k = lam ^ q - lam ^ s := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.Ico s q, (lam - 1) * lam ^ k = lam ^ (k + 1) - lam ^ k := by
        intro k _; rw [pow_succ']; ring
      rw [Finset.sum_congr rfl hterm, sum_Ico_telescope (fun k => lam ^ k) (by omega : s ≤ q)]
    rw [hlam_sub] at hmul
    field_simp [hq1pos.ne'] at hmul
    linarith only [hmul]
  have harith : ∑ k ∈ Finset.Ico s q, (((k : ℝ) - 1) / ((q : ℝ) - 1)) * lam ^ k =
      ((q : ℝ) - (s : ℝ)) * lam ^ s - (lam ^ q - lam ^ s) := by
    have htel : ∑ k ∈ Finset.Ico s q, ((k : ℝ) / ((q : ℝ) - 1)) * lam ^ k =
        ((q : ℝ) - (s : ℝ)) * lam ^ s := by
      have hterm : ∀ k ∈ Finset.Ico s q,
          ((k : ℝ) / ((q : ℝ) - 1)) * lam ^ k =
            (((k + 1 : ℕ) : ℝ) - (q : ℝ)) * lam ^ (k + 1) - ((k : ℝ) - (q : ℝ)) * lam ^ k := by
        intro k _
        rw [Nat.cast_add, Nat.cast_one, pow_succ']
        dsimp [lam]; field_simp [hq1pos.ne']; ring
      rw [Finset.sum_congr rfl hterm,
        sum_Ico_telescope (fun k => ((k : ℝ) - (q : ℝ)) * lam ^ k) (by omega : s ≤ q)]
      ring
    have hsplit : ∑ k ∈ Finset.Ico s q, (((k : ℝ) - 1) / ((q : ℝ) - 1)) * lam ^ k =
        ∑ k ∈ Finset.Ico s q, ((k : ℝ) / ((q : ℝ) - 1)) * lam ^ k -
        (1 / ((q : ℝ) - 1)) * ∑ k ∈ Finset.Ico s q, lam ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit, htel, hgeom]
    field_simp [hq1pos.ne']
  have hsum_b : ∑ k ∈ Finset.Ico s q, bVal q k =
      (lam ^ q - lam) * (∑ k ∈ Finset.Ico s q, lam ^ k) -
      (∑ k ∈ Finset.Ico s q, (((k : ℝ) - 1) / ((q : ℝ) - 1)) * lam ^ k) -
      ((q : ℝ) - (s : ℝ)) * (2 * lam) := by
    have hconst : ∑ _k ∈ Finset.Ico s q, (2 * lam) = ((q : ℝ) - (s : ℝ)) * (2 * lam) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : s ≤ q)]
    have hexp : ∑ k ∈ Finset.Ico s q, bVal q k =
        ∑ k ∈ Finset.Ico s q, ((lam ^ q - lam) * lam ^ k -
          (((k : ℝ) - 1) / ((q : ℝ) - 1)) * lam ^ k - 2 * lam) :=
      Finset.sum_congr rfl (fun k _ => by dsimp only [bVal]; ring)
    rw [hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hconst]
  rw [hsum_b, hgeom, harith]
  change (lam ^ q - lam) * (((q : ℝ) - 1) * (lam ^ q - lam ^ s)) -
      (((q : ℝ) - (s : ℝ)) * lam ^ s - (lam ^ q - lam ^ s)) - ((q : ℝ) - (s : ℝ)) * (2 * lam) =
    ((q : ℝ) - (s : ℝ)) * ((((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
      ((lam ^ q - 1) * (lam ^ q - lam ^ s) -
        (((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1)) * (lam ^ s + 2 * lam)))
  have hql : ((q : ℝ) - 1) * lam = (q : ℝ) := by dsimp [lam]; field_simp [hq1pos.ne']
  have hmid : (lam ^ q - lam) * (((q : ℝ) - 1) * (lam ^ q - lam ^ s)) -
      (((q : ℝ) - (s : ℝ)) * lam ^ s - (lam ^ q - lam ^ s)) - ((q : ℝ) - (s : ℝ)) * (2 * lam) =
      ((q : ℝ) - 1) * ((lam ^ q - 1) * (lam ^ q - lam ^ s)) -
        ((q : ℝ) - (s : ℝ)) * (lam ^ s + 2 * lam) := by
    linear_combination -(lam ^ q - lam ^ s) * hql
  rw [hmid]
  field_simp [hq1pos.ne', hqs_ne]

/-- Exact closed form for the `r = 3` Block 1 sum:
`(1 / q) * ∑ k ∈ Icc 3 t, λ^{-(t - k)} * bVal q (q + 2 - k) = Ew1 q t` for `3 ≤ t ≤ q`. -/
theorem sum_Ew1_eq {q t : ℕ} (hq : 3 ≤ q) (ht3 : 3 ≤ t) (htq : t ≤ q) :
    (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 3 (t + 1),
        (((q : ℝ) / ((q : ℝ) - 1)) ^ (t - k))⁻¹ * bVal q (q + 2 - k) =
      Ew1 q t := by
  set lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hgt : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
    linarith
  have hlam_pos : 0 < lam := div_pos hqpos hq1pos
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have h1minv : 1 - lam⁻¹ = 1 / (q : ℝ) := by dsimp [lam]; field_simp [hqpos.ne', hq1pos.ne']; ring
  -- Notice `lam^{-(t - k)} * lam^{q + 2 - k} = lam^{q + 2 - t}` (independent of `k`!!)!
  have hpow_cancel : ∀ k ∈ Finset.Ico 3 (t + 1),
      (lam ^ (t - k))⁻¹ * lam ^ (q + 2 - k) = lam ^ (q + 2 - t) := by
    intro k hk
    have hk_le : k ≤ t := by have := Finset.mem_Ico.mp hk; omega
    have hexp : q + 2 - k = (t - k) + (q + 2 - t) := by omega
    rw [hexp, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hlam_ne), one_mul]
  -- Termwise split into the `lam^{q+2-t}` affine-in-`k` part and the `-2*lam * lam^{-(t-k)}` geometric part:
  have hterm : ∀ k ∈ Finset.Ico 3 (t + 1),
      (lam ^ (t - k))⁻¹ * bVal q (q + 2 - k) =
        lam ^ (q + 2 - t) * (lam ^ q - lam - ((q + 1 : ℝ) - (k : ℝ)) / ((q : ℝ) - 1)) -
        2 * lam * (lam ^ (t - k))⁻¹ := by
    intro k hk
    have hk_mem := Finset.mem_Ico.mp hk
    dsimp only [bVal]
    have hcast : ((q + 2 - k : ℕ) : ℝ) - 1 = (q + 1 : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ q + 2), Nat.cast_add, Nat.cast_ofNat]; ring
    rw [hcast, mul_sub, ← mul_assoc, hpow_cancel k hk]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  -- Sum 1: `∑_{k=3}^t (q + 1 - k) = (t - 2) * (2*q - 1 - t) / 2`.
  have hsum_k : ∀ t' : ℕ, 3 ≤ t' → ∑ k ∈ Finset.Ico 3 (t' + 1), ((q + 1 : ℝ) - (k : ℝ)) =
      ((t' : ℝ) - 2) * (2 * (q : ℝ) - 1 - (t' : ℝ)) / 2 := by
    intro t' ht'3
    have hmul2 : 2 * ∑ k ∈ Finset.Ico 3 (t' + 1), ((q + 1 : ℝ) - (k : ℝ)) =
        ((t' : ℝ) - 2) * (2 * (q : ℝ) - 1 - (t' : ℝ)) := by
      induction t' with
      | zero => omega
      | succ m ih =>
        by_cases hm3 : 3 ≤ m
        · rw [Finset.sum_Ico_succ_top (by omega : 3 ≤ m + 1), mul_add, ih hm3]
          push_cast; ring
        · have hm2 : m = 2 := by omega
          subst hm2
          rw [Finset.sum_Ico_succ_top (by omega : 3 ≤ 3), Finset.Ico_self, Finset.sum_empty, zero_add]
          push_cast; ring
    linarith only [hmul2]
  have hpart1 : ∑ k ∈ Finset.Ico 3 (t + 1),
        lam ^ (q + 2 - t) * (lam ^ q - lam - ((q + 1 : ℝ) - (k : ℝ)) / ((q : ℝ) - 1)) =
      lam ^ (q + 2 - t) * (((t : ℝ) - 2) *
        (lam ^ q - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1)))) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      ← Finset.sum_div, hsum_k t ht3]
    have hcard : ((t + 1 - 3 : ℕ) : ℝ) = (t : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 3 ≤ t + 1), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
    rw [hcard]; field_simp [hq1pos.ne']
  -- Sum 2: `(1 / q) * ∑_{k=3}^t lam^{-(t - k)} = 1 - lam^{-(t - 2)}`.
  have hpart2 : ∀ t' : ℕ, 3 ≤ t' → (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 3 (t' + 1), (lam ^ (t' - k))⁻¹ =
      1 - (lam ^ (t' - 2))⁻¹ := by
    intro t' ht'3
    have htel : (1 - lam⁻¹) * ∑ k ∈ Finset.Ico 3 (t' + 1), (lam ^ (t' - k))⁻¹ =
        1 - (lam ^ (t' - 2))⁻¹ := by
      induction t' with
      | zero => omega
      | succ m ih =>
        by_cases hm3 : 3 ≤ m
        · rw [Finset.sum_Ico_succ_top (by omega : 3 ≤ m + 1)]
          have hshift : ∑ k ∈ Finset.Ico 3 (m + 1), (lam ^ (m + 1 - k))⁻¹ =
              lam⁻¹ * ∑ k ∈ Finset.Ico 3 (m + 1), (lam ^ (m - k))⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hkm : k ≤ m := by have := Finset.mem_Ico.mp hk; omega
            rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ', mul_inv]
          rw [hshift, Nat.sub_self, pow_zero, inv_one]
          have hih := ih hm3
          have hpow1 : (lam ^ (m + 1 - 2))⁻¹ = lam⁻¹ * (lam ^ (m - 2))⁻¹ := by
            rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ', mul_inv]
          rw [hpow1]
          linear_combination lam⁻¹ * hih
        · have hm2 : m = 2 := by omega
          subst hm2
          rw [Finset.sum_Ico_succ_top (by omega : 3 ≤ 3), Finset.Ico_self, Finset.sum_empty, zero_add]
          simp
    rwa [h1minv] at htel
  rw [hpart1, ← Finset.mul_sum, mul_sub]
  dsimp only [Ew1]
  rw [ite_eq_right (by omega : ¬(t ≤ 2))]
  have h2 : (1 / (q : ℝ)) * (2 * lam * ∑ k ∈ Finset.Ico 3 (t + 1), (lam ^ (t - k))⁻¹) =
      2 * lam * (1 - (lam ^ (t - 2))⁻¹) := by
    calc (1 / (q : ℝ)) * (2 * lam * ∑ k ∈ Finset.Ico 3 (t + 1), (lam ^ (t - k))⁻¹)
        = 2 * lam * ((1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 3 (t + 1), (lam ^ (t - k))⁻¹) := by ring
      _ = 2 * lam * (1 - (lam ^ (t - 2))⁻¹) := by rw [hpart2 t ht3]
  rw [h2]; ring

/-- Linear-ramp subtracted `n`-periodic potential (`n = q * r + 1`). -/
private noncomputable def vPot (q r : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  let n := q * r + 1
  let lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  uPot g (i % n) - (2 * lam / (n : ℝ)) * ((i % n : ℕ) : ℝ)

/-- Exact Block 0 profile on `[n - q, n - 1]`. -/
private noncomputable def w0Pot (q r : ℕ) (i : ℕ) : ℝ :=
  let n := q * r + 1
  let L := n - q
  let lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  if L ≤ i % n then lam ^ (n - i % n) - 2 * lam else 0

/-- Exact Block 1 profile on `[n - 2q + 1, n - q - 1]`. -/
private noncomputable def w1Pot (q r : ℕ) (i : ℕ) : ℝ :=
  let n := q * r + 1
  let L := n - q
  if L - (q - 1) ≤ i % n ∧ i % n < L then bVal q (L - i % n) else 0

/-- Residual potential `e1 = v - w0 - w1` (`e1 0 = 0`, `(I - T) e1 = 0` outside Block 2). -/
private noncomputable def e1Pot (q r : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  vPot q r g i - w0Pot q r i - w1Pot q r i

private theorem e1Pot_equations {q r : ℕ} (hq : 3 ≤ q) (hr : 3 ≤ r) {g : ℕ → ℝ}
    (pg : Function.Periodic g (q * r + 1)) (eg : Equation q (q * r + 1) g) :
    let n := q * r + 1
    let L := n - q
    let lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    Function.Periodic (e1Pot q r g) n ∧
    e1Pot q r g 0 = 0 ∧
    (∀ i ≤ L - 2 * q + 1, TOp q (e1Pot q r g) i = 0) ∧
    (∀ i, L - (q - 1) ≤ i → i < n → TOp q (e1Pot q r g) i = 0) ∧
    (∀ s, 1 ≤ s → s < q →
      ((q : ℝ) - 1) * e1Pot q r g (L - q + 1 - s) =
        (∑ j ∈ range (q - 1), e1Pot q r g (L - q + 1 - s + 1 + j)) +
          ((q : ℝ) - (s : ℝ)) * Fq q s) ∧
    (∀ t ≤ q, vPot q r g t =
      (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * vPot q r g (k + q - 1)) ∧
    (∀ t, (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ = 1 - (lam ^ t)⁻¹) := by
  set n := q * r + 1
  set L := n - q
  set lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hgt : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_ge : 2 * q + 1 ≤ L := by
    have : q * 3 ≤ q * r := Nat.mul_le_mul_left q hr
    omega
  have hL_lt : L < n := by omega
  have hpu : Function.Periodic (uPot g) n := uPot_periodic pg
  let c : ℝ := 2 * lam / (n : ℝ)
  let v : ℕ → ℝ := vPot q r g
  let w0 : ℕ → ℝ := w0Pot q r
  let w1 : ℕ → ℝ := w1Pot q r
  let e1 : ℕ → ℝ := e1Pot q r g
  have pv : Function.Periodic v n := fun i => by simp [v, vPot, n, Nat.add_mod_right]
  have pw0 : Function.Periodic w0 n := fun i => by simp [w0, w0Pot, n, Nat.add_mod_right]
  have pw1 : Function.Periodic w1 n := fun i => by simp [w1, w1Pot, n, Nat.add_mod_right]
  have pe1 : Function.Periodic e1 n := fun i => by
    change v (i + n) - w0 (i + n) - w1 (i + n) = v i - w0 i - w1 i
    rw [pv i, pw0 i, pw1 i]
  have hv0 : v 0 = 0 := by simp [v, vPot, uPot_zero]
  have hw0_lt : ∀ i < L, w0 i = 0 := fun i hi => by
    dsimp only [w0, w0Pot]; rw [Nat.mod_eq_of_lt (by omega : i < n), ite_eq_right (by omega)]
  have hw1_lt : ∀ i ≤ L - q, w1 i = 0 := fun i hi => by
    dsimp only [w1, w1Pot]; rw [Nat.mod_eq_of_lt (by omega : i < n), ite_eq_right (by omega)]
  have hw1_ge : ∀ i, L ≤ i → i < n → w1 i = 0 := fun i hi hin => by
    dsimp only [w1, w1Pot]; rw [Nat.mod_eq_of_lt hin, ite_eq_right (by omega)]
  have he1_zero : e1 0 = 0 := by
    change v 0 - w0 0 - w1 0 = 0
    rw [hv0, hw0_lt 0 (by omega), hw1_lt 0 (by omega)]; ring
  -- 2. Exact `TOp q v i` from Green's identity (`green_identity_TOp`).
  have hTv : ∀ i < n, TOp q v i =
      if i < L then 0
      else if i = L then lam
      else lam - 2 * lam * (((q : ℝ) - ((n - i : ℕ) : ℝ)) / ((q : ℝ) - 1)) := by
    intro i hi
    have hG := green_identity_TOp (by omega : 2 ≤ q) (by omega : 0 < r) pg eg i
    dsimp only at hG
    rw [Nat.mod_eq_of_lt hi] at hG
    -- Compute `TOp q (fun k => c * ((k % n : ℕ) : ℝ)) i`:
    have havg : ∑ j ∈ range (q - 1), ((i + 1 + j : ℕ) : ℝ) =
        ((q : ℝ) - 1) * ((i : ℝ) + (q : ℝ) / 2) := by
      have hsumj : ∑ j ∈ range (q - 1), (j : ℝ) = ((q : ℝ) - 1) * ((q : ℝ) - 2) / 2 := by
        have h2 : 2 * ∑ j ∈ range (q - 1), (j : ℝ) = ((q : ℝ) - 1) * ((q : ℝ) - 2) := by
          have hn := Finset.sum_range_id (q - 1)
          have hn' : 2 * ∑ j ∈ range (q - 1), j = (q - 1) * (q - 2) := by
            rw [hn]; have := Nat.mul_div_cancel' (Nat.even_mul_pred_self (q - 1)).two_dvd
            have hsub : q - 1 - 1 = q - 2 := by omega
            rw [hsub] at this; exact this
          have hcast : ((2 * ∑ j ∈ range (q - 1), j : ℕ) : ℝ) = (((q - 1) * (q - 2) : ℕ) : ℝ) := by
            exact_mod_cast hn'
          push_cast at hcast
          rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] at hcast
          norm_num at hcast; linarith only [hcast]
        linarith only [h2]
      have hterm : ∀ j ∈ range (q - 1), ((i + 1 + j : ℕ) : ℝ) = ((i : ℝ) + 1) + (j : ℝ) := by
        intro j _; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hsumj, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      ring
    -- Split by whether `i ≤ L` (no wraparound) or `L < i` (`q - (n - i)` terms wrap past `n`!).
    have hTlin : TOp q (fun k => c * ((k % n : ℕ) : ℝ)) i =
        -((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (n : ℝ))) +
          (if L < i then 2 * lam * (((q : ℝ) - ((n - i : ℕ) : ℝ)) / ((q : ℝ) - 1)) else 0) := by
      dsimp only [TOp]
      rw [Nat.mod_eq_of_lt hi, ← Finset.mul_sum]
      by_cases hiL : i ≤ L
      · have hnow : ∀ j ∈ range (q - 1), (((i + 1 + j) % n : ℕ) : ℝ) = ((i + 1 + j : ℕ) : ℝ) := by
          intro j hj; rw [Nat.mod_eq_of_lt (by have := mem_range.mp hj; omega)]
        rw [Finset.sum_congr rfl hnow, havg, ite_eq_right (by omega : ¬(L < i)), add_zero]
        dsimp only [c, lam]; field_simp [hq1pos.ne', hnpos.ne']; ring
      · have hwrap : ∑ j ∈ range (q - 1), (((i + 1 + j) % n : ℕ) : ℝ) =
            ∑ j ∈ range (q - 1), ((i + 1 + j : ℕ) : ℝ) -
              ((q - (n - i) : ℕ) : ℝ) * (n : ℝ) := by
          have hsub : ∀ j ∈ range (q - 1), (((i + 1 + j) % n : ℕ) : ℝ) =
              ((i + 1 + j : ℕ) : ℝ) - (if n ≤ i + 1 + j then (n : ℝ) else 0) := by
            intro j hj
            have hjlt := mem_range.mp hj
            by_cases hge : n ≤ i + 1 + j
            · have hmod_sub : (i + 1 + j) % n = i + 1 + j - n := by
                conv_lhs => rw [show i + 1 + j = (i + 1 + j - n) + n by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i + 1 + j - n < n)]
              rw [ite_eq_left hge, hmod_sub, Nat.cast_sub hge]
            · rw [ite_eq_right hge, sub_zero, Nat.mod_eq_of_lt (by omega : i + 1 + j < n)]
          rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hfilt : ((range (q - 1)).filter (fun j => n ≤ i + 1 + j)) =
              Finset.Ico (n - i - 1) (q - 1) := by
            ext j; simp only [mem_filter, mem_range, Finset.mem_Ico]; omega
          rw [hfilt, Nat.card_Ico]; congr 1; omega
        rw [hwrap, havg, ite_eq_left (by omega : L < i)]
        have hcast : ((q - (n - i) : ℕ) : ℝ) = (q : ℝ) - ((n - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : n - i ≤ q)]
        rw [hcast]
        dsimp only [c, lam]; field_simp [hq1pos.ne', hnpos.ne']; ring
    have hTv_sub : TOp q v i = TOp q (uPot g) i - TOp q (fun k => c * ((k % n : ℕ) : ℝ)) i := by
      dsimp only [TOp, v, vPot]
      rw [hpu.map_mod_nat i]
      have hcongr : ∑ j ∈ range (q - 1), (uPot g ((i + 1 + j) % n) - c * (((i + 1 + j) % n : ℕ) : ℝ)) =
          ∑ j ∈ range (q - 1), uPot g (i + 1 + j) - ∑ j ∈ range (q - 1), c * (((i + 1 + j) % n : ℕ) : ℝ) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => hpu.map_mod_nat (i + 1 + j))
      rw [hcongr]; ring
    have hG' : TOp q (uPot g) i =
        -((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (n : ℝ))) + (if L ≤ i then lam else 0) := by
      simpa only [n, L, lam] using hG
    rw [hTv_sub, hG', hTlin]
    by_cases h1 : i < L
    · simp only [h1, show ¬(L ≤ i) by omega, show ¬(L < i) by omega, ite_true, ite_false]; ring
    · by_cases h2 : i = L
      · subst h2; simp only [show ¬(L < L) by omega, le_rfl, ite_true, ite_false]; ring
      · simp only [h1, h2, show L ≤ i by omega, show L < i by omega, ite_true, ite_false]; ring
  -- 3. Exact `TOp q w0` on Block 0 (`L ≤ i < n`) and exact `TOp q (w0 + w1)` on Block 1 (`L - (q - 1) ≤ i < L`).
  have hTw0_blk0 : ∀ i, L ≤ i → i < n → TOp q w0 i = TOp q v i := by
    intro i hi hin
    rw [hTv i hin, ite_eq_right (by omega : ¬(i < L))]
    set m := n - i
    have hm1 : 1 ≤ m := by omega
    have hmq : m ≤ q := by omega
    dsimp only [TOp]
    have hwi : w0 i = lam ^ m - 2 * lam := by
      dsimp only [w0, w0Pot]; rw [Nat.mod_eq_of_lt hin, ite_eq_left hi]
    -- In `∑_{j=0}^{q-2} w0 (i + 1 + j)`, the terms with `j < m - 1` have `i + 1 + j ∈ [i + 1, n - 1]`
    -- (so `w0 = lam^{m - 1 - j} - 2 * lam`), while terms with `m - 1 ≤ j` wrap to `[0, q - 1 - m] < L` (`w0 = 0`)!
    have hsum_w0 : ∑ j ∈ range (q - 1), w0 (i + 1 + j) =
        ∑ k ∈ Finset.Ico 1 m, (lam ^ k - 2 * lam) := by
      have hsplit : ∑ j ∈ range (q - 1), w0 (i + 1 + j) =
          ∑ j ∈ range (m - 1), (lam ^ (m - 1 - j) - 2 * lam) := by
        have hsub : range (m - 1) ⊆ range (q - 1) := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt := mem_range.mp hj
          dsimp only [w0, w0Pot]
          rw [Nat.mod_eq_of_lt (by omega : i + 1 + j < n), ite_eq_left (by omega : L ≤ i + 1 + j)]
          congr 2; omega
        · intro j hj hnot
          have hjlt := mem_range.mp hj
          have hjge : m - 1 ≤ j := by simp only [mem_range] at hnot; omega
          dsimp only [w0, w0Pot]
          rw [show i + 1 + j = (i + 1 + j - n) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i + 1 + j - n < n),
            ite_eq_right (by omega : ¬(L ≤ i + 1 + j - n))]
      rw [hsplit]
      refine Finset.sum_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_range] at hj; simp only [Finset.mem_Ico]; omega
      · intro a ha b hb hab; simp only [mem_range] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        exact ⟨m - 1 - k, mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hgeom_m : ∑ k ∈ Finset.Ico 1 m, lam ^ k = ((q : ℝ) - 1) * (lam ^ m - lam) := by
      have hmul : (lam - 1) * ∑ k ∈ Finset.Ico 1 m, lam ^ k = lam ^ m - lam := by
        rw [Finset.mul_sum]
        have hterm : ∀ k ∈ Finset.Ico 1 m, (lam - 1) * lam ^ k = lam ^ (k + 1) - lam ^ k := by
          intro k _; rw [pow_succ']; ring
        rw [Finset.sum_congr rfl hterm, sum_Ico_telescope (fun k => lam ^ k) hm1, pow_one]
      have hsub : lam - 1 = 1 / ((q : ℝ) - 1) := by dsimp [lam]; field_simp [hq1pos.ne']; ring
      rw [hsub] at hmul; field_simp [hq1pos.ne'] at hmul; linarith only [hmul]
    rw [hwi, hsum_w0, Finset.sum_sub_distrib, hgeom_m, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hm1, Nat.cast_one]
    by_cases hiL : i = L
    · rw [ite_eq_left hiL]
      have hmeq : m = q := by omega
      rw [hmeq]; field_simp [hq1pos.ne']; ring
    · rw [ite_eq_right hiL]
      field_simp [hq1pos.ne']; ring
  -- On Block 1 (`i = L - k`, `1 ≤ k ≤ q - 1`), `(I - T)(w0 + w1)(i) = 0`!
  have hTw_blk1 : ∀ i, L - (q - 1) ≤ i → i < L → TOp q (fun j => w0 j + w1 j) i = 0 := by
    intro i hi1 hi2
    set k := L - i
    have hk1 : 1 ≤ k := by omega
    have hkq : k ≤ q - 1 := by omega
    dsimp only [TOp]
    rw [hw0_lt i hi2, zero_add]
    have hwi : w1 i = bVal q k := by
      dsimp only [w1, w1Pot]; rw [Nat.mod_eq_of_lt (by omega : i < n), ite_eq_left ⟨hi1, hi2⟩]
    -- Split `∑_{j=0}^{q-2} (w0 + w1)(i + 1 + j)` into `w1` on `[i + 1, L - 1]` (`1 ≤ s ≤ k - 1`)
    -- and `w0` on `[L, i + q - 1]` (`k + 1 ≤ m ≤ q`)!
    have hsum_w : ∑ j ∈ range (q - 1), (w0 (i + 1 + j) + w1 (i + 1 + j)) =
        (∑ s ∈ Finset.Ico 1 k, bVal q s) + (∑ m ∈ Finset.Ico (k + 1) (q + 1), (lam ^ m - 2 * lam)) := by
      have hsplit := (Finset.sum_Ico_consecutive (fun j => w0 (i + 1 + j) + w1 (i + 1 + j))
        (Nat.zero_le (k - 1)) (by omega : k - 1 ≤ q - 1)).symm
      rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at hsplit
      rw [hsplit]
      congr 1
      · refine Finset.sum_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_range] at hj; simp only [Finset.mem_Ico]; omega
        · intro a ha b hb hab; simp only [mem_range] at ha hb; omega
        · intro s hs; simp only [Finset.mem_Ico] at hs
          exact ⟨k - 1 - s, mem_range.mpr (by omega), by omega⟩
        · intro j hj
          have hjlt := mem_range.mp hj
          rw [hw0_lt (i + 1 + j) (by omega), zero_add]
          dsimp only [w1, w1Pot]
          rw [Nat.mod_eq_of_lt (by omega : i + 1 + j < n),
            ite_eq_left ⟨by omega, by omega⟩]
          congr 1; omega
      · refine Finset.sum_bij (fun j _ => n - (i + 1 + j)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro m hm; simp only [Finset.mem_Ico] at hm
          exact ⟨n - m - i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hjmem := Finset.mem_Ico.mp hj
          rw [hw1_ge (i + 1 + j) (by omega) (by omega), add_zero]
          dsimp only [w0, w0Pot]
          rw [Nat.mod_eq_of_lt (by omega : i + 1 + j < n), ite_eq_left (by omega)]
    -- Prove `((q - 1) : ℝ) * bVal q k = ∑_{s=1}^{k-1} bVal q s + ∑_{m=k+1}^q (lam^m - 2*lam)` by induction on `k`!
    have hrec : ∀ s, 1 ≤ s → s ≤ q - 1 →
        ((q : ℝ) - 1) * bVal q s =
          (∑ j ∈ Finset.Ico 1 s, bVal q j) + (∑ m ∈ Finset.Ico (s + 1) (q + 1), (lam ^ m - 2 * lam)) := by
      intro s hs1 hsq
      induction s with
      | zero => omega
      | succ m ih =>
        by_cases hm1 : 1 ≤ m
        · have hprev := ih hm1 (by omega)
          rw [Finset.sum_Ico_succ_top hm1]
          have hw0_pop : ∑ r ∈ Finset.Ico (m + 1) (q + 1), (lam ^ r - 2 * lam) =
              (lam ^ (m + 1) - 2 * lam) + ∑ r ∈ Finset.Ico (m + 2) (q + 1), (lam ^ r - 2 * lam) := by
            rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m + 1 < q + 1)]
          have hstep : ((q : ℝ) - 1) * (bVal q (m + 1) - bVal q m) =
              bVal q m - (lam ^ (m + 1) - 2 * lam) := by
            dsimp only [bVal]
            rw [pow_succ', Nat.cast_add, Nat.cast_one]
            have hql : ((q : ℝ) - 1) * lam = (q : ℝ) := by dsimp [lam]; field_simp [hq1pos.ne']
            have h1 : ((q : ℝ) - 1) * (lam - 1) = 1 := by linarith only [hql]
            dsimp [lam]; field_simp [hq1pos.ne']; ring
          linarith only [hprev, hw0_pop, hstep]
        · have hm0 : m = 0 := by omega
          subst hm0
          simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
          have hgeom : ∑ r ∈ Finset.Ico 2 (q + 1), lam ^ r =
              ((q : ℝ) - 1) * (lam ^ (q + 1) - lam ^ 2) := by
            have hmul : (lam - 1) * ∑ r ∈ Finset.Ico 2 (q + 1), lam ^ r = lam ^ (q + 1) - lam ^ 2 := by
              rw [Finset.mul_sum]
              have ht : ∀ r ∈ Finset.Ico 2 (q + 1), (lam - 1) * lam ^ r = lam ^ (r + 1) - lam ^ r := by
                intro r _; rw [pow_succ']; ring
              rw [Finset.sum_congr rfl ht,
                sum_Ico_telescope (fun r => lam ^ r) (by omega : 2 ≤ q + 1)]
            have hsub : lam - 1 = 1 / ((q : ℝ) - 1) := by dsimp [lam]; field_simp [hq1pos.ne']; ring
            rw [hsub] at hmul; field_simp [hq1pos.ne'] at hmul; linarith only [hmul]
          rw [Finset.sum_sub_distrib, hgeom, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            show q + 1 - 2 = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          dsimp only [bVal]
          rw [pow_one, pow_succ', pow_two]
          ring
    rw [hwi, hsum_w, ← hrec k hk1 hkq, mul_div_cancel_left₀ _ hq1pos.ne', sub_self]
  -- 4. Combine to get exact `TOp q e1 i` everywhere on `0 .. n - 1`!
  have hTe1_sub : ∀ i, TOp q e1 i = TOp q v i - TOp q (fun j => w0 j + w1 j) i := by
    intro i; dsimp only [TOp, e1, e1Pot]
    have hcongr : ∑ j ∈ range (q - 1), (v (i + 1 + j) - w0 (i + 1 + j) - w1 (i + 1 + j)) =
        ∑ j ∈ range (q - 1), v (i + 1 + j) - ∑ j ∈ range (q - 1), (w0 (i + 1 + j) + w1 (i + 1 + j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hcongr]; ring
  have hTe1_zero_left : ∀ i ≤ L - 2 * q + 1, TOp q e1 i = 0 := by
    intro i hi
    rw [hTe1_sub i, hTv i (by omega), ite_eq_left (by omega : i < L)]
    dsimp only [TOp]
    rw [hw0_lt i (by omega), hw1_lt i (by omega), add_zero]
    have hz : ∀ j ∈ range (q - 1), w0 (i + 1 + j) + w1 (i + 1 + j) = 0 := by
      intro j hj; have := mem_range.mp hj
      rw [hw0_lt (i + 1 + j) (by omega), hw1_lt (i + 1 + j) (by omega), add_zero]
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]; ring
  have hTe1_zero_right : ∀ i, L - (q - 1) ≤ i → i < n → TOp q e1 i = 0 := by
    intro i hi hin
    rw [hTe1_sub i]
    by_cases hiL : i < L
    · rw [hTv i hin, ite_eq_left hiL, hTw_blk1 i hi hiL, sub_zero]
    · have hw1_z : TOp q (fun j => w0 j + w1 j) i = TOp q w0 i := by
        dsimp only [TOp]
        rw [hw1_ge i (by omega) hin, add_zero]
        congr 2
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjlt := mem_range.mp hj
        by_cases hlt : i + 1 + j < n
        · rw [hw1_ge (i + 1 + j) (by omega) hlt, add_zero]
        · have hmod : w1 (i + 1 + j) = w1 (i + 1 + j - n) := by
            rw [← pw1 (i + 1 + j - n)]; congr 1; omega
          rw [hmod, hw1_lt (i + 1 + j - n) (by omega), add_zero]
      rw [hw1_z, hTw0_blk0 i (by omega) hin, sub_self]
  -- Exact Block 2 equation (`i = L - q + 1 - s`, `1 ≤ s ≤ q - 1`):
  -- `((q - 1) : ℝ) * e1 i = ∑_{j=0}^{q-2} e1 (i + 1 + j) + (q - s) * Fq q s`.
  have hTe1_blk2 : ∀ s, 1 ≤ s → s < q →
      let i := L - q + 1 - s
      ((q : ℝ) - 1) * e1 i =
        (∑ j ∈ range (q - 1), e1 (i + 1 + j)) + ((q : ℝ) - (s : ℝ)) * Fq q s := by
    intro s hs1 hsq i
    have hi_le : i ≤ L - q := by omega
    have hT := hTe1_sub i
    rw [hTv i (by omega), ite_eq_left (by omega : i < L), zero_sub] at hT
    have hTw_i : TOp q (fun j => w0 j + w1 j) i = -(((q : ℝ) - (s : ℝ)) * Fq q s) / ((q : ℝ) - 1) := by
      dsimp only [TOp]
      rw [hw0_lt i (by omega), hw1_lt i hi_le, add_zero, zero_sub]
      rw [neg_div]
      congr 1
      have hsum_w : ∑ j ∈ range (q - 1), (w0 (i + 1 + j) + w1 (i + 1 + j)) =
          ∑ k ∈ Finset.Ico s q, bVal q k := by
        have hsub : Finset.Ico (s - 1) (q - 1) ⊆ range (q - 1) := fun j hj =>
          mem_range.mpr (Finset.mem_Ico.mp hj).2
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_bij (fun j _ => L - (i + 1 + j)) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk
            exact ⟨L - k - i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj
            have hjm := Finset.mem_Ico.mp hj
            rw [hw0_lt (i + 1 + j) (by omega), zero_add]
            dsimp only [w1, w1Pot]
            rw [Nat.mod_eq_of_lt (by omega : i + 1 + j < n), ite_eq_left ⟨by omega, by omega⟩]
        · intro j hj hnot
          have hjlt := mem_range.mp hj
          have hjlt' : j < s - 1 := by simp only [Finset.mem_Ico] at hnot; omega
          rw [hw0_lt (i + 1 + j) (by omega), hw1_lt (i + 1 + j) (by omega), add_zero]
      rw [hsum_w, sum_bVal_eq_Fq hq hs1 hsq]
    rw [hTw_i, neg_div, neg_neg] at hT
    dsimp only [TOp] at hT
    field_simp [hq1pos.ne'] at hT
    linarith only [hT]
  -- 5. Forward `v(t)` representation on `1 ≤ t ≤ q` via `LOp q v i = 0` (`0 ≤ i ≤ L - 2`)!
  have hLv_zero : ∀ i ≤ L - 2, LOp q v i = 0 := by
    intro i hi
    have hL := LOp_uPot eg i
    have hp1 : pulse n (i + 1) = 0 := by
      unfold pulse; rw [Nat.mod_eq_of_lt (by omega : i + 1 < n)]; exact ite_eq_right (by omega)
    have hpq : pulse n (i + 1 + q) = 0 := by
      unfold pulse; rw [Nat.mod_eq_of_lt (by omega : i + 1 + q < n)]; exact ite_eq_right (by omega)
    rw [hp1, hpq, sub_self, mul_zero] at hL
    dsimp only [LOp, v, vPot] at hL ⊢
    rw [Nat.mod_eq_of_lt (by omega : i + 1 < n), Nat.mod_eq_of_lt (by omega : i < n),
      Nat.mod_eq_of_lt (by omega : i + q < n)]
    push_cast; linarith only [hL]
  have hv_fwd : ∀ t ≤ q,
      v t = (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * v (k + q - 1) := by
    intro t ht
    induction t with
    | zero => simp [hv0]
    | succ m ih =>
      have hprev := ih (by omega)
      have hLm := hLv_zero m (by omega)
      dsimp only [LOp] at hLm
      -- `(q : ℝ) * v (m + 1) = (q - 1) * v m + v (m + q) => v (m + 1) = lam⁻¹ * v m + (1/q) * v (m + q)`!
      have hstep : v (m + 1) = lam⁻¹ * v m + (1 / (q : ℝ)) * v (m + q) := by
        dsimp only [lam]; field_simp [hqpos.ne', hq1pos.ne']; linarith only [hLm]
      rw [hstep, hprev, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, pow_zero,
        inv_one, one_mul, show m + 1 + q - 1 = m + q by omega, mul_add]
      congr 1
      have hshift : lam⁻¹ * ((1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (m + 1), (lam ^ (m - k))⁻¹ * v (k + q - 1)) =
          (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (m + 1), (lam ^ (m + 1 - k))⁻¹ * v (k + q - 1) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkm : k ≤ m := by have := Finset.mem_Ico.mp hk; omega
        rw [← mul_assoc, show m + 1 - k = (m - k) + 1 by omega, pow_succ', mul_inv]
      exact hshift
  -- Geometric sum of weights `(1 / q) * ∑_{k=1}^t lam^{-(t - k)} = 1 - lam^{-t}`:
  have hwt_sum : ∀ t, (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ =
      1 - (lam ^ t)⁻¹ := by
    intro t
    have h1minv : 1 - lam⁻¹ = 1 / (q : ℝ) := by dsimp [lam]; field_simp [hqpos.ne', hq1pos.ne']; ring
    rw [← h1minv]
    induction t with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, pow_zero, inv_one]
      have hshift : ∑ k ∈ Finset.Ico 1 (m + 1), (lam ^ (m + 1 - k))⁻¹ =
          lam⁻¹ * ∑ k ∈ Finset.Ico 1 (m + 1), (lam ^ (m - k))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkm : k ≤ m := by have := Finset.mem_Ico.mp hk; omega
        rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ', mul_inv]
      rw [hshift, mul_add, mul_one, mul_left_comm, ih, pow_succ', mul_inv]; ring
  exact ⟨pe1, he1_zero, hTe1_zero_left, hTe1_zero_right, hTe1_blk2, hv_fwd, hwt_sum⟩

/-- **Master Reduction Theorem (`3 ≤ q`, `3 ≤ r`)**:
Given uniform bounds `Ap, Am, Ep, Em, ym, ba, bh` on `Fq`, `bVal`, `Ew1 / (1 - λ^{-t})`, and
`yPull q (q - 1)` satisfying the 4 scalar positivity margins (boundary & interior for `4 ≤ r`
and `r = 3`), `SignLaw q (q * r + 1)` holds unconditionally! -/
theorem signLaw_of_r_ge_3_bounds {q r : ℕ} (hq : 3 ≤ q) (hr : 3 ≤ r)
    (Ap Am Ep Em ym ba bh : ℝ)
    (hAp0 : 0 ≤ Ap) (hAm0 : 0 ≤ Am) (hEp0 : 0 ≤ Ep) (hEm0 : 0 ≤ Em)
    (hym_ge : yPull q (q - 1) ≤ ym) (hym_lt : ym < 1)
    (hFq_hi : ∀ s, 1 ≤ s → s < q → Fq q s ≤ Ap)
    (hFq_lo : ∀ s, 1 ≤ s → s < q → -Am ≤ Fq q s)
    (hb_all : ∀ s, 1 ≤ s → s < q → ba ≤ bVal q s + 1 / ((q : ℝ) - 1))
    (hb_pair : r = 3 → ∀ s, 2 ≤ s → s < q →
      ba + bh ≤ (bVal q s + 1 / ((q : ℝ) - 1)) + (bVal q (q + 1 - s) + 1 / ((q : ℝ) - 1)))
    (hba_le0 : ba ≤ 1 / ((q : ℝ) - 1))
    (hbh_le0 : r = 3 → bh ≤ 1 / ((q : ℝ) - 1))
    (hEw_hi : r = 3 → ∀ t, 3 ≤ t → t ≤ q →
      Ew1 q t ≤ Ep * (1 - (((q : ℝ) / ((q : ℝ) - 1)) ^ t)⁻¹))
    (hEw_lo : r = 3 → ∀ t, 3 ≤ t → t ≤ q →
      -Em * (1 - (((q : ℝ) / ((q : ℝ) - 1)) ^ t)⁻¹) ≤ Ew1 q t)
    (hbdry_r4 : 4 ≤ r →
      (Ap + ym * Am) / (1 - ym ^ 2) + (Am + ym * Ap) / (1 - ym ^ 2) < 1)
    (hint_r4 : 4 ≤ r →
      2 * ((Am + ym * Ap) / (1 - ym ^ 2)) < 1 + 2 * ba)
    (hbdry_r3 : r = 3 →
      ((Ap + ym * Em) + ym * (Am + ym * Ep)) / (1 - ym ^ 2) + Ep +
      ((Am + ym * Ep) + ym * (Ap + ym * Em)) / (1 - ym ^ 2) + Em < 1)
    (hint_r3 : r = 3 →
      2 * (((Am + ym * Ep) + ym * (Ap + ym * Em)) / (1 - ym ^ 2)) < 1 + ba + bh) :
    SignLaw q (q * r + 1) := by
  intro g pg eg
  set n := q * r + 1
  set L := n - q
  set lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hgt : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
    linarith
  have hlam_gt1 : 1 < lam := by dsimp [lam]; rw [one_lt_div hq1pos]; linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_ge : 2 * q + 1 ≤ L := by
    have : q * 3 ≤ q * r := Nat.mul_le_mul_left q hr
    omega
  have hL_lt : L < n := by omega
  let c : ℝ := 2 * lam / (n : ℝ)
  let v : ℕ → ℝ := vPot q r g
  let w0 : ℕ → ℝ := w0Pot q r
  let w1 : ℕ → ℝ := w1Pot q r
  let e1 : ℕ → ℝ := e1Pot q r g
  have hw0_lt : ∀ i < L, w0 i = 0 := fun i hi => by
    dsimp only [w0, w0Pot]; rw [Nat.mod_eq_of_lt (by omega : i < n), ite_eq_right (by omega)]
  have hw1_lt : ∀ i ≤ L - q, w1 i = 0 := fun i hi => by
    dsimp only [w1, w1Pot]; rw [Nat.mod_eq_of_lt (by omega : i < n), ite_eq_right (by omega)]
  have hw1_ge : ∀ i, L ≤ i → i < n → w1 i = 0 := fun i hi hin => by
    dsimp only [w1, w1Pot]; rw [Nat.mod_eq_of_lt hin, ite_eq_right (by omega)]
  obtain ⟨pe1, he1_zero, hTe1_zero_left, hTe1_zero_right, hTe1_blk2, hv_fwd, hwt_sum⟩ :=
    e1Pot_equations hq hr pg eg
  change Function.Periodic e1 n at pe1
  change e1 0 = 0 at he1_zero
  change ∀ i ≤ L - 2 * q + 1, TOp q e1 i = 0 at hTe1_zero_left
  change ∀ i, L - (q - 1) ≤ i → i < n → TOp q e1 i = 0 at hTe1_zero_right
  change ∀ s, 1 ≤ s → s < q →
    ((q : ℝ) - 1) * e1 (L - q + 1 - s) =
      (∑ j ∈ range (q - 1), e1 (L - q + 1 - s + 1 + j)) + ((q : ℝ) - (s : ℝ)) * Fq q s at hTe1_blk2
  change ∀ t ≤ q, v t =
    (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * v (k + q - 1) at hv_fwd
  change ∀ t, (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ = 1 - (lam ^ t)⁻¹ at hwt_sum
  -- 6. Global bounds `M_all` and `N_all` on `e1` over `range n`, and 1-step pullback via `yPull`!
  obtain ⟨iM, hiM_mem, hiM_max⟩ := exists_max_image (range n) e1 ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨iN, hiN_mem, hiN_max⟩ := exists_max_image (range n) (fun j => -e1 j) ⟨0, mem_range.mpr (by omega)⟩
  set M_all : ℝ := e1 iM
  set N_all : ℝ := -e1 iN
  have hM_ge : ∀ j, e1 j ≤ M_all := fun j =>
    pe1.map_mod_nat j ▸ hiM_max _ (mem_range.mpr (Nat.mod_lt j (by omega)))
  have hN_ge : ∀ j, -N_all ≤ e1 j := fun j => by
    have h := pe1.map_mod_nat j ▸ hiN_max _ (mem_range.mpr (Nat.mod_lt j (by omega)))
    dsimp only [N_all] at h ⊢; linarith only [h]
  have hM0 : 0 ≤ M_all := by simpa [he1_zero] using hM_ge 0
  have hN0 : 0 ≤ N_all := by have := hN_ge 0; rw [he1_zero] at this; linarith only [this]
  -- Effective `E_p, E_m` (`0` for `4 ≤ r`, `Ep, Em` for `r = 3`):
  set Ep' : ℝ := if r = 3 then Ep else 0
  set Em' : ℝ := if r = 3 then Em else 0
  have hEp'0 : 0 ≤ Ep' := by dsimp only [Ep']; split_ifs <;> linarith
  have hEm'0 : 0 ≤ Em' := by dsimp only [Em']; split_ifs <;> linarith
  -- Bound `e1 t` for `1 ≤ t ≤ q`:
  have he1_front : ∀ t, 1 ≤ t → t ≤ q →
      -(N_all + Em') * (1 - (lam ^ t)⁻¹) ≤ e1 t ∧ e1 t ≤ (M_all + Ep') * (1 - (lam ^ t)⁻¹) := by
    intro t ht1 htq
    have he1_eq_v : e1 t = v t := by
      change v t - w0 t - w1 t = v t; rw [hw0_lt t (by omega), hw1_lt t (by omega)]; ring
    rw [he1_eq_v, hv_fwd t htq]
    -- Split `v (k + q - 1) = e1 (k + q - 1) + w1 (k + q - 1)` (since `k + q - 1 < 2*q < L`, `w0 = 0`!).
    have hv_split : ∀ k ∈ Finset.Ico 1 (t + 1), v (k + q - 1) = e1 (k + q - 1) + w1 (k + q - 1) := by
      intro k hk; have hkm := Finset.mem_Ico.mp hk
      change v (k + q - 1) = v (k + q - 1) - w0 (k + q - 1) - w1 (k + q - 1) + w1 (k + q - 1)
      rw [hw0_lt (k + q - 1) (by omega)]; ring
    have hsum_split : (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * v (k + q - 1) =
        ((1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * e1 (k + q - 1)) +
        ((1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * w1 (k + q - 1)) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl (fun k hk => by rw [hv_split k hk]; ring)
    rw [hsum_split]
    -- Bound part 1 (`e1 (k + q - 1) ∈ [-N_all, M_all]`):
    have hp1_lo : -N_all * (1 - (lam ^ t)⁻¹) ≤
        (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * e1 (k + q - 1) := by
      have h1 : -N_all * (1 - (lam ^ t)⁻¹) =
          (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * (-N_all) := by
        rw [← hwt_sum t, mul_left_comm, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [h1]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
      have hw_nn : 0 ≤ (lam ^ (t - k))⁻¹ := by positivity
      nlinarith only [hN_ge (k + q - 1), hw_nn]
    have hp1_hi : (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * e1 (k + q - 1) ≤
        M_all * (1 - (lam ^ t)⁻¹) := by
      have h1 : M_all * (1 - (lam ^ t)⁻¹) =
          (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * M_all := by
        rw [← hwt_sum t, mul_left_comm, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [h1]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
      have hw_nn : 0 ≤ (lam ^ (t - k))⁻¹ := by positivity
      nlinarith only [hM_ge (k + q - 1), hw_nn]
    -- Bound part 2 (`w1` contribution: `0` if `4 ≤ r`, `Ew1 q t` if `r = 3`!):
    have h1ml_nn : 0 ≤ 1 - (lam ^ t)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hlam_gt1.le))
    have hp2 : -Em' * (1 - (lam ^ t)⁻¹) ≤
        (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * w1 (k + q - 1) ∧
        (1 / (q : ℝ)) * ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * w1 (k + q - 1) ≤
        Ep' * (1 - (lam ^ t)⁻¹) := by
      by_cases hr3 : r = 3
      · have hL_eq : L = 2 * q + 1 := by
          have : q * r = q * 3 := by rw [hr3]
          omega
        by_cases ht2 : t ≤ 2
        · have hz : ∀ k ∈ Finset.Ico 1 (t + 1), w1 (k + q - 1) = 0 := by
            intro k hk; have := Finset.mem_Ico.mp hk; exact hw1_lt (k + q - 1) (by omega)
          rw [Finset.sum_congr rfl (fun k hk => by rw [hz k hk, mul_zero]),
            Finset.sum_const_zero, mul_zero]
          exact ⟨by nlinarith only [hEm'0, h1ml_nn], by nlinarith only [hEp'0, h1ml_nn]⟩
        · have ht3 : 3 ≤ t := by omega
          have hsub : Finset.Ico 3 (t + 1) ⊆ Finset.Ico 1 (t + 1) :=
            Finset.Ico_subset_Ico_left (by omega)
          have hsum_eq : ∑ k ∈ Finset.Ico 1 (t + 1), (lam ^ (t - k))⁻¹ * w1 (k + q - 1) =
              ∑ k ∈ Finset.Ico 3 (t + 1), (lam ^ (t - k))⁻¹ * bVal q (q + 2 - k) := by
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl (fun k hk => ?_)
              have hkm := Finset.mem_Ico.mp hk
              congr 1; dsimp only [w1, w1Pot]
              rw [Nat.mod_eq_of_lt (by omega : k + q - 1 < n),
                ite_eq_left ⟨by omega, by omega⟩]
              congr 1; omega
            · intro k hk hnot
              have hkm := Finset.mem_Ico.mp hk
              have hk2 : k ≤ 2 := by simp only [Finset.mem_Ico] at hnot; omega
              rw [hw1_lt (k + q - 1) (by omega), mul_zero]
          rw [hsum_eq, sum_Ew1_eq hq ht3 htq]
          dsimp only [Ep', Em']; rw [ite_eq_left hr3, ite_eq_left hr3]
          exact ⟨hEw_lo hr3 t ht3 htq, hEw_hi hr3 t ht3 htq⟩
      · have hL_ge4 : 3 * q + 1 ≤ L := by
          have : q * 4 ≤ q * r := Nat.mul_le_mul_left q (by omega)
          omega
        have hz : ∀ k ∈ Finset.Ico 1 (t + 1), w1 (k + q - 1) = 0 := by
          intro k hk; have := Finset.mem_Ico.mp hk; exact hw1_lt (k + q - 1) (by omega)
        rw [Finset.sum_congr rfl (fun k hk => by rw [hz k hk, mul_zero]),
          Finset.sum_const_zero, mul_zero]
        simp only [Ep', Em', hr3, ite_false, neg_zero, zero_mul, le_refl, and_self]
    constructor <;> linarith only [hp1_lo, hp1_hi, hp2.1, hp2.2]
  -- 7. Matrix-free 1-step pullback on Block 0 (`1 ≤ m ≤ q - 1`):
  -- `-yPull q m * (M_all + Ep') ≤ e1 (n - m) ≤ yPull q m * (N_all + Em')`!
  have hsum_front_zero : ∑ j ∈ Finset.Ico 1 q, e1 j = 0 := by
    have hT0 := hTe1_zero_left 0 (by omega)
    dsimp only [TOp] at hT0
    rw [he1_zero, zero_sub, neg_eq_zero, div_eq_zero_iff] at hT0
    have h0 : ∑ j ∈ range (q - 1), e1 (0 + 1 + j) = 0 := hT0.resolve_right hq1pos.ne'
    have hbij : ∑ j ∈ range (q - 1), e1 (0 + 1 + j) = ∑ j ∈ Finset.Ico 1 q, e1 j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_range] at hj; simp only [Finset.mem_Ico]; omega
      · intro a _ b _ hab; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
      · intro j _; congr 1; omega
    rwa [hbij] at h0
  have he1_blk0_eq : ∀ m, 1 ≤ m → m ≤ q - 1 →
      ((q : ℝ) - 1) * e1 (n - m) =
        (∑ k ∈ Finset.Ico 1 m, e1 (n - k)) - (∑ j ∈ Finset.Ico (q - m) q, e1 j) := by
    intro m hm1 hmq
    have hTm := hTe1_zero_right (n - m) (by omega) (by omega)
    dsimp only [TOp] at hTm
    have hmul : ((q : ℝ) - 1) * e1 (n - m) = ∑ j ∈ range (q - 1), e1 (n - m + 1 + j) := by
      field_simp [hq1pos.ne'] at hTm; linarith only [hTm]
    rw [hmul]
    -- Split `range (q - 1)` into `[0, m - 1)` (landing in `{n - (m - 1), ..., n - 1}`),
    -- `j = m - 1` (landing at `n ≡ 0`, where `e1 0 = 0`), and `[m, q - 1)` (landing at `{1, ..., q - 1 - m}`).
    have hsplit1 := (Finset.sum_Ico_consecutive (fun j => e1 (n - m + 1 + j))
      (Nat.zero_le (m - 1)) (by omega : m - 1 ≤ q - 1)).symm
    rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at hsplit1
    rw [hsplit1, Finset.sum_eq_sum_Ico_succ_bot (by omega : m - 1 < q - 1)]
    have hmid0 : e1 (n - m + 1 + (m - 1)) = 0 := by
      rw [show n - m + 1 + (m - 1) = 0 + n by omega, pe1 0, he1_zero]
    rw [hmid0, zero_add, show m - 1 + 1 = m by omega]
    have hA : ∑ j ∈ range (m - 1), e1 (n - m + 1 + j) = ∑ k ∈ Finset.Ico 1 m, e1 (n - k) := by
      refine Finset.sum_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_range] at hj; simp only [Finset.mem_Ico]; omega
      · intro a ha b hb hab; simp only [mem_range] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨m - 1 - k, mem_range.mpr (by omega), by omega⟩
      · intro j hj; have := mem_range.mp hj; congr 1; omega
    have hB : ∑ j ∈ Finset.Ico m (q - 1), e1 (n - m + 1 + j) = ∑ j ∈ Finset.Ico 1 (q - m), e1 j := by
      refine Finset.sum_bij (fun j _ => j + 1 - m) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        exact ⟨k + m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hjm := Finset.mem_Ico.mp hj
        rw [show n - m + 1 + j = (j + 1 - m) + n by omega, pe1]
    rw [hA, hB]
    have hcomp := Finset.sum_Ico_consecutive e1 (by omega : 1 ≤ q - m) (by omega : q - m ≤ q)
    rw [hsum_front_zero] at hcomp
    linarith only [hcomp]
  have he1_pull : ∀ m, 1 ≤ m → m ≤ q - 1 →
      -yPull q m * (M_all + Ep') ≤ e1 (n - m) ∧ e1 (n - m) ≤ yPull q m * (N_all + Em') := by
    intro m hm1 hmq
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : 1 ≤ k
      · have hprev := ih hk1 (by omega)
        have heq1 := he1_blk0_eq k hk1 (by omega)
        have heq2 := he1_blk0_eq (k + 1) (by omega) hmq
        rw [Finset.sum_Ico_succ_top hk1] at heq2
        have hpop : ∑ j ∈ Finset.Ico (q - (k + 1)) q, e1 j =
            e1 (q - (k + 1)) + ∑ j ∈ Finset.Ico (q - k) q, e1 j := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : q - (k + 1) < q),
            show q - (k + 1) + 1 = q - k by omega]
        rw [hpop] at heq2
        have hstep : e1 (n - (k + 1)) = lam * e1 (n - k) - e1 (q - (k + 1)) / ((q : ℝ) - 1) := by
          dsimp only [lam]; field_simp [hq1pos.ne']; linarith only [heq1, heq2]
        have hf := he1_front (q - (k + 1)) (by omega) (by omega)
        have hy := yPull_step hq (by omega : k + 1 < q)
        dsimp only at hy
        rw [hstep, hy]
        constructor
        · have h1 : -lam * (yPull q k * (M_all + Ep')) ≤ lam * e1 (n - k) := by
            nlinarith only [hprev.1, hlam_pos]
          have h2 : -((1 - (lam ^ (q - (k + 1)))⁻¹) / ((q : ℝ) - 1)) * (M_all + Ep') ≤
              -(e1 (q - (k + 1)) / ((q : ℝ) - 1)) := by
            have hd : e1 (q - (k + 1)) / ((q : ℝ) - 1) ≤
                ((M_all + Ep') * (1 - (lam ^ (q - (k + 1)))⁻¹)) / ((q : ℝ) - 1) :=
              div_le_div_of_nonneg_right hf.2 hq1pos.le
            have heq : ((M_all + Ep') * (1 - (lam ^ (q - (k + 1)))⁻¹)) / ((q : ℝ) - 1) =
                ((1 - (lam ^ (q - (k + 1)))⁻¹) / ((q : ℝ) - 1)) * (M_all + Ep') := by ring
            linarith only [hd, heq]
          linarith only [h1, h2]
        · have h1 : lam * e1 (n - k) ≤ lam * (yPull q k * (N_all + Em')) := by
            nlinarith only [hprev.2, hlam_pos]
          have h2 : -(e1 (q - (k + 1)) / ((q : ℝ) - 1)) ≤
              ((1 - (lam ^ (q - (k + 1)))⁻¹) / ((q : ℝ) - 1)) * (N_all + Em') := by
            have hd : (-(N_all + Em') * (1 - (lam ^ (q - (k + 1)))⁻¹)) / ((q : ℝ) - 1) ≤
                e1 (q - (k + 1)) / ((q : ℝ) - 1) :=
              div_le_div_of_nonneg_right hf.1 hq1pos.le
            have heq : (-(N_all + Em') * (1 - (lam ^ (q - (k + 1)))⁻¹)) / ((q : ℝ) - 1) =
                -(((1 - (lam ^ (q - (k + 1)))⁻¹) / ((q : ℝ) - 1)) * (N_all + Em')) := by ring
            linarith only [hd, heq]
          linarith only [h1, h2]
      · have hk0 : k = 0 := by omega
        subst hk0
        have heq1 := he1_blk0_eq 1 le_rfl hmq
        simp only [Finset.Ico_self, Finset.sum_empty, zero_sub] at heq1
        have hsing : ∑ j ∈ Finset.Ico (q - 1) q, e1 j = e1 (q - 1) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : q - 1 < q),
            show q - 1 + 1 = q by omega, Finset.Ico_self, Finset.sum_empty, add_zero]
        rw [hsing] at heq1
        have hf := he1_front (q - 1) (by omega) (by omega)
        have hy1 : yPull q 1 = (1 - (lam ^ (q - 1))⁻¹) / ((q : ℝ) - 1) := by
          have hst := yPull_step hq (m := 0) (by omega)
          simpa only [yPull_zero, mul_zero, zero_add, Nat.zero_add] using hst
        rw [hy1]
        have he1_val : e1 (n - 1) = -e1 (q - 1) / ((q : ℝ) - 1) := by
          field_simp [hq1pos.ne']; linarith only [heq1]
        rw [he1_val]
        constructor
        · have hd : e1 (q - 1) / ((q : ℝ) - 1) ≤ ((M_all + Ep') * (1 - (lam ^ (q - 1))⁻¹)) / ((q : ℝ) - 1) :=
            div_le_div_of_nonneg_right hf.2 hq1pos.le
          have heq1' : -e1 (q - 1) / ((q : ℝ) - 1) = -(e1 (q - 1) / ((q : ℝ) - 1)) := by ring
          have heq2' : ((M_all + Ep') * (1 - (lam ^ (q - 1))⁻¹)) / ((q : ℝ) - 1) =
              ((1 - (lam ^ (q - 1))⁻¹) / ((q : ℝ) - 1)) * (M_all + Ep') := by ring
          linarith only [hd, heq1', heq2']
        · have hd : (-(N_all + Em') * (1 - (lam ^ (q - 1))⁻¹)) / ((q : ℝ) - 1) ≤
              e1 (q - 1) / ((q : ℝ) - 1) :=
            div_le_div_of_nonneg_right hf.1 hq1pos.le
          have heq1' : -e1 (q - 1) / ((q : ℝ) - 1) = -(e1 (q - 1) / ((q : ℝ) - 1)) := by ring
          have heq2' : (-(N_all + Em') * (1 - (lam ^ (q - 1))⁻¹)) / ((q : ℝ) - 1) =
              -(((1 - (lam ^ (q - 1))⁻¹) / ((q : ℝ) - 1)) * (N_all + Em')) := by ring
          linarith only [hd, heq1', heq2']
  -- 8. Convexity propagation across ALL of Block 1 & Block 0 (`L - (q - 1) ≤ j < n`)!
  have he1_right_bd : ∀ j, L - (q - 1) ≤ j → j < n →
      -ym * (M_all + Ep') ≤ e1 j ∧ e1 j ≤ ym * (N_all + Em') := by
    have haux : ∀ d, d ≤ 2 * q - 2 →
        -ym * (M_all + Ep') ≤ e1 (n - 1 - d) ∧ e1 (n - 1 - d) ≤ ym * (N_all + Em') := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro hd
        set j := n - 1 - d
        by_cases hdm : d ≤ q - 2
        · have hp := he1_pull (d + 1) (by omega) (by omega)
          have hj_eq : j = n - (d + 1) := by omega
          have hym_d : yPull q (d + 1) ≤ ym :=
            (yPull_mono hq (by omega : d + 1 ≤ q - 1) le_rfl).trans hym_ge
          change -ym * (M_all + Ep') ≤ e1 j ∧ e1 j ≤ ym * (N_all + Em')
          rw [hj_eq]
          exact ⟨by nlinarith only [hp.1, hym_d, hM0, hEp'0],
            by nlinarith only [hp.2, hym_d, hN0, hEm'0]⟩
        · have hTj := hTe1_zero_right j (by omega) (by omega)
          dsimp only [TOp] at hTj
          have hmul : ((q : ℝ) - 1) * e1 j = ∑ k ∈ range (q - 1), e1 (j + 1 + k) := by
            field_simp [hq1pos.ne'] at hTj; linarith only [hTj]
          have hstep : ∀ k ∈ range (q - 1),
              -ym * (M_all + Ep') ≤ e1 (j + 1 + k) ∧ e1 (j + 1 + k) ≤ ym * (N_all + Em') := by
            intro k hk; have hklt := mem_range.mp hk
            have hd' : n - 1 - (j + 1 + k) < d := by omega
            have hrec := ih (n - 1 - (j + 1 + k)) hd' (by omega)
            rwa [show n - 1 - (n - 1 - (j + 1 + k)) = j + 1 + k by omega] at hrec
          have hlo : ((q : ℝ) - 1) * (-ym * (M_all + Ep')) ≤ ((q : ℝ) - 1) * e1 j := by
            rw [hmul]
            have hconst : ∑ _k ∈ range (q - 1), (-ym * (M_all + Ep')) =
                ((q : ℝ) - 1) * (-ym * (M_all + Ep')) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
            rw [← hconst]; exact Finset.sum_le_sum (fun k hk => (hstep k hk).1)
          have hhi : ((q : ℝ) - 1) * e1 j ≤ ((q : ℝ) - 1) * (ym * (N_all + Em')) := by
            rw [hmul]
            have hconst : ∑ _k ∈ range (q - 1), (ym * (N_all + Em')) =
                ((q : ℝ) - 1) * (ym * (N_all + Em')) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
            rw [← hconst]; exact Finset.sum_le_sum (fun k hk => (hstep k hk).2)
          exact ⟨le_of_mul_le_mul_left hlo hq1pos, le_of_mul_le_mul_left hhi hq1pos⟩
    intro j hj1 hj2
    have h := haux (n - 1 - j) (by omega)
    rwa [show n - 1 - (n - 1 - j) = j by omega] at h
  -- 9. Scalar Maximum Principle on Block 2 (`M_all ≤ ym*(N_all + Em') + Ap`, `N_all ≤ ym*(M_all + Ep') + Am`)!
  have hM_ineq : M_all ≤ ym * (N_all + Em') + Ap := by
    have hwalk : ∀ d, ∀ i, i < n → L - q - i = d → e1 i = M_all → M_all ≤ ym * (N_all + Em') + Ap := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro i hin hdi hei
        by_cases hi_right : L - (q - 1) ≤ i
        · have hr := (he1_right_bd i hi_right hin).2
          linarith only [hr, hei, hAp0]
        · by_cases hi_blk2 : L - 2 * q + 2 ≤ i
          · set s := L - q + 1 - i
            have hs1 : 1 ≤ s := by omega
            have hsq : s < q := by omega
            have hi_eq : L - q + 1 - s = i := by omega
            have hB := hTe1_blk2 s hs1 hsq
            rw [hi_eq, hei] at hB
            -- Split `range (q - 1)` into `[0, s - 1)` (`e1 ≤ M_all`) and `[s - 1, q - 1)` (`Block 1`: `e1 ≤ ym*(N_all + Em')`)!
            have hsp := (Finset.sum_Ico_consecutive (fun j => e1 (i + 1 + j))
              (Nat.zero_le (s - 1)) (by omega : s - 1 ≤ q - 1)).symm
            rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at hsp
            have h1 : ∑ j ∈ range (s - 1), e1 (i + 1 + j) ≤ ((s : ℝ) - 1) * M_all := by
              have hc : ∑ _j ∈ range (s - 1), M_all = ((s : ℝ) - 1) * M_all := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  Nat.cast_sub hs1, Nat.cast_one]
              rw [← hc]; exact Finset.sum_le_sum (fun j _ => hM_ge _)
            have h2 : ∑ j ∈ Finset.Ico (s - 1) (q - 1), e1 (i + 1 + j) ≤
                ((q : ℝ) - (s : ℝ)) * (ym * (N_all + Em')) := by
              have hc : ∑ _j ∈ Finset.Ico (s - 1) (q - 1), (ym * (N_all + Em')) =
                  ((q : ℝ) - (s : ℝ)) * (ym * (N_all + Em')) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
                  show q - 1 - (s - 1) = q - s by omega, Nat.cast_sub (by omega : s ≤ q)]
              rw [← hc]
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hjm := Finset.mem_Ico.mp hj
              exact (he1_right_bd (i + 1 + j) (by omega) (by omega)).2
            have hF := hFq_hi s hs1 hsq
            have hqs_pos : (0 : ℝ) < (q : ℝ) - (s : ℝ) := by
              have : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
              linarith
            have hcomb : ((q : ℝ) - (s : ℝ)) * M_all ≤ ((q : ℝ) - (s : ℝ)) * (ym * (N_all + Em') + Ap) := by
              nlinarith only [hB, hsp, h1, h2, hF, hqs_pos]
            exact le_of_mul_le_mul_left hcomb hqs_pos
          · -- Left harmonic region (`i ≤ L - 2 * q + 1`): `e1 (i + 1) = M_all` (walk strictly closer to `L - q`)!
            have hTi := hTe1_zero_left i (by omega)
            dsimp only [TOp] at hTi
            have hmul : ((q : ℝ) - 1) * M_all = ∑ j ∈ range (q - 1), e1 (i + 1 + j) := by
              rw [hei] at hTi; field_simp [hq1pos.ne'] at hTi; linarith only [hTi]
            have hnext : e1 (i + 1) = M_all := by
              by_contra hne
              have hlt : e1 (i + 1) < M_all := lt_of_le_of_ne (hM_ge (i + 1)) hne
              have hsum_lt : ∑ j ∈ range (q - 1), e1 (i + 1 + j) < ∑ _j ∈ range (q - 1), M_all :=
                Finset.sum_lt_sum (fun j _ => hM_ge _) ⟨0, mem_range.mpr (by omega), by simpa using hlt⟩
              have hc : ∑ _j ∈ range (q - 1), M_all = ((q : ℝ) - 1) * M_all := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
              linarith only [hmul, hsum_lt, hc]
            exact ih (L - q - (i + 1)) (by omega) (i + 1) (by omega) rfl hnext
    exact hwalk (L - q - iM) iM (mem_range.mp hiM_mem) rfl rfl
  have hN_ineq : N_all ≤ ym * (M_all + Ep') + Am := by
    have hwalk : ∀ d, ∀ i, i < n → L - q - i = d → -e1 i = N_all → N_all ≤ ym * (M_all + Ep') + Am := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro i hin hdi hei
        by_cases hi_right : L - (q - 1) ≤ i
        · have hl := (he1_right_bd i hi_right hin).1
          linarith only [hl, hei, hAm0]
        · by_cases hi_blk2 : L - 2 * q + 2 ≤ i
          · set s := L - q + 1 - i
            have hs1 : 1 ≤ s := by omega
            have hsq : s < q := by omega
            have hi_eq : L - q + 1 - s = i := by omega
            have hB := hTe1_blk2 s hs1 hsq
            rw [hi_eq] at hB
            have hei' : e1 i = -N_all := by linarith only [hei]
            rw [hei'] at hB
            have hsp := (Finset.sum_Ico_consecutive (fun j => e1 (i + 1 + j))
              (Nat.zero_le (s - 1)) (by omega : s - 1 ≤ q - 1)).symm
            rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at hsp
            have h1 : ((s : ℝ) - 1) * (-N_all) ≤ ∑ j ∈ range (s - 1), e1 (i + 1 + j) := by
              have hc : ∑ _j ∈ range (s - 1), (-N_all) = ((s : ℝ) - 1) * (-N_all) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  Nat.cast_sub hs1, Nat.cast_one]
              rw [← hc]; exact Finset.sum_le_sum (fun j _ => hN_ge _)
            have h2 : ((q : ℝ) - (s : ℝ)) * (-ym * (M_all + Ep')) ≤
                ∑ j ∈ Finset.Ico (s - 1) (q - 1), e1 (i + 1 + j) := by
              have hc : ∑ _j ∈ Finset.Ico (s - 1) (q - 1), (-ym * (M_all + Ep')) =
                  ((q : ℝ) - (s : ℝ)) * (-ym * (M_all + Ep')) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
                  show q - 1 - (s - 1) = q - s by omega, Nat.cast_sub (by omega : s ≤ q)]
              rw [← hc]
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hjm := Finset.mem_Ico.mp hj
              exact (he1_right_bd (i + 1 + j) (by omega) (by omega)).1
            have hF := hFq_lo s hs1 hsq
            have hqs_pos : (0 : ℝ) < (q : ℝ) - (s : ℝ) := by
              have : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
              linarith
            have hcomb : ((q : ℝ) - (s : ℝ)) * N_all ≤ ((q : ℝ) - (s : ℝ)) * (ym * (M_all + Ep') + Am) := by
              nlinarith only [hB, hsp, h1, h2, hF, hqs_pos]
            exact le_of_mul_le_mul_left hcomb hqs_pos
          · have hTi := hTe1_zero_left i (by omega)
            dsimp only [TOp] at hTi
            have hei' : e1 i = -N_all := by linarith only [hei]
            have hmul : ((q : ℝ) - 1) * (-N_all) = ∑ j ∈ range (q - 1), e1 (i + 1 + j) := by
              rw [hei'] at hTi; field_simp [hq1pos.ne'] at hTi; linarith only [hTi]
            have hnext : -e1 (i + 1) = N_all := by
              by_contra hne
              have hlt : -N_all < e1 (i + 1) := lt_of_le_of_ne (hN_ge (i + 1)) (by intro h; apply hne; linarith)
              have hsum_lt : ∑ _j ∈ range (q - 1), (-N_all) < ∑ j ∈ range (q - 1), e1 (i + 1 + j) :=
                Finset.sum_lt_sum (fun j _ => hN_ge _) ⟨0, mem_range.mpr (by omega), by simpa using hlt⟩
              have hc : ∑ _j ∈ range (q - 1), (-N_all) = ((q : ℝ) - 1) * (-N_all) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
              linarith only [hmul, hsum_lt, hc]
            exact ih (L - q - (i + 1)) (by omega) (i + 1) (by omega) rfl hnext
    exact hwalk (L - q - iN) iN (mem_range.mp hiN_mem) rfl rfl
  -- Solve the 2×2 system for `M_all` and `N_all`!
  have hym_nn : 0 ≤ ym := by
    have h0 : 0 ≤ yPull q (q - 1) := by
      simpa [yPull_zero] using yPull_mono hq (Nat.zero_le (q - 1)) le_rfl
    linarith only [h0, hym_ge]
  have hden_pos : 0 < 1 - ym ^ 2 := by nlinarith only [hym_nn, hym_lt]
  set R1 : ℝ := Ap + ym * Em'
  set R2 : ℝ := Am + ym * Ep'
  have hM_sol : M_all ≤ (R1 + ym * R2) / (1 - ym ^ 2) := by
    rw [le_div_iff₀ hden_pos]; nlinarith only [hM_ineq, hN_ineq, hym_nn]
  have hN_sol : N_all ≤ (R2 + ym * R1) / (1 - ym ^ 2) := by
    rw [le_div_iff₀ hden_pos]; nlinarith only [hM_ineq, hN_ineq, hym_nn]
  have hMN_lt1 : M_all + Ep' + N_all + Em' < 1 := by
    by_cases hr3 : r = 3
    · have hb3 := hbdry_r3 hr3
      simp only [Ep', Em', R1, R2, hr3, ↓reduceIte] at hM_sol hN_sol ⊢
      linarith only [hM_sol, hN_sol, hb3]
    · have hb4 := hbdry_r4 (by omega)
      simp only [Ep', Em', R1, R2, hr3, ↓reduceIte, mul_zero, add_zero] at hM_sol hN_sol ⊢
      linarith only [hM_sol, hN_sol, hb4]
  -- 10. Final check: `1 < uPot g t + uPot g (n - t)` for EVERY `0 < t < n`!
  -- By symmetry `t ↔ n - t`, WLOG `t ≤ n - t`!
  suffices hsym : ∀ t, 0 < t → t ≤ n - t → 1 < uPot g t + uPot g (n - t) by
    intro t ht0 htn
    suffices h1 : 1 < uPot g t + uPot g (n - t) by dsimp only [uPot] at h1; linarith only [h1]
    by_cases hle : t ≤ n - t
    · exact hsym t ht0 hle
    · have h := hsym (n - t) (by omega) (by omega)
      rw [show n - (n - t) = t by omega] at h; linarith only [h]
  intro t ht0 ht_half
  have htn : t < n := by omega
  -- Exact identity: `uPot g t + uPot g (n - t) = 2 * lam + w0 t + w0 (n - t) + w1 t + w1 (n - t) + e1 t + e1 (n - t)`.
  have hdecomp : uPot g t + uPot g (n - t) =
      2 * lam + w0 t + w0 (n - t) + w1 t + w1 (n - t) + e1 t + e1 (n - t) := by
    have h1 : v t = uPot g t - c * (t : ℝ) := by
      dsimp only [v, vPot]; rw [Nat.mod_eq_of_lt htn]
    have h2 : v (n - t) = uPot g (n - t) - c * ((n - t : ℕ) : ℝ) := by
      dsimp only [v, vPot]; rw [Nat.mod_eq_of_lt (by omega : n - t < n)]
    have hcn : c * (t : ℝ) + c * ((n - t : ℕ) : ℝ) = 2 * lam := by
      rw [Nat.cast_sub (by omega : t ≤ n)]
      dsimp only [c]; field_simp [hnpos.ne']; ring
    dsimp only [e1, e1Pot]; linarith only [h1, h2, hcn]
  rw [hdecomp]
  -- Case 1: Boundary `1 ≤ t ≤ q - 1` (`n - t ∈ [L + 1, n - 1]`).
  by_cases ht_q1 : t ≤ q - 1
  · rw [hw0_lt t (by omega), hw1_lt t (by omega), hw1_ge (n - t) (by omega) (by omega)]
    have hw0_nt : w0 (n - t) = lam ^ t - 2 * lam := by
      dsimp only [w0, w0Pot]; rw [Nat.mod_eq_of_lt (by omega : n - t < n),
        ite_eq_left (by omega : L ≤ n - t), show n - (n - t) = t by omega]
    rw [hw0_nt]
    have hpow_gt1 : 1 < lam ^ t := one_lt_pow₀ hlam_gt1 (by omega)
    have hinv_le : 1 - (lam ^ t)⁻¹ ≤ lam ^ t - 1 := by
      have hprod : 1 ≤ lam ^ t := hpow_gt1.le
      have h1 : 1 - (lam ^ t)⁻¹ = (lam ^ t - 1) * (lam ^ t)⁻¹ := by
        field_simp [pow_ne_zero t hlam_ne]
      have h2 : (lam ^ t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod
      nlinarith only [h1, h2, hpow_gt1]
    have hy_le : yPull q t ≤ lam ^ t - 1 := by
      dsimp only [yPull]
      have hnn : 0 ≤ (t : ℝ) / ((q : ℝ) - 1) * (lam ^ (q - t))⁻¹ := by positivity
      linarith only [hnn]
    have hf := (he1_front t ht0 (by omega)).1
    have hp := (he1_pull t ht0 ht_q1).1
    have hlo1 : -(N_all + Em') * (lam ^ t - 1) ≤ e1 t := by
      nlinarith only [hf, hinv_le, hN0, hEm'0]
    have hlo2 : -(M_all + Ep') * (lam ^ t - 1) ≤ e1 (n - t) := by
      nlinarith only [hp, hy_le, hM0, hEp'0]
    nlinarith only [hlo1, hlo2, hpow_gt1, hMN_lt1]
  -- Case 2: `t = q` (`n - q = L`).
  · by_cases ht_q : t = q
    · rw [ht_q, hw0_lt q (by omega), hw1_lt q (by omega), hw1_ge (n - q) (by omega) (by omega)]
      have hw0_L : w0 (n - q) = lam ^ q - 2 * lam := by
        dsimp only [w0, w0Pot]; rw [Nat.mod_eq_of_lt (by omega : n - q < n),
          ite_eq_left (by omega : L ≤ n - q), show n - (n - q) = q by omega]
      rw [hw0_L]
      have hpow_ge2 : (2 : ℝ) < lam ^ q := by
        have h1 : 1 + (q : ℝ) * (1 / ((q : ℝ) - 1)) ≤ (1 + 1 / ((q : ℝ) - 1)) ^ q :=
          one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hq1pos.le] : (-2 : ℝ) ≤ 1 / ((q : ℝ) - 1)) q
        have hlam_eq : lam = 1 + 1 / ((q : ℝ) - 1) := by dsimp [lam]; field_simp [hq1pos.ne']; ring
        rw [← hlam_eq] at h1
        have h2 : (2 : ℝ) < 1 + (q : ℝ) * (1 / ((q : ℝ) - 1)) := by
          have : (1 : ℝ) < (q : ℝ) / ((q : ℝ) - 1) := hlam_gt1
          linarith only [this, show (q : ℝ) * (1 / ((q : ℝ) - 1)) = (q : ℝ) / ((q : ℝ) - 1) by ring]
        linarith only [h1, h2]
      have hf := (he1_front q (by omega) le_rfl).1
      have hinv_pos : 0 < (lam ^ q)⁻¹ := by positivity
      have hlo1 : -(N_all + Em') ≤ e1 q := by nlinarith only [hf, hinv_pos, hN0, hEm'0]
      have hlo2 : -(M_all + Ep') ≤ e1 (n - q) := by
        have hr := (he1_right_bd (n - q) (by omega) (by omega)).1
        nlinarith only [hr, hym_lt, hM0, hEp'0]
      linarith only [hlo1, hlo2, hpow_ge2, hMN_lt1]
    -- Case 3: Interior (`q + 1 ≤ t ≤ n - t ≤ L - 1`).
    · rw [hw0_lt t (by omega), hw0_lt (n - t) (by omega)]
      have he1_t := hN_ge t
      have he1_nt := hN_ge (n - t)
      have h2lam : 2 * lam = 2 + 2 * (1 / ((q : ℝ) - 1)) := by
        dsimp only [lam]; field_simp [hq1pos.ne']; ring
      have hw1_bd : ∀ j, ba - 1 / ((q : ℝ) - 1) ≤ w1 j := by
        intro j
        change ba - 1 / ((q : ℝ) - 1) ≤ if L - (q - 1) ≤ j % n ∧ j % n < L then bVal q (L - j % n) else 0
        split_ifs with h
        · have := hb_all (L - j % n) (by omega) (by omega); linarith only [this]
        · linarith only [hba_le0]
      by_cases hr3 : r = 3
      · have hL_eq : L = 2 * q + 1 := by
          have : q * r = q * 3 := by rw [hr3]
          omega
        have hn_eq : n = 3 * q + 1 := by
          have : q * r = q * 3 := by rw [hr3]
          omega
        have hi3 := hint_r3 hr3
        simp only [Ep', Em', R1, R2, hr3, ↓reduceIte] at hN_sol
        have hpair_sum : ba + bh - 2 * (1 / ((q : ℝ) - 1)) ≤ w1 t + w1 (n - t) := by
          by_cases ht_q1' : t = q + 1
          · rw [ht_q1', hw1_lt (q + 1) (by omega), zero_add]
            have h1 := hw1_bd (n - (q + 1))
            have h2 := hbh_le0 hr3
            linarith only [h1, h2]
          · have h1 : L - (q - 1) ≤ t ∧ t < L := by omega
            have h2 : L - (q - 1) ≤ n - t ∧ n - t < L := by omega
            have hw_t : w1 t = bVal q (L - t) := by
              dsimp only [w1, w1Pot]; rw [Nat.mod_eq_of_lt htn, ite_eq_left h1]
            have hw_nt : w1 (n - t) = bVal q (L - (n - t)) := by
              dsimp only [w1, w1Pot]; rw [Nat.mod_eq_of_lt (by omega : n - t < n), ite_eq_left h2]
            rw [hw_t, hw_nt, show L - (n - t) = q + 1 - (L - t) by omega]
            have hp := hb_pair hr3 (L - t) (by omega) (by omega)
            linarith only [hp]
        linarith only [h2lam, he1_t, he1_nt, hpair_sum, hN_sol, hi3]
      · have hi4 := hint_r4 (by omega)
        simp only [Ep', Em', R1, R2, hr3, ↓reduceIte, mul_zero, add_zero] at hN_sol
        have h1 := hw1_bd t
        have h2 := hw1_bd (n - t)
        linarith only [h2lam, he1_t, he1_nt, h1, h2, hN_sol, hi4]

/-! ### Section 4c: Complete Verification for ALL `3 ≤ q`, ALL `3 ≤ r` (`51 ≤ q` Bernstein + `3 ≤ q ≤ 50` Zero-Table `decide`) -/

private theorem poly5_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (b0 b1 b2 b3 b4 b5 : ℝ)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4) (h5 : 0 ≤ b5) :
    0 ≤ (1 : ℝ) * b0 * x ^ 0 * (1 - x) ^ 5 + (5 : ℝ) * b1 * x ^ 1 * (1 - x) ^ 4 +
      (10 : ℝ) * b2 * x ^ 2 * (1 - x) ^ 3 + (10 : ℝ) * b3 * x ^ 3 * (1 - x) ^ 2 +
      (5 : ℝ) * b4 * x ^ 4 * (1 - x) ^ 1 + (1 : ℝ) * b5 * x ^ 5 * (1 - x) ^ 0 := by
  have h1mx : 0 ≤ 1 - x := by linarith only [hx1]
  positivity

private theorem poly6_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (b0 b1 b2 b3 b4 b5 b6 : ℝ)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4) (h5 : 0 ≤ b5)
    (h6 : 0 ≤ b6) :
    0 ≤ (1 : ℝ) * b0 * x ^ 0 * (1 - x) ^ 6 + (6 : ℝ) * b1 * x ^ 1 * (1 - x) ^ 5 +
      (15 : ℝ) * b2 * x ^ 2 * (1 - x) ^ 4 + (20 : ℝ) * b3 * x ^ 3 * (1 - x) ^ 3 +
      (15 : ℝ) * b4 * x ^ 4 * (1 - x) ^ 2 + (6 : ℝ) * b5 * x ^ 5 * (1 - x) ^ 1 +
      (1 : ℝ) * b6 * x ^ 6 * (1 - x) ^ 0 := by
  have h1mx : 0 ≤ 1 - x := by linarith only [hx1]
  positivity

private theorem poly7_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (b0 b1 b2 b3 b4 b5 b6 b7 : ℝ)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4) (h5 : 0 ≤ b5)
    (h6 : 0 ≤ b6) (h7 : 0 ≤ b7) :
    0 ≤ (1 : ℝ) * b0 * x ^ 0 * (1 - x) ^ 7 + (7 : ℝ) * b1 * x ^ 1 * (1 - x) ^ 6 +
      (21 : ℝ) * b2 * x ^ 2 * (1 - x) ^ 5 + (35 : ℝ) * b3 * x ^ 3 * (1 - x) ^ 4 +
      (35 : ℝ) * b4 * x ^ 4 * (1 - x) ^ 3 + (21 : ℝ) * b5 * x ^ 5 * (1 - x) ^ 2 +
      (7 : ℝ) * b6 * x ^ 6 * (1 - x) ^ 1 + (1 : ℝ) * b7 * x ^ 7 * (1 - x) ^ 0 := by
  have h1mx : 0 ≤ 1 - x := by linarith only [hx1]
  positivity

private theorem affine_nonneg_of_endpoints {a b u U : ℝ} (hu0 : 0 ≤ u) (huU : u ≤ U) (hU : 0 < U)
    (h0 : 0 ≤ a) (h1 : 0 ≤ a + U * b) : 0 ≤ a + u * b := by
  have heq : a + u * b = (1 - u / U) * a + (u / U) * (a + U * b) := by
    field_simp [hU.ne']; ring
  have hdu0 : 0 ≤ u / U := div_nonneg hu0 hU.le
  have hdu1 : u / U ≤ 1 := (div_le_one hU).mpr huU
  rw [heq]; nlinarith only [h0, h1, hdu0, hdu1]

private theorem bern_Ap_u0 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((4169 : ℝ) / 50000) + ((-38283 : ℝ) / 100000) * x + ((174197 : ℝ) / 300000) * x ^ 2 + ((-310111 : ℝ) / 1200000) * x ^ 3 + ((5947 : ℝ) / 80000) * x ^ 4 + ((-67957 : ℝ) / 3000000) * x ^ 5 := by
  by_cases hhalf : x ≤ 1 / 2
  · have h := poly5_nonneg (x := 2 * x) (by linarith) (by linarith) ((4169 : ℝ) / 50000) ((45097 : ℝ) / 1000000) ((51193 : ℝ) / 2400000) ((849593 : ℝ) / 96000000) ((20561 : ℝ) / 3840000) ((420679 : ℝ) / 48000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : ((4169 : ℝ) / 50000) + ((-38283 : ℝ) / 100000) * x + ((174197 : ℝ) / 300000) * x ^ 2 + ((-310111 : ℝ) / 1200000) * x ^ 3 + ((5947 : ℝ) / 80000) * x ^ 4 + ((-67957 : ℝ) / 3000000) * x ^ 5 = (1 : ℝ) * ((4169 : ℝ) / 50000) * (2 * x) ^ 0 * (1 - 2 * x) ^ 5 + (5 : ℝ) * ((45097 : ℝ) / 1000000) * (2 * x) ^ 1 * (1 - 2 * x) ^ 4 + (10 : ℝ) * ((51193 : ℝ) / 2400000) * (2 * x) ^ 2 * (1 - 2 * x) ^ 3 + (10 : ℝ) * ((849593 : ℝ) / 96000000) * (2 * x) ^ 3 * (1 - 2 * x) ^ 2 + (5 : ℝ) * ((20561 : ℝ) / 3840000) * (2 * x) ^ 4 * (1 - 2 * x) ^ 1 + (1 : ℝ) * ((420679 : ℝ) / 48000000) * (2 * x) ^ 5 * (1 - 2 * x) ^ 0 := by ring
    linarith only [h, heq]
  · have h := poly5_nonneg (x := 2 * x - 1) (by linarith) (by linarith) ((420679 : ℝ) / 48000000) ((1168691 : ℝ) / 96000000) ((86357 : ℝ) / 3840000) ((602067 : ℝ) / 16000000) ((668839 : ℝ) / 12000000) ((37233 : ℝ) / 500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : ((4169 : ℝ) / 50000) + ((-38283 : ℝ) / 100000) * x + ((174197 : ℝ) / 300000) * x ^ 2 + ((-310111 : ℝ) / 1200000) * x ^ 3 + ((5947 : ℝ) / 80000) * x ^ 4 + ((-67957 : ℝ) / 3000000) * x ^ 5 = (1 : ℝ) * ((420679 : ℝ) / 48000000) * (2 * x - 1) ^ 0 * (1 - (2 * x - 1)) ^ 5 + (5 : ℝ) * ((1168691 : ℝ) / 96000000) * (2 * x - 1) ^ 1 * (1 - (2 * x - 1)) ^ 4 + (10 : ℝ) * ((86357 : ℝ) / 3840000) * (2 * x - 1) ^ 2 * (1 - (2 * x - 1)) ^ 3 + (10 : ℝ) * ((602067 : ℝ) / 16000000) * (2 * x - 1) ^ 3 * (1 - (2 * x - 1)) ^ 2 + (5 : ℝ) * ((668839 : ℝ) / 12000000) * (2 * x - 1) ^ 4 * (1 - (2 * x - 1)) ^ 1 + (1 : ℝ) * ((37233 : ℝ) / 500000) * (2 * x - 1) ^ 5 * (1 - (2 * x - 1)) ^ 0 := by ring
    linarith only [h, heq]

private theorem bern_Am_u0 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((841 : ℝ) / 100000) + ((19147 : ℝ) / 50000) * x + ((-116139 : ℝ) / 200000) * x ^ 2 + ((310123 : ℝ) / 1200000) * x ^ 3 + ((-35683 : ℝ) / 480000) * x ^ 4 + ((3031 : ℝ) / 187500) * x ^ 5 + ((-271829 : ℝ) / 72000000) * x ^ 6 := by
  have h := poly6_nonneg hx0 hx1 ((841 : ℝ) / 100000) ((2167 : ℝ) / 30000) ((292031 : ℝ) / 3000000) ((2319907 : ℝ) / 24000000) ((562727 : ℝ) / 7200000) ((855521 : ℝ) / 18000000) ((102833 : ℝ) / 14400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((841 : ℝ) / 100000) + ((19147 : ℝ) / 50000) * x + ((-116139 : ℝ) / 200000) * x ^ 2 + ((310123 : ℝ) / 1200000) * x ^ 3 + ((-35683 : ℝ) / 480000) * x ^ 4 + ((3031 : ℝ) / 187500) * x ^ 5 + ((-271829 : ℝ) / 72000000) * x ^ 6 = (1 : ℝ) * ((841 : ℝ) / 100000) * x ^ 0 * (1 - x) ^ 6 + (6 : ℝ) * ((2167 : ℝ) / 30000) * x ^ 1 * (1 - x) ^ 5 + (15 : ℝ) * ((292031 : ℝ) / 3000000) * x ^ 2 * (1 - x) ^ 4 + (20 : ℝ) * ((2319907 : ℝ) / 24000000) * x ^ 3 * (1 - x) ^ 3 + (15 : ℝ) * ((562727 : ℝ) / 7200000) * x ^ 4 * (1 - x) ^ 2 + (6 : ℝ) * ((855521 : ℝ) / 18000000) * x ^ 5 * (1 - x) ^ 1 + (1 : ℝ) * ((102833 : ℝ) / 14400000) * x ^ 6 * (1 - x) ^ 0 := by ring
  linarith only [h, heq]

private theorem bern_ba_u0 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((601 : ℝ) / 2500) + ((19147 : ℝ) / 25000) * x + ((-5444 : ℝ) / 3125) * x ^ 2 + ((51687 : ℝ) / 50000) * x ^ 3 + ((-111509 : ℝ) / 300000) * x ^ 4 + ((11639 : ℝ) / 120000) * x ^ 5 + ((-67957 : ℝ) / 3000000) * x ^ 6 := by
  have h := poly6_nonneg hx0 hx1 ((601 : ℝ) / 2500) ((55207 : ℝ) / 150000) ((142333 : ℝ) / 375000) ((326611 : ℝ) / 1000000) ((1062553 : ℝ) / 4500000) ((454979 : ℝ) / 3600000) ((437 : ℝ) / 750000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((601 : ℝ) / 2500) + ((19147 : ℝ) / 25000) * x + ((-5444 : ℝ) / 3125) * x ^ 2 + ((51687 : ℝ) / 50000) * x ^ 3 + ((-111509 : ℝ) / 300000) * x ^ 4 + ((11639 : ℝ) / 120000) * x ^ 5 + ((-67957 : ℝ) / 3000000) * x ^ 6 = (1 : ℝ) * ((601 : ℝ) / 2500) * x ^ 0 * (1 - x) ^ 6 + (6 : ℝ) * ((55207 : ℝ) / 150000) * x ^ 1 * (1 - x) ^ 5 + (15 : ℝ) * ((142333 : ℝ) / 375000) * x ^ 2 * (1 - x) ^ 4 + (20 : ℝ) * ((326611 : ℝ) / 1000000) * x ^ 3 * (1 - x) ^ 3 + (15 : ℝ) * ((1062553 : ℝ) / 4500000) * x ^ 4 * (1 - x) ^ 2 + (6 : ℝ) * ((454979 : ℝ) / 3600000) * x ^ 5 * (1 - x) ^ 1 + (1 : ℝ) * ((437 : ℝ) / 750000) * x ^ 6 * (1 - x) ^ 0 := by ring
  linarith only [h, heq]

private theorem bern_bh_u0 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((1 : ℝ) / 2500) + ((19147 : ℝ) / 50000) * x + ((-1361 : ℝ) / 3125) * x ^ 2 + ((51687 : ℝ) / 400000) * x ^ 3 + ((-111509 : ℝ) / 4800000) * x ^ 4 + ((11639 : ℝ) / 3840000) * x ^ 5 + ((-67957 : ℝ) / 192000000) * x ^ 6 := by
  have h := poly6_nonneg hx0 hx1 ((1 : ℝ) / 2500) ((19267 : ℝ) / 300000) ((24753 : ℝ) / 250000) ((177963 : ℝ) / 1600000) ((7616167 : ℝ) / 72000000) ((221543 : ℝ) / 2560000) ((10844833 : ℝ) / 192000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((1 : ℝ) / 2500) + ((19147 : ℝ) / 50000) * x + ((-1361 : ℝ) / 3125) * x ^ 2 + ((51687 : ℝ) / 400000) * x ^ 3 + ((-111509 : ℝ) / 4800000) * x ^ 4 + ((11639 : ℝ) / 3840000) * x ^ 5 + ((-67957 : ℝ) / 192000000) * x ^ 6 = (1 : ℝ) * ((1 : ℝ) / 2500) * x ^ 0 * (1 - x) ^ 6 + (6 : ℝ) * ((19267 : ℝ) / 300000) * x ^ 1 * (1 - x) ^ 5 + (15 : ℝ) * ((24753 : ℝ) / 250000) * x ^ 2 * (1 - x) ^ 4 + (20 : ℝ) * ((177963 : ℝ) / 1600000) * x ^ 3 * (1 - x) ^ 3 + (15 : ℝ) * ((7616167 : ℝ) / 72000000) * x ^ 4 * (1 - x) ^ 2 + (6 : ℝ) * ((221543 : ℝ) / 2560000) * x ^ 5 * (1 - x) ^ 1 + (1 : ℝ) * ((10844833 : ℝ) / 192000000) * x ^ 6 * (1 - x) ^ 0 := by ring
  linarith only [h, heq]

private theorem bern_Ep_u0 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((41341087 : ℝ) / 500000000) + ((-212191087 : ℝ) / 500000000) * x + ((2167123261 : ℝ) / 3000000000) * x ^ 2 + ((-1317391087 : ℝ) / 3000000000) * x ^ 3 + ((1946341087 : ℝ) / 12000000000) * x ^ 4 + ((-7776773261 : ℝ) / 180000000000) * x ^ 5 + ((1034147029 : ℝ) / 120000000000) * x ^ 6 + ((-13597 : ℝ) / 7200000) * x ^ 7 := by
  by_cases hhalf : x ≤ 1 / 2
  · have h := poly7_nonneg (x := 2 * x) (by linarith) (by linarith) ((41341087 : ℝ) / 500000000) ((366584131 : ℝ) / 7000000000) ((1545054569 : ℝ) / 50400000000) ((4472692121 : ℝ) / 280000000000) ((15779994421 : ℝ) / 2240000000000) ((340468262329 : ℝ) / 120960000000000) ((388857733679 : ℝ) / 161280000000000) ((39170738521 : ℝ) / 7680000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : ((41341087 : ℝ) / 500000000) + ((-212191087 : ℝ) / 500000000) * x + ((2167123261 : ℝ) / 3000000000) * x ^ 2 + ((-1317391087 : ℝ) / 3000000000) * x ^ 3 + ((1946341087 : ℝ) / 12000000000) * x ^ 4 + ((-7776773261 : ℝ) / 180000000000) * x ^ 5 + ((1034147029 : ℝ) / 120000000000) * x ^ 6 + ((-13597 : ℝ) / 7200000) * x ^ 7 = (1 : ℝ) * ((41341087 : ℝ) / 500000000) * (2 * x) ^ 0 * (1 - 2 * x) ^ 7 + (7 : ℝ) * ((366584131 : ℝ) / 7000000000) * (2 * x) ^ 1 * (1 - 2 * x) ^ 6 + (21 : ℝ) * ((1545054569 : ℝ) / 50400000000) * (2 * x) ^ 2 * (1 - 2 * x) ^ 5 + (35 : ℝ) * ((4472692121 : ℝ) / 280000000000) * (2 * x) ^ 3 * (1 - 2 * x) ^ 4 + (35 : ℝ) * ((15779994421 : ℝ) / 2240000000000) * (2 * x) ^ 4 * (1 - 2 * x) ^ 3 + (21 : ℝ) * ((340468262329 : ℝ) / 120960000000000) * (2 * x) ^ 5 * (1 - 2 * x) ^ 2 + (7 : ℝ) * ((388857733679 : ℝ) / 161280000000000) * (2 * x) ^ 6 * (1 - 2 * x) ^ 1 + (1 : ℝ) * ((39170738521 : ℝ) / 7680000000000) * (2 * x) ^ 7 * (1 - 2 * x) ^ 0 := by ring
    linarith only [h, heq]
  · have h := poly7_nonneg (x := 2 * x - 1) (by linarith) (by linarith) ((39170738521 : ℝ) / 7680000000000) ((1256313284203 : ℝ) / 161280000000000) ((46904331089 : ℝ) / 3456000000000) ((35019777677 : ℝ) / 1612800000000) ((318743683441 : ℝ) / 10080000000000) ((1294290056981 : ℝ) / 30240000000000) ((138145914869 : ℝ) / 2520000000000) ((538114179 : ℝ) / 8000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : ((41341087 : ℝ) / 500000000) + ((-212191087 : ℝ) / 500000000) * x + ((2167123261 : ℝ) / 3000000000) * x ^ 2 + ((-1317391087 : ℝ) / 3000000000) * x ^ 3 + ((1946341087 : ℝ) / 12000000000) * x ^ 4 + ((-7776773261 : ℝ) / 180000000000) * x ^ 5 + ((1034147029 : ℝ) / 120000000000) * x ^ 6 + ((-13597 : ℝ) / 7200000) * x ^ 7 = (1 : ℝ) * ((39170738521 : ℝ) / 7680000000000) * (2 * x - 1) ^ 0 * (1 - (2 * x - 1)) ^ 7 + (7 : ℝ) * ((1256313284203 : ℝ) / 161280000000000) * (2 * x - 1) ^ 1 * (1 - (2 * x - 1)) ^ 6 + (21 : ℝ) * ((46904331089 : ℝ) / 3456000000000) * (2 * x - 1) ^ 2 * (1 - (2 * x - 1)) ^ 5 + (35 : ℝ) * ((35019777677 : ℝ) / 1612800000000) * (2 * x - 1) ^ 3 * (1 - (2 * x - 1)) ^ 4 + (35 : ℝ) * ((318743683441 : ℝ) / 10080000000000) * (2 * x - 1) ^ 4 * (1 - (2 * x - 1)) ^ 3 + (21 : ℝ) * ((1294290056981 : ℝ) / 30240000000000) * (2 * x - 1) ^ 5 * (1 - (2 * x - 1)) ^ 2 + (7 : ℝ) * ((138145914869 : ℝ) / 2520000000000) * (2 * x - 1) ^ 6 * (1 - (2 * x - 1)) ^ 1 + (1 : ℝ) * ((538114179 : ℝ) / 8000000000) * (2 * x - 1) ^ 7 * (1 - (2 * x - 1)) ^ 0 := by ring
    linarith only [h, heq]

private theorem bern_Em_u0 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((5553587 : ℝ) / 125000000) + ((45083913 : ℝ) / 125000000) * x + ((-175221413 : ℝ) / 250000000) * x ^ 2 + ((325233913 : ℝ) / 750000000) * x ^ 3 + ((-161065471 : ℝ) / 1000000000) * x ^ 4 + ((605383913 : ℝ) / 15000000000) * x ^ 5 + ((-13591 : ℝ) / 1200000) * x ^ 6 := by
  have h := poly6_nonneg hx0 hx1 ((5553587 : ℝ) / 125000000) ((5227029 : ℝ) / 50000000) ((442225327 : ℝ) / 3750000000) ((1594042177 : ℝ) / 15000000000) ((402566583 : ℝ) / 5000000000) ((4283245883 : ℝ) / 90000000000) ((21851957 : ℝ) / 3750000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((5553587 : ℝ) / 125000000) + ((45083913 : ℝ) / 125000000) * x + ((-175221413 : ℝ) / 250000000) * x ^ 2 + ((325233913 : ℝ) / 750000000) * x ^ 3 + ((-161065471 : ℝ) / 1000000000) * x ^ 4 + ((605383913 : ℝ) / 15000000000) * x ^ 5 + ((-13591 : ℝ) / 1200000) * x ^ 6 = (1 : ℝ) * ((5553587 : ℝ) / 125000000) * x ^ 0 * (1 - x) ^ 6 + (6 : ℝ) * ((5227029 : ℝ) / 50000000) * x ^ 1 * (1 - x) ^ 5 + (15 : ℝ) * ((442225327 : ℝ) / 3750000000) * x ^ 2 * (1 - x) ^ 4 + (20 : ℝ) * ((1594042177 : ℝ) / 15000000000) * x ^ 3 * (1 - x) ^ 3 + (15 : ℝ) * ((402566583 : ℝ) / 5000000000) * x ^ 4 * (1 - x) ^ 2 + (6 : ℝ) * ((4283245883 : ℝ) / 90000000000) * x ^ 5 * (1 - x) ^ 1 + (1 : ℝ) * ((21851957 : ℝ) / 3750000000) * x ^ 6 * (1 - x) ^ 0 := by ring
  linarith only [h, heq]

private theorem bern_Ap_uU {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((1163 : ℝ) / 15625) + ((-4649 : ℝ) / 12500) * x + ((109039 : ℝ) / 187500) * x ^ 2 + ((-194833 : ℝ) / 750000) * x ^ 3 + ((280627 : ℝ) / 3750000) * x ^ 4 + ((-14299 : ℝ) / 625000) * x ^ 5 := by
  by_cases hhalf : x ≤ 1 / 2
  · have h := poly5_nonneg (x := 2 * x) (by linarith) (by linarith) ((1163 : ℝ) / 15625) ((931 : ℝ) / 25000) ((109399 : ℝ) / 7500000) ((193463 : ℝ) / 60000000) ((252527 : ℝ) / 300000000) ((8021 : ℝ) / 1500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : ((1163 : ℝ) / 15625) + ((-4649 : ℝ) / 12500) * x + ((109039 : ℝ) / 187500) * x ^ 2 + ((-194833 : ℝ) / 750000) * x ^ 3 + ((280627 : ℝ) / 3750000) * x ^ 4 + ((-14299 : ℝ) / 625000) * x ^ 5 = (1 : ℝ) * ((1163 : ℝ) / 15625) * (2 * x) ^ 0 * (1 - 2 * x) ^ 5 + (5 : ℝ) * ((931 : ℝ) / 25000) * (2 * x) ^ 1 * (1 - 2 * x) ^ 4 + (10 : ℝ) * ((109399 : ℝ) / 7500000) * (2 * x) ^ 2 * (1 - 2 * x) ^ 3 + (10 : ℝ) * ((193463 : ℝ) / 60000000) * (2 * x) ^ 3 * (1 - 2 * x) ^ 2 + (5 : ℝ) * ((252527 : ℝ) / 300000000) * (2 * x) ^ 4 * (1 - 2 * x) ^ 1 + (1 : ℝ) * ((8021 : ℝ) / 1500000) * (2 * x) ^ 5 * (1 - 2 * x) ^ 0 := by ring
    linarith only [h, heq]
  · have h := poly5_nonneg (x := 2 * x - 1) (by linarith) (by linarith) ((8021 : ℝ) / 1500000) ((985291 : ℝ) / 100000000) ((2124669 : ℝ) / 100000000) ((5615603 : ℝ) / 150000000) ((2120777 : ℝ) / 37500000) ((71467 : ℝ) / 937500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : ((1163 : ℝ) / 15625) + ((-4649 : ℝ) / 12500) * x + ((109039 : ℝ) / 187500) * x ^ 2 + ((-194833 : ℝ) / 750000) * x ^ 3 + ((280627 : ℝ) / 3750000) * x ^ 4 + ((-14299 : ℝ) / 625000) * x ^ 5 = (1 : ℝ) * ((8021 : ℝ) / 1500000) * (2 * x - 1) ^ 0 * (1 - (2 * x - 1)) ^ 5 + (5 : ℝ) * ((985291 : ℝ) / 100000000) * (2 * x - 1) ^ 1 * (1 - (2 * x - 1)) ^ 4 + (10 : ℝ) * ((2124669 : ℝ) / 100000000) * (2 * x - 1) ^ 2 * (1 - (2 * x - 1)) ^ 3 + (10 : ℝ) * ((5615603 : ℝ) / 150000000) * (2 * x - 1) ^ 3 * (1 - (2 * x - 1)) ^ 2 + (5 : ℝ) * ((2120777 : ℝ) / 37500000) * (2 * x - 1) ^ 4 * (1 - (2 * x - 1)) ^ 1 + (1 : ℝ) * ((71467 : ℝ) / 937500) * (2 * x - 1) ^ 5 * (1 - (2 * x - 1)) ^ 0 := by ring
    linarith only [h, heq]

private theorem bern_Am_uU {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((337 : ℝ) / 25000) + ((46761 : ℝ) / 125000) * x + ((-436729 : ℝ) / 750000) * x ^ 2 + ((24373 : ℝ) / 93750) * x ^ 3 + ((-374381 : ℝ) / 5000000) * x ^ 4 + ((29327 : ℝ) / 1800000) * x ^ 5 + ((-343207 : ℝ) / 90000000) * x ^ 6 := by
  have h := poly6_nonneg hx0 hx1 ((337 : ℝ) / 25000) ((18957 : ℝ) / 250000) ((1117751 : ℝ) / 11250000) ((181991 : ℝ) / 1875000) ((5771539 : ℝ) / 75000000) ((12085877 : ℝ) / 270000000) ((5689 : ℝ) / 2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((337 : ℝ) / 25000) + ((46761 : ℝ) / 125000) * x + ((-436729 : ℝ) / 750000) * x ^ 2 + ((24373 : ℝ) / 93750) * x ^ 3 + ((-374381 : ℝ) / 5000000) * x ^ 4 + ((29327 : ℝ) / 1800000) * x ^ 5 + ((-343207 : ℝ) / 90000000) * x ^ 6 = (1 : ℝ) * ((337 : ℝ) / 25000) * x ^ 0 * (1 - x) ^ 6 + (6 : ℝ) * ((18957 : ℝ) / 250000) * x ^ 1 * (1 - x) ^ 5 + (15 : ℝ) * ((1117751 : ℝ) / 11250000) * x ^ 2 * (1 - x) ^ 4 + (20 : ℝ) * ((181991 : ℝ) / 1875000) * x ^ 3 * (1 - x) ^ 3 + (15 : ℝ) * ((5771539 : ℝ) / 75000000) * x ^ 4 * (1 - x) ^ 2 + (6 : ℝ) * ((12085877 : ℝ) / 270000000) * x ^ 5 * (1 - x) ^ 1 + (1 : ℝ) * ((5689 : ℝ) / 2000000) * x ^ 6 * (1 - x) ^ 0 := by ring
  linarith only [h, heq]

private theorem bern_ba_uU {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((129359 : ℝ) / 500000) + ((75469 : ℝ) / 100000) * x + ((-1750049 : ℝ) / 1000000) * x ^ 2 + ((3122753 : ℝ) / 3000000) * x ^ 3 + ((-4495457 : ℝ) / 12000000) * x ^ 4 + ((5868161 : ℝ) / 60000000) * x ^ 5 + ((-14299 : ℝ) / 625000) * x ^ 6 := by
  have h := poly6_nonneg hx0 hx1 ((129359 : ℝ) / 500000) ((1153499 : ℝ) / 3000000) ((1968057 : ℝ) / 5000000) ((4057189 : ℝ) / 12000000) ((44106091 : ℝ) / 180000000) ((5312499 : ℝ) / 40000000) ((68693 : ℝ) / 15000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((129359 : ℝ) / 500000) + ((75469 : ℝ) / 100000) * x + ((-1750049 : ℝ) / 1000000) * x ^ 2 + ((3122753 : ℝ) / 3000000) * x ^ 3 + ((-4495457 : ℝ) / 12000000) * x ^ 4 + ((5868161 : ℝ) / 60000000) * x ^ 5 + ((-14299 : ℝ) / 625000) * x ^ 6 = (1 : ℝ) * ((129359 : ℝ) / 500000) * x ^ 0 * (1 - x) ^ 6 + (6 : ℝ) * ((1153499 : ℝ) / 3000000) * x ^ 1 * (1 - x) ^ 5 + (15 : ℝ) * ((1968057 : ℝ) / 5000000) * x ^ 2 * (1 - x) ^ 4 + (20 : ℝ) * ((4057189 : ℝ) / 12000000) * x ^ 3 * (1 - x) ^ 3 + (15 : ℝ) * ((44106091 : ℝ) / 180000000) * x ^ 4 * (1 - x) ^ 2 + (6 : ℝ) * ((5312499 : ℝ) / 40000000) * x ^ 5 * (1 - x) ^ 1 + (1 : ℝ) * ((68693 : ℝ) / 15000000) * x ^ 6 * (1 - x) ^ 0 := by ring
  linarith only [h, heq]

private theorem bern_bh_uU {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((9359 : ℝ) / 500000) + ((75469 : ℝ) / 200000) * x + ((-1750049 : ℝ) / 4000000) * x ^ 2 + ((3122753 : ℝ) / 24000000) * x ^ 3 + ((-4495457 : ℝ) / 192000000) * x ^ 4 + ((5868161 : ℝ) / 1920000000) * x ^ 5 + ((-14299 : ℝ) / 40000000) * x ^ 6 := by
  have h := poly6_nonneg hx0 hx1 ((9359 : ℝ) / 500000) ((489653 : ℝ) / 6000000) ((6919931 : ℝ) / 60000000) ((60669017 : ℝ) / 480000000) ((344846743 : ℝ) / 2880000000) ((1143469021 : ℝ) / 11520000000) ((130464919 : ℝ) / 1920000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((9359 : ℝ) / 500000) + ((75469 : ℝ) / 200000) * x + ((-1750049 : ℝ) / 4000000) * x ^ 2 + ((3122753 : ℝ) / 24000000) * x ^ 3 + ((-4495457 : ℝ) / 192000000) * x ^ 4 + ((5868161 : ℝ) / 1920000000) * x ^ 5 + ((-14299 : ℝ) / 40000000) * x ^ 6 = (1 : ℝ) * ((9359 : ℝ) / 500000) * x ^ 0 * (1 - x) ^ 6 + (6 : ℝ) * ((489653 : ℝ) / 6000000) * x ^ 1 * (1 - x) ^ 5 + (15 : ℝ) * ((6919931 : ℝ) / 60000000) * x ^ 2 * (1 - x) ^ 4 + (20 : ℝ) * ((60669017 : ℝ) / 480000000) * x ^ 3 * (1 - x) ^ 3 + (15 : ℝ) * ((344846743 : ℝ) / 2880000000) * x ^ 4 * (1 - x) ^ 2 + (6 : ℝ) * ((1143469021 : ℝ) / 11520000000) * x ^ 5 * (1 - x) ^ 1 + (1 : ℝ) * ((130464919 : ℝ) / 1920000000) * x ^ 6 * (1 - x) ^ 0 := by ring
  linarith only [h, heq]

private theorem bern_Ep_uU {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((47160671 : ℝ) / 625000000) + ((-513619353 : ℝ) / 1250000000) * x + ((449479341 : ℝ) / 625000000) * x ^ 2 + ((-26387723 : ℝ) / 60000000) * x ^ 3 + ((814252231 : ℝ) / 5000000000) * x ^ 4 + ((-6515811397 : ℝ) / 150000000000) * x ^ 5 + ((243753419 : ℝ) / 28125000000) * x ^ 6 + ((-1716798011 : ℝ) / 900000000000) * x ^ 7 := by
  by_cases hhalf : x ≤ 1 / 2
  · have h := poly7_nonneg (x := 2 * x) (by linarith) (by linarith) ((47160671 : ℝ) / 625000000) ((161375887 : ℝ) / 3500000000) ((443086529 : ℝ) / 17500000000) ((967837721 : ℝ) / 84000000000) ((28857738533 : ℝ) / 8400000000000) ((625209863 : ℝ) / 100800000000000) ((3641780371 : ℝ) / 10080000000000) ((144685588559 : ℝ) / 38400000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : ((47160671 : ℝ) / 625000000) + ((-513619353 : ℝ) / 1250000000) * x + ((449479341 : ℝ) / 625000000) * x ^ 2 + ((-26387723 : ℝ) / 60000000) * x ^ 3 + ((814252231 : ℝ) / 5000000000) * x ^ 4 + ((-6515811397 : ℝ) / 150000000000) * x ^ 5 + ((243753419 : ℝ) / 28125000000) * x ^ 6 + ((-1716798011 : ℝ) / 900000000000) * x ^ 7 = (1 : ℝ) * ((47160671 : ℝ) / 625000000) * (2 * x) ^ 0 * (1 - 2 * x) ^ 7 + (7 : ℝ) * ((161375887 : ℝ) / 3500000000) * (2 * x) ^ 1 * (1 - 2 * x) ^ 6 + (21 : ℝ) * ((443086529 : ℝ) / 17500000000) * (2 * x) ^ 2 * (1 - 2 * x) ^ 5 + (35 : ℝ) * ((967837721 : ℝ) / 84000000000) * (2 * x) ^ 3 * (1 - 2 * x) ^ 4 + (35 : ℝ) * ((28857738533 : ℝ) / 8400000000000) * (2 * x) ^ 4 * (1 - 2 * x) ^ 3 + (21 : ℝ) * ((625209863 : ℝ) / 100800000000000) * (2 * x) ^ 5 * (1 - 2 * x) ^ 2 + (7 : ℝ) * ((3641780371 : ℝ) / 10080000000000) * (2 * x) ^ 6 * (1 - 2 * x) ^ 1 + (1 : ℝ) * ((144685588559 : ℝ) / 38400000000000) * (2 * x) ^ 7 * (1 - 2 * x) ^ 0 := by ring
    linarith only [h, heq]
  · have h := poly7_nonneg (x := 2 * x - 1) (by linarith) (by linarith) ((144685588559 : ℝ) / 38400000000000) ((2892726144899 : ℝ) / 403200000000000) ((549661069957 : ℝ) / 40320000000000) ((250982456889 : ℝ) / 11200000000000) ((1658746201751 : ℝ) / 50400000000000) ((1125085420079 : ℝ) / 25200000000000) ((240164730103 : ℝ) / 4200000000000) ((12618736543 : ℝ) / 180000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : ((47160671 : ℝ) / 625000000) + ((-513619353 : ℝ) / 1250000000) * x + ((449479341 : ℝ) / 625000000) * x ^ 2 + ((-26387723 : ℝ) / 60000000) * x ^ 3 + ((814252231 : ℝ) / 5000000000) * x ^ 4 + ((-6515811397 : ℝ) / 150000000000) * x ^ 5 + ((243753419 : ℝ) / 28125000000) * x ^ 6 + ((-1716798011 : ℝ) / 900000000000) * x ^ 7 = (1 : ℝ) * ((144685588559 : ℝ) / 38400000000000) * (2 * x - 1) ^ 0 * (1 - (2 * x - 1)) ^ 7 + (7 : ℝ) * ((2892726144899 : ℝ) / 403200000000000) * (2 * x - 1) ^ 1 * (1 - (2 * x - 1)) ^ 6 + (21 : ℝ) * ((549661069957 : ℝ) / 40320000000000) * (2 * x - 1) ^ 2 * (1 - (2 * x - 1)) ^ 5 + (35 : ℝ) * ((250982456889 : ℝ) / 11200000000000) * (2 * x - 1) ^ 3 * (1 - (2 * x - 1)) ^ 4 + (35 : ℝ) * ((1658746201751 : ℝ) / 50400000000000) * (2 * x - 1) ^ 4 * (1 - (2 * x - 1)) ^ 3 + (21 : ℝ) * ((1125085420079 : ℝ) / 25200000000000) * (2 * x - 1) ^ 5 * (1 - (2 * x - 1)) ^ 2 + (7 : ℝ) * ((240164730103 : ℝ) / 4200000000000) * (2 * x - 1) ^ 6 * (1 - (2 * x - 1)) ^ 1 + (1 : ℝ) * ((12618736543 : ℝ) / 180000000000) * (2 * x - 1) ^ 7 * (1 - (2 * x - 1)) ^ 0 := by ring
    linarith only [h, heq]

private theorem bern_Em_uU {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((15933133 : ℝ) / 312500000) + ((434400171 : ℝ) / 1250000000) * x + ((-2616299311 : ℝ) / 3750000000) * x ^ 2 + ((3256915577 : ℝ) / 7500000000) * x ^ 3 + ((-40423319 : ℝ) / 250000000) * x ^ 4 + ((6079430983 : ℝ) / 150000000000) * x ^ 5 + ((-1715632703 : ℝ) / 150000000000) * x ^ 6 := by
  have h := poly6_nonneg hx0 hx1 ((15933133 : ℝ) / 312500000) ((272265121 : ℝ) / 2500000000) ((3383833597 : ℝ) / 28125000000) ((5346145063 : ℝ) / 50000000000) ((2987464523 : ℝ) / 37500000000) ((4545113187 : ℝ) / 100000000000) ((18603517 : ℝ) / 7500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((15933133 : ℝ) / 312500000) + ((434400171 : ℝ) / 1250000000) * x + ((-2616299311 : ℝ) / 3750000000) * x ^ 2 + ((3256915577 : ℝ) / 7500000000) * x ^ 3 + ((-40423319 : ℝ) / 250000000) * x ^ 4 + ((6079430983 : ℝ) / 150000000000) * x ^ 5 + ((-1715632703 : ℝ) / 150000000000) * x ^ 6 = (1 : ℝ) * ((15933133 : ℝ) / 312500000) * x ^ 0 * (1 - x) ^ 6 + (6 : ℝ) * ((272265121 : ℝ) / 2500000000) * x ^ 1 * (1 - x) ^ 5 + (15 : ℝ) * ((3383833597 : ℝ) / 28125000000) * x ^ 2 * (1 - x) ^ 4 + (20 : ℝ) * ((5346145063 : ℝ) / 50000000000) * x ^ 3 * (1 - x) ^ 3 + (15 : ℝ) * ((2987464523 : ℝ) / 37500000000) * x ^ 4 * (1 - x) ^ 2 + (6 : ℝ) * ((4545113187 : ℝ) / 100000000000) * x ^ 5 * (1 - x) ^ 1 + (1 : ℝ) * ((18603517 : ℝ) / 7500000000) * x ^ 6 * (1 - x) ^ 0 := by ring
  linarith only [h, heq]

private theorem exp_div_taylor_bounds {x : ℝ} (hx0 : 0 < x) :
    (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120 - x ^ 5 / 720) ≤ (1 - Real.exp (-x)) / x ∧
    (1 - Real.exp (-x)) / x ≤ (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120) := by
  have ht := exp_neg_taylor_bounds hx0.le
  constructor
  · rw [le_div_iff₀ hx0]
    have h6 := ht.2.2.2.2.2
    linarith only [h6, show (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120 - x ^ 5 / 720) * x =
      x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24 + x ^ 5 / 120 - x ^ 6 / 720 by ring]
  · rw [div_le_iff₀ hx0]
    have h5 := ht.2.2.2.2.1
    linarith only [h5, show (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120) * x =
      x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24 + x ^ 5 / 120 by ring]

private theorem p5_nonneg_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 := by
  have hx2 : x ^ 2 ≤ x := by nlinarith only [hx0, hx1]
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith only [hx0, hx1, hx2]
  have hx5 : x ^ 5 ≤ x ^ 4 := by nlinarith only [hx0, hx1, hx3]
  have h1 : 0 ≤ 1 - x := by linarith only [hx1]
  have h2 : 0 ≤ x ^ 2 / 2 - x ^ 3 / 6 := by nlinarith only [hx0, hx2, hx3]
  have h3 : 0 ≤ x ^ 4 / 24 - x ^ 5 / 120 := by nlinarith only [hx0, hx3, hx5]
  linarith only [h1, h2, h3]

private theorem q5_nonneg_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120 - x ^ 5 / 720 := by
  have hx2 : x ^ 2 ≤ x := by nlinarith only [hx0, hx1]
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith only [hx0, hx1, hx2]
  have hx5 : x ^ 5 ≤ x ^ 4 := by nlinarith only [hx0, hx1, hx3]
  have h1 : 0 ≤ 1 - x / 2 := by linarith only [hx1]
  have h2 : 0 ≤ x ^ 2 / 6 - x ^ 3 / 24 := by nlinarith only [hx0, hx2, hx3]
  have h3 : 0 ≤ x ^ 4 / 120 - x ^ 5 / 720 := by nlinarith only [hx0, hx3, hx5]
  linarith only [h1, h2, h3]

private theorem bern_Ap_all {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (huU : u ≤ 1 / 50) :
    0 ≤ (36 / 1000 : ℝ) -
      (((46709 : ℝ) / 10000 + ((19019 : ℝ) / 5000) * u) *
          (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120) -
        ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) *
          (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) - 2 * (1 + u)) := by
  have ha0 := bern_Ap_u0 hx0 hx1
  have haU := bern_Ap_uU hx0 hx1
  set A : ℝ := ((4169 : ℝ) / 50000) + ((-38283 : ℝ) / 100000) * x + ((174197 : ℝ) / 300000) * x ^ 2 +
    ((-310111 : ℝ) / 1200000) * x ^ 3 + ((5947 : ℝ) / 80000) * x ^ 4 + ((-67957 : ℝ) / 3000000) * x ^ 5
  set B : ℝ := ((-19019 : ℝ) / 5000) * (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120) +
    ((3391 : ℝ) / 2500) * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) + 2
  have h1 : A + (1 / 50 : ℝ) * B =
      ((1163 : ℝ) / 15625) + ((-4649 : ℝ) / 12500) * x + ((109039 : ℝ) / 187500) * x ^ 2 +
        ((-194833 : ℝ) / 750000) * x ^ 3 + ((280627 : ℝ) / 3750000) * x ^ 4 + ((-14299 : ℝ) / 625000) * x ^ 5 := by
    dsimp [A, B]; ring
  have hconv := affine_nonneg_of_endpoints hu0 huU (by norm_num : (0 : ℝ) < 1 / 50)
    (show 0 ≤ A from ha0) (by linarith only [haU, h1] : 0 ≤ A + (1 / 50 : ℝ) * B)
  have h2 : (36 / 1000 : ℝ) -
      (((46709 : ℝ) / 10000 + ((19019 : ℝ) / 5000) * u) *
          (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120) -
        ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) *
          (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) - 2 * (1 + u)) = A + u * B := by
    dsimp [A, B]; ring
  linarith only [hconv, h2]

private theorem bern_Am_all {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (huU : u ≤ 1 / 50) :
    0 ≤ (56 / 1000 : ℝ) +
      (((46707 : ℝ) / 10000 + ((18109 : ℝ) / 5000) * u) *
          (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120 - x ^ 5 / 720) -
        ((271829 : ℝ) / 100000 + ((13683 : ℝ) / 10000) * u) *
          (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) - 2 * (1 + u)) := by
  have ha0 := bern_Am_u0 hx0 hx1
  have haU := bern_Am_uU hx0 hx1
  set A : ℝ := ((841 : ℝ) / 100000) + ((19147 : ℝ) / 50000) * x + ((-116139 : ℝ) / 200000) * x ^ 2 +
    ((310123 : ℝ) / 1200000) * x ^ 3 + ((-35683 : ℝ) / 480000) * x ^ 4 +
    ((3031 : ℝ) / 187500) * x ^ 5 + ((-271829 : ℝ) / 72000000) * x ^ 6
  set B : ℝ := ((18109 : ℝ) / 5000) * (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120 - x ^ 5 / 720) -
    ((13683 : ℝ) / 10000) * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) - 2
  have h1 : A + (1 / 50 : ℝ) * B =
      ((337 : ℝ) / 25000) + ((46761 : ℝ) / 125000) * x + ((-436729 : ℝ) / 750000) * x ^ 2 +
        ((24373 : ℝ) / 93750) * x ^ 3 + ((-374381 : ℝ) / 5000000) * x ^ 4 +
        ((29327 : ℝ) / 1800000) * x ^ 5 + ((-343207 : ℝ) / 90000000) * x ^ 6 := by
    dsimp [A, B]; ring
  have hconv := affine_nonneg_of_endpoints hu0 huU (by norm_num : (0 : ℝ) < 1 / 50)
    (show 0 ≤ A from ha0) (by linarith only [haU, h1] : 0 ≤ A + (1 / 50 : ℝ) * B)
  have h2 : (56 / 1000 : ℝ) +
      (((46707 : ℝ) / 10000 + ((18109 : ℝ) / 5000) * u) *
          (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120 - x ^ 5 / 720) -
        ((271829 : ℝ) / 100000 + ((13683 : ℝ) / 10000) * u) *
          (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) - 2 * (1 + u)) = A + u * B := by
    dsimp [A, B]; ring
  linarith only [hconv, h2]

private theorem bern_ba_all {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (huU : u ≤ 1 / 50) :
    (-288 / 1000 : ℝ) ≤
      (((4881 : ℝ) / 2500 + ((19159 : ℝ) / 10000) * u) +
          ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) * x) *
          (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) - 2 * (1 + u) + u := by
  have ha0 := bern_ba_u0 hx0 hx1
  have haU := bern_ba_uU hx0 hx1
  set A : ℝ := ((601 : ℝ) / 2500) + ((19147 : ℝ) / 25000) * x + ((-5444 : ℝ) / 3125) * x ^ 2 +
    ((51687 : ℝ) / 50000) * x ^ 3 + ((-111509 : ℝ) / 300000) * x ^ 4 +
    ((11639 : ℝ) / 120000) * x ^ 5 + ((-67957 : ℝ) / 3000000) * x ^ 6
  set B : ℝ := (((19159 : ℝ) / 10000) + ((3391 : ℝ) / 2500) * x) *
    (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) - 1
  have h1 : A + (1 / 50 : ℝ) * B =
      ((129359 : ℝ) / 500000) + ((75469 : ℝ) / 100000) * x + ((-1750049 : ℝ) / 1000000) * x ^ 2 +
        ((3122753 : ℝ) / 3000000) * x ^ 3 + ((-4495457 : ℝ) / 12000000) * x ^ 4 +
        ((5868161 : ℝ) / 60000000) * x ^ 5 + ((-14299 : ℝ) / 625000) * x ^ 6 := by
    dsimp [A, B]; ring
  have hconv := affine_nonneg_of_endpoints hu0 huU (by norm_num : (0 : ℝ) < 1 / 50)
    (show 0 ≤ A from ha0) (by linarith only [haU, h1] : 0 ≤ A + (1 / 50 : ℝ) * B)
  have h2 : (((4881 : ℝ) / 2500 + ((19159 : ℝ) / 10000) * u) +
      ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) * x) *
      (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) - 2 * (1 + u) + u - (-288 / 1000 : ℝ) =
    A + u * B := by dsimp [A, B]; ring
  linarith only [hconv, h2]

private theorem bern_bh_all {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hu0 : 0 ≤ u) (huU : u ≤ 1 / 50) :
    (-48 / 1000 : ℝ) ≤
      (((4881 : ℝ) / 2500 + ((19159 : ℝ) / 10000) * u) +
          ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) * x) *
          (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) - 2 * (1 + u) + u := by
  set t : ℝ := 2 * x
  have ht0 : 0 ≤ t := by linarith only [hx0]
  have ht1 : t ≤ 1 := by linarith only [hx1]
  have ha0 := bern_bh_u0 ht0 ht1
  have haU := bern_bh_uU ht0 ht1
  set A : ℝ := ((1 : ℝ) / 2500) + ((19147 : ℝ) / 50000) * t + ((-1361 : ℝ) / 3125) * t ^ 2 +
    ((51687 : ℝ) / 400000) * t ^ 3 + ((-111509 : ℝ) / 4800000) * t ^ 4 +
    ((11639 : ℝ) / 3840000) * t ^ 5 + ((-67957 : ℝ) / 192000000) * t ^ 6
  set B : ℝ := (((19159 : ℝ) / 10000) + ((3391 : ℝ) / 2500) * (t / 2)) *
    (1 - (t / 2) + (t / 2) ^ 2 / 2 - (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24 - (t / 2) ^ 5 / 120) - 1
  have h1 : A + (1 / 50 : ℝ) * B =
      ((9359 : ℝ) / 500000) + ((75469 : ℝ) / 200000) * t + ((-1750049 : ℝ) / 4000000) * t ^ 2 +
        ((3122753 : ℝ) / 24000000) * t ^ 3 + ((-4495457 : ℝ) / 192000000) * t ^ 4 +
        ((5868161 : ℝ) / 1920000000) * t ^ 5 + ((-14299 : ℝ) / 40000000) * t ^ 6 := by
    dsimp [A, B]; ring
  have hconv := affine_nonneg_of_endpoints hu0 huU (by norm_num : (0 : ℝ) < 1 / 50)
    (show 0 ≤ A from ha0) (by linarith only [haU, h1] : 0 ≤ A + (1 / 50 : ℝ) * B)
  have h2 : (((4881 : ℝ) / 2500 + ((19159 : ℝ) / 10000) * u) +
      ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) * x) *
      (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) - 2 * (1 + u) + u - (-48 / 1000 : ℝ) =
    A + u * B := by dsimp [A, B, t]; ring
  linarith only [hconv, h2]

private theorem bern_Ep_all {z u : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hu0 : 0 ≤ u) (huU : u ≤ 1 / 50) :
    0 ≤ (36 / 1000 + 2 * (1 + u)) * (1 - z / 2 + z ^ 2 / 6 - z ^ 3 / 24 + z ^ 4 / 120 - z ^ 5 / 720) -
      ((13597 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720) *
        (((271829 : ℝ) / 100000 - 2) + (((13683 : ℝ) / 10000) - 1 / 2) * u +
          (1 / 2 + ((1263 : ℝ) / 5000) * u) * z) := by
  have ha0 := bern_Ep_u0 hz0 hz1
  have haU := bern_Ep_uU hz0 hz1
  set A : ℝ := ((41341087 : ℝ) / 500000000) + ((-212191087 : ℝ) / 500000000) * z +
    ((2167123261 : ℝ) / 3000000000) * z ^ 2 + ((-1317391087 : ℝ) / 3000000000) * z ^ 3 +
    ((1946341087 : ℝ) / 12000000000) * z ^ 4 + ((-7776773261 : ℝ) / 180000000000) * z ^ 5 +
    ((1034147029 : ℝ) / 120000000000) * z ^ 6 + ((-13597 : ℝ) / 7200000) * z ^ 7
  set B : ℝ := 2 * (1 - z / 2 + z ^ 2 / 6 - z ^ 3 / 24 + z ^ 4 / 120 - z ^ 5 / 720) -
    ((13597 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720) *
      ((((13683 : ℝ) / 10000) - 1 / 2) + ((1263 : ℝ) / 5000) * z)
  have h1 : A + (1 / 50 : ℝ) * B =
      ((47160671 : ℝ) / 625000000) + ((-513619353 : ℝ) / 1250000000) * z +
        ((449479341 : ℝ) / 625000000) * z ^ 2 + ((-26387723 : ℝ) / 60000000) * z ^ 3 +
        ((814252231 : ℝ) / 5000000000) * z ^ 4 + ((-6515811397 : ℝ) / 150000000000) * z ^ 5 +
        ((243753419 : ℝ) / 28125000000) * z ^ 6 + ((-1716798011 : ℝ) / 900000000000) * z ^ 7 := by
    dsimp [A, B]; ring
  have hconv := affine_nonneg_of_endpoints hu0 huU (by norm_num : (0 : ℝ) < 1 / 50)
    (show 0 ≤ A from ha0) (by linarith only [haU, h1] : 0 ≤ A + (1 / 50 : ℝ) * B)
  have h2 : (36 / 1000 + 2 * (1 + u)) * (1 - z / 2 + z ^ 2 / 6 - z ^ 3 / 24 + z ^ 4 / 120 - z ^ 5 / 720) -
      ((13597 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720) *
        (((271829 : ℝ) / 100000 - 2) + (((13683 : ℝ) / 10000) - 1 / 2) * u +
          (1 / 2 + ((1263 : ℝ) / 5000) * u) * z) = A + u * B := by dsimp [A, B]; ring
  linarith only [hconv, h2]

private theorem bern_Em_all {z u : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hu0 : 0 ≤ u) (huU : u ≤ 1 / 50) :
    0 ≤ (92 / 1000 - 2 * (1 + u)) * (1 - z / 2 + z ^ 2 / 6 - z ^ 3 / 24 + z ^ 4 / 120) +
      ((13591 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120) *
        (((271828 : ℝ) / 100000 - 2) + (((3391 : ℝ) / 2500) - 1 / 2) * u +
          (1 / 2 + ((1233 : ℝ) / 5000) * u) * z) := by
  have ha0 := bern_Em_u0 hz0 hz1
  have haU := bern_Em_uU hz0 hz1
  set A : ℝ := ((5553587 : ℝ) / 125000000) + ((45083913 : ℝ) / 125000000) * z +
    ((-175221413 : ℝ) / 250000000) * z ^ 2 + ((325233913 : ℝ) / 750000000) * z ^ 3 +
    ((-161065471 : ℝ) / 1000000000) * z ^ 4 + ((605383913 : ℝ) / 15000000000) * z ^ 5 +
    ((-13591 : ℝ) / 1200000) * z ^ 6
  set B : ℝ := -2 * (1 - z / 2 + z ^ 2 / 6 - z ^ 3 / 24 + z ^ 4 / 120) +
    ((13591 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120) *
      ((((3391 : ℝ) / 2500) - 1 / 2) + ((1233 : ℝ) / 5000) * z)
  have h1 : A + (1 / 50 : ℝ) * B =
      ((15933133 : ℝ) / 312500000) + ((434400171 : ℝ) / 1250000000) * z +
        ((-2616299311 : ℝ) / 3750000000) * z ^ 2 + ((3256915577 : ℝ) / 7500000000) * z ^ 3 +
        ((-40423319 : ℝ) / 250000000) * z ^ 4 + ((6079430983 : ℝ) / 150000000000) * z ^ 5 +
        ((-1715632703 : ℝ) / 150000000000) * z ^ 6 := by
    dsimp [A, B]; ring
  have hconv := affine_nonneg_of_endpoints hu0 huU (by norm_num : (0 : ℝ) < 1 / 50)
    (show 0 ≤ A from ha0) (by linarith only [haU, h1] : 0 ≤ A + (1 / 50 : ℝ) * B)
  have h2 : (92 / 1000 - 2 * (1 + u)) * (1 - z / 2 + z ^ 2 / 6 - z ^ 3 / 24 + z ^ 4 / 120) +
      ((13591 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120) *
        (((271828 : ℝ) / 100000 - 2) + (((3391 : ℝ) / 2500) - 1 / 2) * u +
          (1 / 2 + ((1233 : ℝ) / 5000) * u) * z) = A + u * B := by dsimp [A, B]; ring
  linarith only [hconv, h2]

set_option maxHeartbeats 800000 in
/-- **All-`51 ≤ q`, All-`3 ≤ r` Sign Law** via the 12 cascade-rounded `1/10000` constants and
16 base-degree Bernstein certificates (zero degree elevation!). -/
theorem signLaw_r_ge_3_large_q {q r : ℕ} (hq : 51 ≤ q) (hr : 3 ≤ r) :
    SignLaw q (q * r + 1) := by
  have hq3 : 3 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (51 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  set u : ℝ := 1 / ((q : ℝ) - 1)
  set lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  set L : ℝ := lam ^ q
  set ell : ℝ := ((q : ℝ) - 1) * Real.log lam
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le : u ≤ 1 / 50 := by
    dsimp [u]; rw [div_le_iff₀ hq1pos]
    have : (51 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlam_eq : lam = 1 + u := by dsimp [lam, u]; field_simp [hq1pos.ne']; ring
  have hlam_gt1 : 1 < lam := by linarith only [hlam_eq, hu_pos]
  have hlog_pos : 0 < Real.log lam := Real.log_pos hlam_gt1
  have he_lo : (271828 : ℝ) / 100000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 ≤ (271829 : ℝ) / 100000 := by linarith [Real.exp_one_lt_d9]
  have hL_sand := lam_pow_q_bounds (by omega : 11 ≤ q)
  dsimp only at hL_sand
  rw [← hlam_eq] at hL_sand
  have hL_lo : (271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u ≤ L := by
    have h1 : (271828 : ℝ) / 100000 * (1 + u / 2 - u ^ 2 / 20) ≤ Real.exp 1 * (1 + u / 2 - u ^ 2 / 20) :=
      mul_le_mul_of_nonneg_right he_lo (by nlinarith only [hu_pos, hu_le])
    have h2 : (271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u ≤
        (271828 : ℝ) / 100000 * (1 + u / 2 - u ^ 2 / 20) := by nlinarith only [hu_pos, hu_le]
    linarith only [h1, h2, hL_sand.1]
  have hL_hi : L ≤ (271829 : ℝ) / 100000 + ((13683 : ℝ) / 10000) * u := by
    have h1 : Real.exp 1 * (1 + u / 2 + u ^ 2 / 6) ≤ (271829 : ℝ) / 100000 * (1 + u / 2 + u ^ 2 / 6) :=
      mul_le_mul_of_nonneg_right he_hi (by nlinarith only [hu_pos, hu_le])
    have h2 : (271829 : ℝ) / 100000 * (1 + u / 2 + u ^ 2 / 6) ≤
        (271829 : ℝ) / 100000 + ((13683 : ℝ) / 10000) * u := by nlinarith only [hu_pos, hu_le]
    linarith only [h1, h2, hL_sand.2]
  have hell_lo : 1 - u / 2 ≤ ell := by
    have hl := quartic_le_log_one_add hu_pos.le
    rw [← hlam_eq] at hl
    have hmul := mul_le_mul_of_nonneg_left hl hq1pos.le
    have h1 : ((q : ℝ) - 1) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) =
        1 - u / 2 + u ^ 2 / 3 - u ^ 3 / 4 := by dsimp [u]; field_simp [hq1pos.ne']
    have h2 : 0 ≤ u ^ 2 / 3 - u ^ 3 / 4 := by nlinarith only [hu_pos, hu_le]
    linarith only [hmul, h1, h2]
  have hell_hi : ell ≤ 1 - u / 2 + u ^ 2 / 3 := by
    have hl := log_one_add_le_cubic hu_pos.le
    rw [← hlam_eq] at hl
    have hmul := mul_le_mul_of_nonneg_left hl hq1pos.le
    have h1 : ((q : ℝ) - 1) * (u - u ^ 2 / 2 + u ^ 3 / 3) = 1 - u / 2 + u ^ 2 / 3 := by
      dsimp [u]; field_simp [hq1pos.ne']
    linarith only [hmul, h1]
  have hell_pos : 0 < ell := by linarith only [hell_lo, hu_le]
  have hell_le1 : ell ≤ 1 := by nlinarith only [hell_hi, hu_pos, hu_le]
  have hell_hi_lin : ell ≤ 1 - (1 / 2 - (1 / 50 : ℝ) / 3) * u := by nlinarith only [hell_hi, hu_pos, hu_le]
  -- Cascade product bounds for `P = L * (L - 1) * ell`, `B0 = L * (L - 2 - u)`, `R = L / (q * log lam)`, `1 / (2 * ell)`:
  have hP_hi : L * (L - 1) * ell ≤ (46709 : ℝ) / 10000 + ((19019 : ℝ) / 5000) * u := by
    have hLL : L * (L - 1) ≤ ((271829 : ℝ) / 100000 + ((13683 : ℝ) / 10000) * u) *
        ((271829 : ℝ) / 100000 + ((13683 : ℝ) / 10000) * u - 1) := by nlinarith only [hL_lo, hL_hi, hu_pos]
    have hprod : L * (L - 1) * ell ≤ ((271829 : ℝ) / 100000 + ((13683 : ℝ) / 10000) * u) *
        ((271829 : ℝ) / 100000 + ((13683 : ℝ) / 10000) * u - 1) * (1 - (1 / 2 - (1 / 50 : ℝ) / 3) * u) :=
      mul_le_mul hLL hell_hi_lin hell_pos.le (by nlinarith only [hu_pos, hu_le])
    have hu2 : u ^ 2 ≤ u / 50 := by nlinarith only [hu_pos, hu_le]
    have hu3 : 0 ≤ u ^ 3 := by positivity
    nlinarith only [hprod, hu_pos, hu_le, hu2, hu3]
  have hP_lo : (46707 : ℝ) / 10000 + ((18109 : ℝ) / 5000) * u ≤ L * (L - 1) * ell := by
    have hLL : ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) *
        ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u - 1) ≤ L * (L - 1) := by
      nlinarith only [hL_lo, hu_pos]
    have hprod : ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) *
        ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u - 1) * (1 - u / 2) ≤ L * (L - 1) * ell :=
      mul_le_mul hLL hell_lo (by linarith only [hu_le]) (by nlinarith only [hL_lo, hu_pos])
    have hu2 : u ^ 2 ≤ u / 50 := by nlinarith only [hu_pos, hu_le]
    have hu3 : u ^ 3 ≤ u / 2500 := by nlinarith only [hu_pos, hu_le, hu2]
    nlinarith only [hprod, hu_pos, hu_le, hu2, hu3]
  have hB0_lo : (4881 : ℝ) / 2500 + ((19159 : ℝ) / 10000) * u ≤ L * (L - 2 - u) := by
    have h1 : ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) *
        ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u - 2 - u) ≤ L * (L - 2 - u) := by
      nlinarith only [hL_lo, hu_pos, hu_le]
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith only [h1, hu_pos, hu_le, hu2]
  have hqlog_eq : (q : ℝ) * Real.log lam = (1 + u) * ell := by
    dsimp [ell, u]; field_simp [hq1pos.ne']; ring
  have hqlog_pos : 0 < (q : ℝ) * Real.log lam := mul_pos hqpos hlog_pos
  have hR_lo : (13591 : ℝ) / 5000 ≤ L / ((q : ℝ) * Real.log lam) := by
    rw [le_div_iff₀ hqlog_pos, hqlog_eq]
    have h1 : (1 + u) * ell ≤ (1 + u) * (1 - u / 2 + u ^ 2 / 3) :=
      mul_le_mul_of_nonneg_left hell_hi (by linarith only [hu_pos])
    have h2 : (271828 : ℝ) / 100000 * (1 + u / 2 - u ^ 2 / 20) ≤ L := by
      have ha : (271828 : ℝ) / 100000 * (1 + u / 2 - u ^ 2 / 20) ≤ Real.exp 1 * (1 + u / 2 - u ^ 2 / 20) :=
        mul_le_mul_of_nonneg_right he_lo (by nlinarith only [hu_pos, hu_le])
      linarith only [ha, hL_sand.1]
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hu3 : u ^ 3 ≤ u ^ 2 / 50 := by nlinarith only [hu_pos, hu_le, hu2]
    nlinarith only [h1, h2, hu_pos, hu_le, hu2, hu3]
  have hR_hi : L / ((q : ℝ) * Real.log lam) ≤ (13597 : ℝ) / 5000 := by
    rw [div_le_iff₀ hqlog_pos, hqlog_eq]
    have h1 : (1 + u) * (1 - u / 2) ≤ (1 + u) * ell :=
      mul_le_mul_of_nonneg_left hell_lo (by linarith only [hu_pos])
    have h2 : L ≤ (271829 : ℝ) / 100000 * (1 + u / 2 + u ^ 2 / 6) := by
      have ha : Real.exp 1 * (1 + u / 2 + u ^ 2 / 6) ≤ (271829 : ℝ) / 100000 * (1 + u / 2 + u ^ 2 / 6) :=
        mul_le_mul_of_nonneg_right he_hi (by nlinarith only [hu_pos, hu_le])
      linarith only [ha, hL_sand.2]
    have hu2 : u ^ 2 ≤ 1 / 2500 := by nlinarith only [hu_pos, hu_le]
    nlinarith only [h1, h2, hu_pos, hu_le, hu2]
  have hg1_hi : 1 / (2 * ell) ≤ 1 / 2 + ((1263 : ℝ) / 5000) * u := by
    rw [div_le_iff₀ (by linarith only [hell_pos])]
    have h1 : (1 / 2 + ((1263 : ℝ) / 5000) * u) * (2 * (1 - u / 2)) ≤
        (1 / 2 + ((1263 : ℝ) / 5000) * u) * (2 * ell) :=
      mul_le_mul_of_nonneg_left (by linarith only [hell_lo]) (by positivity)
    have hu2 : u ^ 2 ≤ u / 50 := by nlinarith only [hu_pos, hu_le]
    nlinarith only [h1, hu_pos, hu_le, hu2]
  have hg1_lo : 1 / 2 + ((1233 : ℝ) / 5000) * u ≤ 1 / (2 * ell) := by
    rw [le_div_iff₀ (by linarith only [hell_pos])]
    have h1 : (1 / 2 + ((1233 : ℝ) / 5000) * u) * (2 * ell) ≤
        (1 / 2 + ((1233 : ℝ) / 5000) * u) * (2 * (1 - u / 2 + u ^ 2 / 3)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hell_hi]) (by positivity)
    have hu2 : u ^ 2 ≤ u / 50 := by nlinarith only [hu_pos, hu_le]
    have hu3 : u ^ 3 ≤ u / 2500 := by nlinarith only [hu_pos, hu_le, hu2]
    nlinarith only [h1, hu_pos, hu_le, hu2, hu3]
  -- Apply master reduction `signLaw_of_r_ge_3_bounds` with our 7 clean constants!
  refine signLaw_of_r_ge_3_bounds hq3 hr
    (36 / 1000) (56 / 1000) (36 / 1000) (92 / 1000) (18 / 25) (-288 / 1000) (-48 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (yPull_lt_18_25 hq3 le_rfl).le (by norm_num)
    ?_ ?_ ?_ ?_ (by linarith only [hu_pos]) (fun _ => by linarith only [hu_pos])
    ?_ ?_ (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  · -- `hFq_hi`: `Fq q s ≤ 36 / 1000`
    intro s hs1 hsq
    set x : ℝ := ((q : ℝ) - (s : ℝ)) * Real.log lam
    have hqs_pos : (0 : ℝ) < (q : ℝ) - (s : ℝ) := by
      have : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
      linarith
    have hx_pos : 0 < x := mul_pos hqs_pos hlog_pos
    have hx_le1 : x ≤ 1 := by
      have h1 : (q : ℝ) - (s : ℝ) ≤ (q : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        linarith
      have h2 : x ≤ ell := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      linarith only [h2, hell_le1]
    have hls_eq : lam ^ s = L * Real.exp (-x) := by
      have h1 : lam ^ s = Real.exp ((s : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      have h2 : L = Real.exp ((q : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      rw [h1, h2, ← Real.exp_add]; congr 1; dsimp [x]; ring
    have hFq_eq : Fq q s = L * (L - 1) * ell * ((1 - Real.exp (-x)) / x) - L * Real.exp (-x) - 2 * (1 + u) := by
      dsimp only [Fq]
      change (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
          ((L - 1) * (L - lam ^ s) - (((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1)) * (lam ^ s + 2 * lam)) = _
      rw [hls_eq, hlam_eq]
      dsimp only [x, ell]
      field_simp [hq1pos.ne', hqs_pos.ne', hlog_pos.ne']; ring
    have hq4 := (exp_div_taylor_bounds hx_pos).2
    have hp5 := (exp_neg_taylor_bounds hx_pos.le).2.2.2.2.1
    have hq4_nn : 0 ≤ (1 - Real.exp (-x)) / x :=
      div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]) hx_pos.le
    have hp5_nn : 0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 := p5_nonneg_unit hx_pos.le hx_le1
    have hT1 : L * (L - 1) * ell * ((1 - Real.exp (-x)) / x) ≤
        ((46709 : ℝ) / 10000 + ((19019 : ℝ) / 5000) * u) *
          (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120) :=
      mul_le_mul hP_hi hq4 hq4_nn (by nlinarith only [hu_pos])
    have hT2 : ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) *
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) ≤ L * Real.exp (-x) :=
      mul_le_mul hL_lo hp5 hp5_nn (by nlinarith only [hL_lo, hu_pos])
    have hbern := bern_Ap_all hx_pos.le hx_le1 hu_pos.le hu_le
    linarith only [hFq_eq, hT1, hT2, hbern]
  · -- `hFq_lo`: `-56 / 1000 ≤ Fq q s`
    intro s hs1 hsq
    set x : ℝ := ((q : ℝ) - (s : ℝ)) * Real.log lam
    have hqs_pos : (0 : ℝ) < (q : ℝ) - (s : ℝ) := by
      have : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
      linarith
    have hx_pos : 0 < x := mul_pos hqs_pos hlog_pos
    have hx_le1 : x ≤ 1 := by
      have h1 : (q : ℝ) - (s : ℝ) ≤ (q : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        linarith
      linarith only [mul_le_mul_of_nonneg_right h1 hlog_pos.le, hell_le1]
    have hls_eq : lam ^ s = L * Real.exp (-x) := by
      have h1 : lam ^ s = Real.exp ((s : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      have h2 : L = Real.exp ((q : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      rw [h1, h2, ← Real.exp_add]; congr 1; dsimp [x]; ring
    have hFq_eq : Fq q s = L * (L - 1) * ell * ((1 - Real.exp (-x)) / x) - L * Real.exp (-x) - 2 * (1 + u) := by
      dsimp only [Fq]
      change (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
          ((L - 1) * (L - lam ^ s) - (((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1)) * (lam ^ s + 2 * lam)) = _
      rw [hls_eq, hlam_eq]; dsimp only [x, ell]
      field_simp [hq1pos.ne', hqs_pos.ne', hlog_pos.ne']; ring
    have hq5 := (exp_div_taylor_bounds hx_pos).1
    have hp6 := (exp_neg_taylor_bounds hx_pos.le).2.2.2.2.2
    have hq5_nn : 0 ≤ 1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120 - x ^ 5 / 720 := q5_nonneg_unit hx_pos.le hx_le1
    have hT1 : ((46707 : ℝ) / 10000 + ((18109 : ℝ) / 5000) * u) *
        (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 + x ^ 4 / 120 - x ^ 5 / 720) ≤
        L * (L - 1) * ell * ((1 - Real.exp (-x)) / x) :=
      mul_le_mul hP_lo hq5 hq5_nn (by nlinarith only [hP_lo, hu_pos])
    have hT2 : L * Real.exp (-x) ≤ ((271829 : ℝ) / 100000 + ((13683 : ℝ) / 10000) * u) *
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) :=
      mul_le_mul hL_hi hp6 (Real.exp_pos (-x)).le (by nlinarith only [hu_pos])
    have hbern := bern_Am_all hx_pos.le hx_le1 hu_pos.le hu_le
    linarith only [hFq_eq, hT1, hT2, hbern]
  · -- `hb_all`: `-288 / 1000 ≤ bVal q s + u`
    intro s hs1 hsq
    set x : ℝ := ((q : ℝ) - (s : ℝ)) * Real.log lam
    have hqs_pos : (0 : ℝ) < (q : ℝ) - (s : ℝ) := by
      have : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
      linarith
    have hx_pos : 0 < x := mul_pos hqs_pos hlog_pos
    have hx_le1 : x ≤ 1 := by
      have h1 : (q : ℝ) - (s : ℝ) ≤ (q : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        linarith
      linarith only [mul_le_mul_of_nonneg_right h1 hlog_pos.le, hell_le1]
    have hls_eq : lam ^ s = L * Real.exp (-x) := by
      have h1 : lam ^ s = Real.exp ((s : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      have h2 : L = Real.exp ((q : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      rw [h1, h2, ← Real.exp_add]; congr 1; dsimp [x]; ring
    have hfrac_ge : x ≤ ((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1) := by
      have h1 : x = (((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1)) * ell := by
        dsimp [x, ell]; field_simp [hq1pos.ne']
      rw [h1]
      exact mul_le_of_le_one_right (div_nonneg hqs_pos.le hq1pos.le) hell_le1
    have hb_ge : (L * (L - 2 - u) + L * x) * Real.exp (-x) - 2 * (1 + u) + u ≤ bVal q s + u := by
      dsimp only [bVal]
      change _ ≤ lam ^ s * (L - lam - ((s : ℝ) - 1) / ((q : ℝ) - 1)) - 2 * lam + u
      rw [hls_eq, hlam_eq]
      have hsub : ((s : ℝ) - 1) / ((q : ℝ) - 1) = 1 - ((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1) := by
        field_simp [hq1pos.ne']; ring
      rw [hsub]
      have hLpos : 0 < L * Real.exp (-x) := mul_pos (by linarith only [hL_lo, hu_pos]) (Real.exp_pos (-x))
      nlinarith only [hfrac_ge, hLpos]
    have hp5 := (exp_neg_taylor_bounds hx_pos.le).2.2.2.2.1
    have hp5_nn := p5_nonneg_unit hx_pos.le hx_le1
    have hcoeff_ge : ((4881 : ℝ) / 2500 + ((19159 : ℝ) / 10000) * u) +
        ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) * x ≤ L * (L - 2 - u) + L * x := by
      nlinarith only [hB0_lo, hL_lo, hx_pos]
    have hprod_ge : (((4881 : ℝ) / 2500 + ((19159 : ℝ) / 10000) * u) +
        ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) * x) *
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) ≤
        (L * (L - 2 - u) + L * x) * Real.exp (-x) :=
      mul_le_mul hcoeff_ge hp5 hp5_nn (by nlinarith only [hcoeff_ge, hu_pos, hx_pos])
    have hbern := bern_ba_all hx_pos.le hx_le1 hu_pos.le hu_le
    change (-288 / 1000 : ℝ) ≤ bVal q s + u
    linarith only [hb_ge, hprod_ge, hbern]
  · -- `hb_pair`: for `2 ≤ s < q`, `x_s + x_{q+1-s} = ell ≤ 1`, so one has `x ≤ 1/2` (`≥ -48/1000`) and both have `≥ -288/1000`!
    intro _ s hs2 hsq
    have hb_any : ∀ k, 1 ≤ k → k < q → (-288 / 1000 : ℝ) ≤ bVal q k + u ∧
        (((q : ℝ) - (k : ℝ)) * Real.log lam ≤ 1 / 2 → (-48 / 1000 : ℝ) ≤ bVal q k + u) := by
      intro k hk1 hkq
      set x : ℝ := ((q : ℝ) - (k : ℝ)) * Real.log lam
      have hqk_pos : (0 : ℝ) < (q : ℝ) - (k : ℝ) := by
        have : (k : ℝ) < (q : ℝ) := by exact_mod_cast hkq
        linarith
      have hx_pos : 0 < x := mul_pos hqk_pos hlog_pos
      have hx_le1 : x ≤ 1 := by
        have h1 : (q : ℝ) - (k : ℝ) ≤ (q : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        linarith only [mul_le_mul_of_nonneg_right h1 hlog_pos.le, hell_le1]
      have hls_eq : lam ^ k = L * Real.exp (-x) := by
        have h1 : lam ^ k = Real.exp ((k : ℝ) * Real.log lam) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
        have h2 : L = Real.exp ((q : ℝ) * Real.log lam) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
        rw [h1, h2, ← Real.exp_add]; congr 1; dsimp [x]; ring
      have hfrac_ge : x ≤ ((q : ℝ) - (k : ℝ)) / ((q : ℝ) - 1) := by
        have h1 : x = (((q : ℝ) - (k : ℝ)) / ((q : ℝ) - 1)) * ell := by
          dsimp [x, ell]; field_simp [hq1pos.ne']
        rw [h1]; exact mul_le_of_le_one_right (div_nonneg hqk_pos.le hq1pos.le) hell_le1
      have hb_ge : (((4881 : ℝ) / 2500 + ((19159 : ℝ) / 10000) * u) +
          ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) * x) *
          (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) - 2 * (1 + u) + u ≤ bVal q k + u := by
        have hstep1 : (L * (L - 2 - u) + L * x) * Real.exp (-x) - 2 * (1 + u) + u ≤ bVal q k + u := by
          dsimp only [bVal]
          change _ ≤ lam ^ k * (L - lam - ((k : ℝ) - 1) / ((q : ℝ) - 1)) - 2 * lam + u
          rw [hls_eq, hlam_eq]
          have hsub : ((k : ℝ) - 1) / ((q : ℝ) - 1) = 1 - ((q : ℝ) - (k : ℝ)) / ((q : ℝ) - 1) := by
            field_simp [hq1pos.ne']; ring
          rw [hsub]
          have hLpos : 0 < L * Real.exp (-x) := mul_pos (by linarith only [hL_lo, hu_pos]) (Real.exp_pos (-x))
          nlinarith only [hfrac_ge, hLpos]
        have hcoeff_ge : ((4881 : ℝ) / 2500 + ((19159 : ℝ) / 10000) * u) +
            ((271828 : ℝ) / 100000 + ((3391 : ℝ) / 2500) * u) * x ≤ L * (L - 2 - u) + L * x := by
          nlinarith only [hB0_lo, hL_lo, hx_pos]
        have hprod_ge := mul_le_mul hcoeff_ge (exp_neg_taylor_bounds hx_pos.le).2.2.2.2.1
          (p5_nonneg_unit hx_pos.le hx_le1) (by nlinarith only [hcoeff_ge, hu_pos, hx_pos])
        linarith only [hstep1, hprod_ge]
      exact ⟨by linarith only [hb_ge, bern_ba_all hx_pos.le hx_le1 hu_pos.le hu_le],
        fun hxhalf => by linarith only [hb_ge, bern_bh_all hx_pos.le hxhalf hu_pos.le hu_le]⟩
    have hsum_x : ((q : ℝ) - (s : ℝ)) * Real.log lam + ((q : ℝ) - ((q + 1 - s : ℕ) : ℝ)) * Real.log lam = ell := by
      rw [Nat.cast_sub (by omega : s ≤ q + 1), Nat.cast_add, Nat.cast_one]
      dsimp [ell]; ring
    have h1 := hb_any s (by omega) hsq
    have h2 := hb_any (q + 1 - s) (by omega) (by omega)
    by_cases hhalf : ((q : ℝ) - (s : ℝ)) * Real.log lam ≤ 1 / 2
    · change (-288 / 1000 : ℝ) + (-48 / 1000 : ℝ) ≤ (bVal q s + u) + (bVal q (q + 1 - s) + u)
      linarith only [h1.2 hhalf, h2.1]
    · have hhalf2 : ((q : ℝ) - ((q + 1 - s : ℕ) : ℝ)) * Real.log lam ≤ 1 / 2 := by
        linarith only [hsum_x, hell_le1, hhalf]
      change (-288 / 1000 : ℝ) + (-48 / 1000 : ℝ) ≤ (bVal q s + u) + (bVal q (q + 1 - s) + u)
      linarith only [h1.1, h2.2 hhalf2]
  · -- `hEw_hi`: `Ew1 q t ≤ (36 / 1000) * (1 - lam^{-t})`
    intro _ t ht3 htq
    set z : ℝ := ((t : ℝ) - 2) * Real.log lam
    have ht2_pos : (0 : ℝ) < (t : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
      linarith
    have hz_pos : 0 < z := mul_pos ht2_pos hlog_pos
    have hz_le1 : z ≤ 1 := by
      have h1 : (t : ℝ) - 2 ≤ (q : ℝ) - 1 := by
        have : (t : ℝ) ≤ (q : ℝ) := by exact_mod_cast htq
        linarith
      linarith only [mul_le_mul_of_nonneg_right h1 hlog_pos.le, hell_le1]
    have hexp_inv : (lam ^ (t - 2))⁻¹ = Real.exp (-z) := by
      have h1 : lam ^ (t - 2) = Real.exp (((t - 2 : ℕ) : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      have hcast : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat]
      rw [h1, hcast, ← Real.exp_neg]
    have hexp_rem : lam ^ (q + 2 - t) = L * Real.exp (-z) := by
      have h1 : lam ^ (q + 2 - t) = Real.exp (((q + 2 - t : ℕ) : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      have h2 : L = Real.exp ((q : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      have hcast : ((q + 2 - t : ℕ) : ℝ) = (q : ℝ) + 2 - (t : ℝ) := by
        rw [Nat.cast_sub (by omega : t ≤ q + 2), Nat.cast_add, Nat.cast_ofNat]
      rw [h1, h2, hcast, ← Real.exp_add]; congr 1; dsimp [z]; ring
    have h1m_le : 1 - Real.exp (-z) ≤ 1 - (lam ^ t)⁻¹ := by
      rw [← hexp_inv]
      have hpow : lam ^ (t - 2) ≤ lam ^ t := pow_le_pow_right₀ hlam_gt1.le (by omega)
      have hinv := inv_anti₀ (pow_pos (by linarith only [hlam_gt1]) _) hpow
      linarith only [hinv]
    suffices hstrict : Ew1 q t ≤ (36 / 1000 : ℝ) * (1 - Real.exp (-z)) by
      nlinarith only [hstrict, h1m_le]
    have hEw_eq : Ew1 q t =
        z * ((L / ((q : ℝ) * Real.log lam)) * Real.exp (-z) *
            ((L - 2 - u / 2) + z * (1 / (2 * ell))) -
          2 * (1 + u) * ((1 - Real.exp (-z)) / z)) := by
      dsimp only [Ew1]
      rw [ite_eq_right (by omega : ¬(t ≤ 2))]
      change (lam ^ (q + 2 - t) / (q : ℝ)) * ((t : ℝ) - 2) *
          (L - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
        2 * lam * (1 - (lam ^ (t - 2))⁻¹) = _
      conv_lhs => rw [hexp_rem, hexp_inv, hlam_eq]
      have hinner : L - (1 + u) - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1)) =
          (L - 2 - u / 2) + z * (1 / (2 * ell)) := by
        dsimp only [z, ell, u]
        field_simp [hq1pos.ne', hlog_pos.ne']; ring
      rw [hinner]
      have hmul_z : (L * Real.exp (-z) / (q : ℝ)) * ((t : ℝ) - 2) =
          z * ((L / ((q : ℝ) * Real.log lam)) * Real.exp (-z)) := by
        have ht2_z : (t : ℝ) - 2 = z / Real.log lam := by dsimp only [z]; field_simp [hlog_pos.ne']
        rw [ht2_z]; field_simp [hqpos.ne', hlog_pos.ne']
      have hz_div : 1 - Real.exp (-z) = z * ((1 - Real.exp (-z)) / z) := by
        field_simp [hz_pos.ne']
      rw [hmul_z]
      conv_lhs => rw [hz_div]
      ring
    rw [hEw_eq, show (36 / 1000 : ℝ) * (1 - Real.exp (-z)) = z * ((36 / 1000 : ℝ) * ((1 - Real.exp (-z)) / z)) by
      field_simp [hz_pos.ne']]
    refine mul_le_mul_of_nonneg_left ?_ hz_pos.le
    have hq5 := (exp_div_taylor_bounds hz_pos).1
    have hp6 := (exp_neg_taylor_bounds hz_pos.le).2.2.2.2.2
    have hG_hi : (L - 2 - u / 2) + z * (1 / (2 * ell)) ≤
        ((271829 : ℝ) / 100000 - 2) + (((13683 : ℝ) / 10000) - 1 / 2) * u +
          (1 / 2 + ((1263 : ℝ) / 5000) * u) * z := by
      nlinarith only [hL_hi, hg1_hi, hz_pos]
    have hG_nn : 0 ≤ (L - 2 - u / 2) + z * (1 / (2 * ell)) := by
      have : 0 ≤ z * (1 / (2 * ell)) := by positivity
      linarith only [hL_lo, hu_pos, hu_le, this]
    have hT1 : (L / ((q : ℝ) * Real.log lam)) * Real.exp (-z) * ((L - 2 - u / 2) + z * (1 / (2 * ell))) ≤
        ((13597 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720) *
          (((271829 : ℝ) / 100000 - 2) + (((13683 : ℝ) / 10000) - 1 / 2) * u +
            (1 / 2 + ((1263 : ℝ) / 5000) * u) * z) := by
      have ha : (L / ((q : ℝ) * Real.log lam)) * Real.exp (-z) ≤
          ((13597 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720) :=
        mul_le_mul hR_hi hp6 (Real.exp_pos (-z)).le (by norm_num)
      exact mul_le_mul ha hG_hi hG_nn (mul_nonneg (by norm_num) ((Real.exp_pos (-z)).le.trans hp6))
    have hT2 : (36 / 1000 + 2 * (1 + u)) * (1 - z / 2 + z ^ 2 / 6 - z ^ 3 / 24 + z ^ 4 / 120 - z ^ 5 / 720) ≤
        (36 / 1000 + 2 * (1 + u)) * ((1 - Real.exp (-z)) / z) :=
      mul_le_mul_of_nonneg_left hq5 (by linarith only [hu_pos])
    have hbern := bern_Ep_all hz_pos.le hz_le1 hu_pos.le hu_le
    linarith only [hT1, hT2, hbern]
  · -- `hEw_lo`: `-(92 / 1000) * (1 - lam^{-t}) ≤ Ew1 q t`
    intro _ t ht3 htq
    set z : ℝ := ((t : ℝ) - 2) * Real.log lam
    have ht2_pos : (0 : ℝ) < (t : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
      linarith
    have hz_pos : 0 < z := mul_pos ht2_pos hlog_pos
    have hz_le1 : z ≤ 1 := by
      have h1 : (t : ℝ) - 2 ≤ (q : ℝ) - 1 := by
        have : (t : ℝ) ≤ (q : ℝ) := by exact_mod_cast htq
        linarith
      linarith only [mul_le_mul_of_nonneg_right h1 hlog_pos.le, hell_le1]
    have hexp_inv : (lam ^ (t - 2))⁻¹ = Real.exp (-z) := by
      have h1 : lam ^ (t - 2) = Real.exp (((t - 2 : ℕ) : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      have hcast : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat]
      rw [h1, hcast, ← Real.exp_neg]
    have hexp_rem : lam ^ (q + 2 - t) = L * Real.exp (-z) := by
      have h1 : lam ^ (q + 2 - t) = Real.exp (((q + 2 - t : ℕ) : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      have h2 : L = Real.exp ((q : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hlam_gt1])]
      have hcast : ((q + 2 - t : ℕ) : ℝ) = (q : ℝ) + 2 - (t : ℝ) := by
        rw [Nat.cast_sub (by omega : t ≤ q + 2), Nat.cast_add, Nat.cast_ofNat]
      rw [h1, h2, hcast, ← Real.exp_add]; congr 1; dsimp [z]; ring
    have h1m_le : 1 - Real.exp (-z) ≤ 1 - (lam ^ t)⁻¹ := by
      rw [← hexp_inv]
      have hpow : lam ^ (t - 2) ≤ lam ^ t := pow_le_pow_right₀ hlam_gt1.le (by omega)
      have hinv := inv_anti₀ (pow_pos (by linarith only [hlam_gt1]) _) hpow
      linarith only [hinv]
    suffices hstrict : -(92 / 1000 : ℝ) * (1 - Real.exp (-z)) ≤ Ew1 q t by
      nlinarith only [hstrict, h1m_le]
    have hEw_eq : Ew1 q t =
        z * ((L / ((q : ℝ) * Real.log lam)) * Real.exp (-z) *
            ((L - 2 - u / 2) + z * (1 / (2 * ell))) -
          2 * (1 + u) * ((1 - Real.exp (-z)) / z)) := by
      dsimp only [Ew1]
      rw [ite_eq_right (by omega : ¬(t ≤ 2))]
      change (lam ^ (q + 2 - t) / (q : ℝ)) * ((t : ℝ) - 2) *
          (L - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
        2 * lam * (1 - (lam ^ (t - 2))⁻¹) = _
      conv_lhs => rw [hexp_rem, hexp_inv, hlam_eq]
      have hinner : L - (1 + u) - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1)) =
          (L - 2 - u / 2) + z * (1 / (2 * ell)) := by
        dsimp only [z, ell, u]
        field_simp [hq1pos.ne', hlog_pos.ne']; ring
      rw [hinner]
      have hmul_z : (L * Real.exp (-z) / (q : ℝ)) * ((t : ℝ) - 2) =
          z * ((L / ((q : ℝ) * Real.log lam)) * Real.exp (-z)) := by
        have ht2_z : (t : ℝ) - 2 = z / Real.log lam := by dsimp only [z]; field_simp [hlog_pos.ne']
        rw [ht2_z]; field_simp [hqpos.ne', hlog_pos.ne']
      have hz_div : 1 - Real.exp (-z) = z * ((1 - Real.exp (-z)) / z) := by
        field_simp [hz_pos.ne']
      rw [hmul_z]
      conv_lhs => rw [hz_div]
      ring
    rw [hEw_eq, show -(92 / 1000 : ℝ) * (1 - Real.exp (-z)) = z * (-(92 / 1000 : ℝ) * ((1 - Real.exp (-z)) / z)) by
      field_simp [hz_pos.ne']]
    refine mul_le_mul_of_nonneg_left ?_ hz_pos.le
    have hq4 := (exp_div_taylor_bounds hz_pos).2
    have hp5 := (exp_neg_taylor_bounds hz_pos.le).2.2.2.2.1
    have hp5_nn := p5_nonneg_unit hz_pos.le hz_le1
    have hG_lo : ((271828 : ℝ) / 100000 - 2) + (((3391 : ℝ) / 2500) - 1 / 2) * u +
        (1 / 2 + ((1233 : ℝ) / 5000) * u) * z ≤ (L - 2 - u / 2) + z * (1 / (2 * ell)) := by
      nlinarith only [hL_lo, hg1_lo, hz_pos]
    have hG_lo_nn : 0 ≤ ((271828 : ℝ) / 100000 - 2) + (((3391 : ℝ) / 2500) - 1 / 2) * u +
        (1 / 2 + ((1233 : ℝ) / 5000) * u) * z := by nlinarith only [hu_pos, hz_pos]
    have hT1 : ((13591 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120) *
          (((271828 : ℝ) / 100000 - 2) + (((3391 : ℝ) / 2500) - 1 / 2) * u +
            (1 / 2 + ((1233 : ℝ) / 5000) * u) * z) ≤
        (L / ((q : ℝ) * Real.log lam)) * Real.exp (-z) * ((L - 2 - u / 2) + z * (1 / (2 * ell))) := by
      have ha : ((13591 : ℝ) / 5000) * (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120) ≤
          (L / ((q : ℝ) * Real.log lam)) * Real.exp (-z) :=
        mul_le_mul hR_lo hp5 hp5_nn (by linarith only [hR_lo])
      exact mul_le_mul ha hG_lo hG_lo_nn (mul_nonneg (by linarith only [hR_lo]) (Real.exp_pos (-z)).le)
    have hT2 : (92 / 1000 - 2 * (1 + u)) * (1 - z / 2 + z ^ 2 / 6 - z ^ 3 / 24 + z ^ 4 / 120) ≤
        (92 / 1000 - 2 * (1 + u)) * ((1 - Real.exp (-z)) / z) := by
      nlinarith only [hq4, hu_pos]
    have hbern := bern_Em_all hz_pos.le hz_le1 hu_pos.le hu_le
    linarith only [hT1, hT2, hbern]

/-! #### Zero-Table Pure-`ℕ` Interval Checker for All 48 Finite Base Cases `3 ≤ q ≤ 50` -/

private def powD : ℕ := 1000000
private def scaleM : ℤ := 1000

private def powLo (q : ℕ) : ℕ → ℕ
  | 0 => powD
  | k + 1 => (powLo q k * q) / (q - 1)

private def powHi (q : ℕ) : ℕ → ℕ
  | 0 => powD
  | k + 1 => (powHi q k * q + (q - 2)) / (q - 1)

private theorem powLo_le_pow_le_powHi {q : ℕ} (hq : 3 ≤ q) (k : ℕ) :
    ((powLo q k : ℝ) / (powD : ℝ)) ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ k ∧
    ((q : ℝ) / ((q : ℝ) - 1)) ^ k ≤ ((powHi q k : ℝ) / (powD : ℝ)) := by
  have hDpos : (0 : ℝ) < (powD : ℝ) := by norm_num [powD]
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  induction k with
  | zero => simp [powLo, powHi, powD]
  | succ m ih =>
    rw [pow_succ]
    constructor
    · have hnat : powLo q (m + 1) * (q - 1) ≤ powLo q m * q := Nat.div_mul_le_self _ _
      have hcast : (powLo q (m + 1) : ℝ) * ((q : ℝ) - 1) ≤ (powLo q m : ℝ) * (q : ℝ) := by
        have h1 : ((powLo q (m + 1) * (q - 1) : ℕ) : ℝ) ≤ ((powLo q m * q : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at h1
        rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h1
      have hstep : (powLo q (m + 1) : ℝ) / (powD : ℝ) ≤
          ((powLo q m : ℝ) / (powD : ℝ)) * ((q : ℝ) / ((q : ℝ) - 1)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hDpos (mul_pos hDpos hq1pos)]
        nlinarith only [hcast, hDpos]
      exact hstep.trans (mul_le_mul_of_nonneg_right ih.1 (div_nonneg hqpos.le hq1pos.le))
    · have hnat : powHi q m * q ≤ powHi q (m + 1) * (q - 1) := by
        dsimp only [powHi]
        have hdm := Nat.div_add_mod (powHi q m * q + (q - 2)) (q - 1)
        have hmlt := Nat.mod_lt (powHi q m * q + (q - 2)) (by omega : 0 < q - 1)
        rw [Nat.mul_comm] at hdm
        omega
      have hcast : (powHi q m : ℝ) * (q : ℝ) ≤ (powHi q (m + 1) : ℝ) * ((q : ℝ) - 1) := by
        have h1 : ((powHi q m * q : ℕ) : ℝ) ≤ ((powHi q (m + 1) * (q - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at h1
        rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h1
      have hstep : ((powHi q m : ℝ) / (powD : ℝ)) * ((q : ℝ) / ((q : ℝ) - 1)) ≤
          (powHi q (m + 1) : ℝ) / (powD : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hDpos hq1pos) hDpos]
        nlinarith only [hcast, hDpos]
      exact (mul_le_mul_of_nonneg_right ih.2 (div_nonneg hqpos.le hq1pos.le)).trans hstep

private def checkQBand (q : ℕ) (Ap Am Ep Em ym ba bh : ℤ) : Bool :=
  let D : ℤ := (powD : ℤ)
  let M : ℤ := scaleM
  let qz : ℤ := (q : ℤ)
  let Llo : ℤ := (powLo q q : ℤ)
  let Lhi : ℤ := (powHi q q : ℤ)
  let okYm : Bool := decide (((powHi q (q - 1) : ℤ) * qz - D * (2 * qz - 1)) * M ≤ ym * D * qz)
  let okB0 : Bool := decide (ba * (qz - 1) ≤ M) && decide (bh * (qz - 1) ≤ M)
  let okS : Bool := (List.range (q - 1)).all fun idx =>
    let s := idx + 1
    let sz : ℤ := (s : ℤ)
    let lslo : ℤ := (powLo q s : ℤ)
    let lshi : ℤ := (powHi q s : ℤ)
    let denF : ℤ := (qz - sz) * (qz - 1) * D * D
    let numFhi : ℤ := (qz - 1) * (qz - 1) * (Lhi - D) * (Lhi - lslo) -
      (qz - sz) * (qz - 1) * D * lslo - 2 * qz * (qz - sz) * D * D
    let numFlo : ℤ := (qz - 1) * (qz - 1) * (Llo - D) * (Llo - lshi) -
      (qz - sz) * (qz - 1) * D * lshi - 2 * qz * (qz - sz) * D * D
    let numBlo : ℤ := lslo * ((qz - 1) * Llo - (qz + sz - 1) * D) - (2 * qz - 1) * D * D
    let denB : ℤ := (qz - 1) * D * D
    decide (numFhi * M ≤ Ap * denF) &&
    decide (-Am * denF ≤ numFlo * M) &&
    decide ((qz + sz - 1) * D ≤ (qz - 1) * Llo) &&
    decide (ba * denB ≤ numBlo * M)
  let okPair : Bool := (List.range (q - 2)).all fun idx =>
    let s := idx + 2
    let s2 := q + 1 - s
    let sz : ℤ := (s : ℤ)
    let s2z : ℤ := (s2 : ℤ)
    let n1 : ℤ := (powLo q s : ℤ) * ((qz - 1) * Llo - (qz + sz - 1) * D) - (2 * qz - 1) * D * D
    let n2 : ℤ := (powLo q s2 : ℤ) * ((qz - 1) * Llo - (qz + s2z - 1) * D) - (2 * qz - 1) * D * D
    let denB : ℤ := (qz - 1) * D * D
    decide ((ba + bh) * denB ≤ (n1 + n2) * M)
  let okT : Bool := (List.range (q - 2)).all fun idx =>
    let t := idx + 3
    let tz : ℤ := (t : ℤ)
    let ltlo : ℤ := (powLo q t : ℤ)
    let lmtlo : ℤ := (powLo q (t - 2) : ℤ)
    let lmthi : ℤ := (powHi q (t - 2) : ℤ)
    let lremlo : ℤ := (powLo q (q + 2 - t) : ℤ)
    let lremhi : ℤ := (powHi q (q + 2 - t) : ℤ)
    let denEhi : ℤ := 2 * qz * (qz - 1) * D * D * lmtlo
    let numEhi : ℤ := lremhi * (tz - 2) * (2 * (qz - 1) * Lhi - (4 * qz - 1 - tz) * D) * lmtlo -
      4 * qz * qz * D * D * (lmtlo - D)
    let denElo : ℤ := 2 * qz * (qz - 1) * D * D * lmthi
    let numElo : ℤ := lremlo * (tz - 2) * (2 * (qz - 1) * Llo - (4 * qz - 1 - tz) * D) * lmthi -
      4 * qz * qz * D * D * (lmthi - D)
    decide (D < ltlo) &&
    decide ((4 * qz - 1 - tz) * D ≤ 2 * (qz - 1) * Llo) &&
    decide (numEhi * ltlo * M ≤ Ep * denEhi * (ltlo - D)) &&
    decide (-Em * denElo * (ltlo - D) ≤ numElo * ltlo * M)
  okYm && okB0 && okS && okPair && okT

private theorem signLaw_of_checkQBand {q r : ℕ} (hq : 3 ≤ q) (hr : 3 ≤ r)
    (Ap Am Ep Em ym ba bh : ℤ)
    (hAp0 : (0 : ℝ) ≤ (Ap : ℝ) / 1000) (hAm0 : (0 : ℝ) ≤ (Am : ℝ) / 1000)
    (hEp0 : (0 : ℝ) ≤ (Ep : ℝ) / 1000) (hEm0 : (0 : ℝ) ≤ (Em : ℝ) / 1000)
    (hym_lt : ((ym : ℝ) / 1000) < 1)
    (hbdry4 : ((Ap : ℝ) / 1000 + ((ym : ℝ) / 1000) * ((Am : ℝ) / 1000)) / (1 - ((ym : ℝ) / 1000) ^ 2) +
      ((Am : ℝ) / 1000 + ((ym : ℝ) / 1000) * ((Ap : ℝ) / 1000)) / (1 - ((ym : ℝ) / 1000) ^ 2) < 1)
    (hint4 : 2 * (((Am : ℝ) / 1000 + ((ym : ℝ) / 1000) * ((Ap : ℝ) / 1000)) / (1 - ((ym : ℝ) / 1000) ^ 2)) <
      1 + 2 * ((ba : ℝ) / 1000))
    (hbdry3 : ((((Ap : ℝ) / 1000 + ((ym : ℝ) / 1000) * ((Em : ℝ) / 1000)) +
      ((ym : ℝ) / 1000) * ((Am : ℝ) / 1000 + ((ym : ℝ) / 1000) * ((Ep : ℝ) / 1000))) /
        (1 - ((ym : ℝ) / 1000) ^ 2)) + ((Ep : ℝ) / 1000) +
      ((((Am : ℝ) / 1000 + ((ym : ℝ) / 1000) * ((Ep : ℝ) / 1000)) +
        ((ym : ℝ) / 1000) * ((Ap : ℝ) / 1000 + ((ym : ℝ) / 1000) * ((Em : ℝ) / 1000))) /
          (1 - ((ym : ℝ) / 1000) ^ 2)) + ((Em : ℝ) / 1000) < 1)
    (hint3 : 2 * ((((Am : ℝ) / 1000 + ((ym : ℝ) / 1000) * ((Ep : ℝ) / 1000)) +
      ((ym : ℝ) / 1000) * ((Ap : ℝ) / 1000 + ((ym : ℝ) / 1000) * ((Em : ℝ) / 1000))) /
        (1 - ((ym : ℝ) / 1000) ^ 2)) < 1 + ((ba : ℝ) / 1000) + ((bh : ℝ) / 1000))
    (hchk : checkQBand q Ap Am Ep Em ym ba bh = true) :
    SignLaw q (q * r + 1) := by
  dsimp only [checkQBand] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hokYm, ⟨hokB0a, hokB0h⟩⟩, hokS⟩, hokPair⟩, hokT⟩
  have hDpos : (0 : ℝ) < (powD : ℝ) := by norm_num [powD]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  set lam : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  set L : ℝ := lam ^ q
  have hlam_gt1 : 1 < lam := by dsimp [lam]; rw [one_lt_div hq1pos]; linarith
  have hL_bd := powLo_le_pow_le_powHi hq q
  have hL_lo : (powLo q q : ℝ) / (powD : ℝ) ≤ L := hL_bd.1
  have hL_hi : L ≤ (powHi q q : ℝ) / (powD : ℝ) := hL_bd.2
  have hL_ge1 : (1 : ℝ) ≤ L := one_le_pow₀ hlam_gt1.le
  have hD_le_Lhi : (powD : ℝ) ≤ (powHi q q : ℝ) := by
    have := (le_div_iff₀ hDpos).mp (hL_ge1.trans hL_hi); linarith only [this]
  have hpowLo_pos : ∀ k, (0 : ℝ) < (powLo q k : ℝ) := by
    intro k
    induction k with
    | zero => norm_num [powLo, powD]
    | succ m ih =>
      have h1 : (powLo q m : ℝ) ≤ (powLo q (m + 1) : ℝ) := by
        have hnat : powLo q m ≤ (powLo q m * q) / (q - 1) := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < q - 1)]
          exact Nat.mul_le_mul_left _ (by omega)
        exact_mod_cast hnat
      linarith only [ih, h1]
  have hpowHi_pos : ∀ k, (0 : ℝ) < (powHi q k : ℝ) := fun k => by
    have h1 := (powLo_le_pow_le_powHi hq k).1.trans (powLo_le_pow_le_powHi hq k).2
    have h2 : (powLo q k : ℝ) ≤ (powHi q k : ℝ) := by
      have := (div_le_div_iff_of_pos_right hDpos).mp h1; exact this
    linarith only [hpowLo_pos k, h2]
  have hbVal_lo_of_int : ∀ s, 1 ≤ s → s < q →
      ((q : ℤ) + (s : ℤ) - 1) * (powD : ℤ) ≤ ((q : ℤ) - 1) * (powLo q q : ℤ) →
      (((powLo q s : ℝ) * (((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) -
          (2 * (q : ℝ) - 1) * (powD : ℝ) ^ 2) / (((q : ℝ) - 1) * (powD : ℝ) ^ 2)) ≤
        bVal q s + 1 / ((q : ℝ) - 1) := by
    intro s hs1 hsq hnnZ
    have hls := (powLo_le_pow_le_powHi hq s).1
    have hnnR : 0 ≤ ((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ) := by
      have hcast : (((q : ℤ) + (s : ℤ) - 1) * (powD : ℤ) : ℝ) ≤ (((q : ℤ) - 1) * (powLo q q : ℤ) : ℝ) := by
        exact_mod_cast hnnZ
      push_cast at hcast; linarith only [hcast]
    have hinner_lo : (((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) /
        (((q : ℝ) - 1) * (powD : ℝ)) ≤ L - lam - ((s : ℝ) - 1) / ((q : ℝ) - 1) := by
      have heq : (((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) /
          (((q : ℝ) - 1) * (powD : ℝ)) = (powLo q q : ℝ) / (powD : ℝ) - lam - ((s : ℝ) - 1) / ((q : ℝ) - 1) := by
        dsimp [lam]; field_simp [hq1pos.ne', hDpos.ne']; ring
      linarith only [heq, hL_lo]
    have hprod : ((powLo q s : ℝ) / (powD : ℝ)) *
        ((((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) /
          (((q : ℝ) - 1) * (powD : ℝ))) ≤ lam ^ s * (L - lam - ((s : ℝ) - 1) / ((q : ℝ) - 1)) :=
      mul_le_mul hls hinner_lo (div_nonneg hnnR (mul_pos hq1pos hDpos).le) (pow_nonneg (by linarith only [hlam_gt1]) s)
    dsimp only [bVal]
    change _ ≤ lam ^ s * (L - lam - ((s : ℝ) - 1) / ((q : ℝ) - 1)) - 2 * lam + 1 / ((q : ℝ) - 1)
    have htail : ((powLo q s : ℝ) * (((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) -
        (2 * (q : ℝ) - 1) * (powD : ℝ) ^ 2) / (((q : ℝ) - 1) * (powD : ℝ) ^ 2) =
      ((powLo q s : ℝ) / (powD : ℝ)) *
        ((((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) /
          (((q : ℝ) - 1) * (powD : ℝ))) - 2 * lam + 1 / ((q : ℝ) - 1) := by
      dsimp [lam]; field_simp [hq1pos.ne', hDpos.ne']; ring
    linarith only [hprod, htail]
  refine signLaw_of_r_ge_3_bounds hq hr
    ((Ap : ℝ) / 1000) ((Am : ℝ) / 1000) ((Ep : ℝ) / 1000) ((Em : ℝ) / 1000)
    ((ym : ℝ) / 1000) ((ba : ℝ) / 1000) ((bh : ℝ) / 1000)
    hAp0 hAm0 hEp0 hEm0 ?_ hym_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ => hbdry4) (fun _ => hint4) (fun _ => hbdry3) (fun _ => hint3)
  · -- `yPull q (q - 1) ≤ ym / 1000`
    have hZ := of_decide_eq_true hokYm
    have hR : (((powHi q (q - 1) : ℝ) * (q : ℝ) - (powD : ℝ) * (2 * (q : ℝ) - 1)) * 1000) ≤
        (ym : ℝ) * (powD : ℝ) * (q : ℝ) := by
      have hcast : ((((powHi q (q - 1) : ℤ) * (q : ℤ) - (powD : ℤ) * (2 * (q : ℤ) - 1)) * scaleM : ℤ) : ℝ) ≤
          ((ym * (powD : ℤ) * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
      push_cast [scaleM] at hcast; exact hcast
    have hy_eq : yPull q (q - 1) = lam ^ (q - 1) - 1 - ((q : ℝ) - 1) / (q : ℝ) := by
      dsimp only [yPull]
      rw [show q - (q - 1) = 1 by omega, pow_one, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
        div_self hq1pos.ne', one_mul]
      change lam ^ (q - 1) - 1 - lam⁻¹ = _
      dsimp [lam]; rw [inv_div]
    have hhi := (powLo_le_pow_le_powHi hq (q - 1)).2
    rw [hy_eq]
    have hstep : (powHi q (q - 1) : ℝ) / (powD : ℝ) - 1 - ((q : ℝ) - 1) / (q : ℝ) ≤ (ym : ℝ) / 1000 := by
      have hden : (0 : ℝ) < (powD : ℝ) * (q : ℝ) * 1000 := by positivity
      rw [sub_sub, ← sub_nonneg]
      have hrew : (ym : ℝ) / 1000 - ((powHi q (q - 1) : ℝ) / (powD : ℝ) - (1 + ((q : ℝ) - 1) / (q : ℝ))) =
          ((ym : ℝ) * (powD : ℝ) * (q : ℝ) - ((powHi q (q - 1) : ℝ) * (q : ℝ) - (powD : ℝ) * (2 * (q : ℝ) - 1)) * 1000) /
            ((powD : ℝ) * (q : ℝ) * 1000) := by
        field_simp [hDpos.ne', hqpos.ne']; ring
      rw [hrew]; exact div_nonneg (by linarith only [hR]) hden.le
    linarith only [hhi, hstep]
  · -- `Fq q s ≤ Ap / 1000`
    intro s hs1 hsq
    have hmem : s - 1 ∈ List.range (q - 1) := List.mem_range.mpr (by omega)
    have hsall := List.all_eq_true.mp hokS (s - 1) hmem
    simp only [show s - 1 + 1 = s by omega, Bool.and_eq_true] at hsall
    have hZ := of_decide_eq_true hsall.1.1.1
    have hqs_pos : (0 : ℝ) < (q : ℝ) - (s : ℝ) := by
      have : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
      linarith
    have hR : ((((q : ℝ) - 1) * ((q : ℝ) - 1) * ((powHi q q : ℝ) - (powD : ℝ)) *
          ((powHi q q : ℝ) - (powLo q s : ℝ)) -
        ((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powLo q s : ℝ) -
        2 * (q : ℝ) * ((q : ℝ) - (s : ℝ)) * (powD : ℝ) * (powD : ℝ)) * 1000) ≤
        (Ap : ℝ) * (((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ)) := by
      have hc : ((((q : ℤ) - 1) * ((q : ℤ) - 1) * ((powHi q q : ℤ) - (powD : ℤ)) *
            ((powHi q q : ℤ) - (powLo q s : ℤ)) -
          ((q : ℤ) - (s : ℤ)) * ((q : ℤ) - 1) * (powD : ℤ) * (powLo q s : ℤ) -
          2 * (q : ℤ) * ((q : ℤ) - (s : ℤ)) * (powD : ℤ) * (powD : ℤ)) * scaleM : ℝ) ≤
          ((Ap * (((q : ℤ) - (s : ℤ)) * ((q : ℤ) - 1) * (powD : ℤ) * (powD : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast hZ
      push_cast [scaleM] at hc; exact hc
    have hls := (powLo_le_pow_le_powHi hq s).1
    have hFq_ub : Fq q s ≤ (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
        (((powHi q q : ℝ) / (powD : ℝ) - 1) * ((powHi q q : ℝ) / (powD : ℝ) - (powLo q s : ℝ) / (powD : ℝ))) -
        ((powLo q s : ℝ) / (powD : ℝ) + 2 * lam) := by
      dsimp only [Fq]
      change (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
          ((L - 1) * (L - lam ^ s) - (((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1)) * (lam ^ s + 2 * lam)) ≤ _
      have hre : (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
          ((L - 1) * (L - lam ^ s) - (((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1)) * (lam ^ s + 2 * lam)) =
          (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) * ((L - 1) * (L - lam ^ s)) - (lam ^ s + 2 * lam) := by
        field_simp [hq1pos.ne', hqs_pos.ne']
      rw [hre]
      have hpow_le : lam ^ s ≤ L := pow_le_pow_right₀ hlam_gt1.le (by omega)
      have hprod : (L - 1) * (L - lam ^ s) ≤
          ((powHi q q : ℝ) / (powD : ℝ) - 1) * ((powHi q q : ℝ) / (powD : ℝ) - (powLo q s : ℝ) / (powD : ℝ)) :=
        mul_le_mul (by linarith only [hL_hi]) (by linarith only [hL_hi, hls])
          (by linarith only [hpow_le]) (by linarith only [hL_ge1, hL_hi])
      have hmul := mul_le_mul_of_nonneg_left hprod (div_nonneg hq1pos.le hqs_pos.le)
      linarith only [hmul, hls]
    have hden_pos : (0 : ℝ) < ((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) * 1000 := by positivity
    have hstep : (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
        (((powHi q q : ℝ) / (powD : ℝ) - 1) * ((powHi q q : ℝ) / (powD : ℝ) - (powLo q s : ℝ) / (powD : ℝ))) -
        ((powLo q s : ℝ) / (powD : ℝ) + 2 * lam) ≤ (Ap : ℝ) / 1000 := by
      rw [← sub_nonneg]
      have hrew : (Ap : ℝ) / 1000 - ((((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
          (((powHi q q : ℝ) / (powD : ℝ) - 1) * ((powHi q q : ℝ) / (powD : ℝ) - (powLo q s : ℝ) / (powD : ℝ))) -
          ((powLo q s : ℝ) / (powD : ℝ) + 2 * lam)) =
        ((Ap : ℝ) * (((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ)) -
          ((((q : ℝ) - 1) * ((q : ℝ) - 1) * ((powHi q q : ℝ) - (powD : ℝ)) *
              ((powHi q q : ℝ) - (powLo q s : ℝ)) -
            ((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powLo q s : ℝ) -
            2 * (q : ℝ) * ((q : ℝ) - (s : ℝ)) * (powD : ℝ) * (powD : ℝ)) * 1000)) /
          (((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) * 1000) := by
        dsimp [lam]; field_simp [hq1pos.ne', hqs_pos.ne', hDpos.ne']; ring
      rw [hrew]; exact div_nonneg (by linarith only [hR]) hden_pos.le
    exact hFq_ub.trans hstep
  · -- `-Am / 1000 ≤ Fq q s`
    intro s hs1 hsq
    have hmem : s - 1 ∈ List.range (q - 1) := List.mem_range.mpr (by omega)
    have hsall := List.all_eq_true.mp hokS (s - 1) hmem
    simp only [show s - 1 + 1 = s by omega, Bool.and_eq_true] at hsall
    have hZ := of_decide_eq_true hsall.1.1.2
    have hnnZ := of_decide_eq_true hsall.1.2
    have hqs_pos : (0 : ℝ) < (q : ℝ) - (s : ℝ) := by
      have : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
      linarith
    have hR : -(Am : ℝ) * (((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ)) ≤
        ((((q : ℝ) - 1) * ((q : ℝ) - 1) * ((powLo q q : ℝ) - (powD : ℝ)) *
          ((powLo q q : ℝ) - (powHi q s : ℝ)) -
        ((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powHi q s : ℝ) -
        2 * (q : ℝ) * ((q : ℝ) - (s : ℝ)) * (powD : ℝ) * (powD : ℝ)) * 1000) := by
      have hc : ((-Am * (((q : ℤ) - (s : ℤ)) * ((q : ℤ) - 1) * (powD : ℤ) * (powD : ℤ)) : ℤ) : ℝ) ≤
          (((((q : ℤ) - 1) * ((q : ℤ) - 1) * ((powLo q q : ℤ) - (powD : ℤ)) *
              ((powLo q q : ℤ) - (powHi q s : ℤ)) -
            ((q : ℤ) - (s : ℤ)) * ((q : ℤ) - 1) * (powD : ℤ) * (powHi q s : ℤ) -
            2 * (q : ℤ) * ((q : ℤ) - (s : ℤ)) * (powD : ℤ) * (powD : ℤ)) * scaleM : ℤ) : ℝ) := by
        exact_mod_cast hZ
      push_cast [scaleM] at hc; exact hc
    have hLlo_ge1 : (1 : ℝ) ≤ (powLo q q : ℝ) / (powD : ℝ) := by
      have hcast : (((q : ℤ) + (s : ℤ) - 1) * (powD : ℤ) : ℝ) ≤ (((q : ℤ) - 1) * (powLo q q : ℤ) : ℝ) := by
        exact_mod_cast hnnZ
      push_cast at hcast
      rw [one_le_div hDpos]
      have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      nlinarith only [hcast, hq1pos, hDpos, hs1R]
    have hls := (powLo_le_pow_le_powHi hq s).2
    have hFq_lb : (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
        (((powLo q q : ℝ) / (powD : ℝ) - 1) * ((powLo q q : ℝ) / (powD : ℝ) - (powHi q s : ℝ) / (powD : ℝ))) -
        ((powHi q s : ℝ) / (powD : ℝ) + 2 * lam) ≤ Fq q s := by
      dsimp only [Fq]
      change _ ≤ (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
          ((L - 1) * (L - lam ^ s) - (((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1)) * (lam ^ s + 2 * lam))
      have hre : (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
          ((L - 1) * (L - lam ^ s) - (((q : ℝ) - (s : ℝ)) / ((q : ℝ) - 1)) * (lam ^ s + 2 * lam)) =
          (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) * ((L - 1) * (L - lam ^ s)) - (lam ^ s + 2 * lam) := by
        field_simp [hq1pos.ne', hqs_pos.ne']
      rw [hre]
      have hpow_le : lam ^ s ≤ L := pow_le_pow_right₀ hlam_gt1.le (by omega)
      have hprod : ((powLo q q : ℝ) / (powD : ℝ) - 1) * ((powLo q q : ℝ) / (powD : ℝ) - (powHi q s : ℝ) / (powD : ℝ)) ≤
          (L - 1) * (L - lam ^ s) := by
        have h1 : ((powLo q q : ℝ) / (powD : ℝ) - 1) * ((powLo q q : ℝ) / (powD : ℝ) - (powHi q s : ℝ) / (powD : ℝ)) ≤
            ((powLo q q : ℝ) / (powD : ℝ) - 1) * (L - lam ^ s) :=
          mul_le_mul_of_nonneg_left (by linarith only [hL_lo, hls]) (by linarith only [hLlo_ge1])
        have h2 : ((powLo q q : ℝ) / (powD : ℝ) - 1) * (L - lam ^ s) ≤ (L - 1) * (L - lam ^ s) :=
          mul_le_mul_of_nonneg_right (by linarith only [hL_lo]) (by linarith only [hpow_le])
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hprod (div_nonneg hq1pos.le hqs_pos.le)
      linarith only [hmul, hls]
    have hden_pos : (0 : ℝ) < ((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) * 1000 := by positivity
    have hstep : -((Am : ℝ) / 1000) ≤ (((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
        (((powLo q q : ℝ) / (powD : ℝ) - 1) * ((powLo q q : ℝ) / (powD : ℝ) - (powHi q s : ℝ) / (powD : ℝ))) -
        ((powHi q s : ℝ) / (powD : ℝ) + 2 * lam) := by
      rw [← sub_nonneg]
      have hrew : ((((q : ℝ) - 1) / ((q : ℝ) - (s : ℝ))) *
          (((powLo q q : ℝ) / (powD : ℝ) - 1) * ((powLo q q : ℝ) / (powD : ℝ) - (powHi q s : ℝ) / (powD : ℝ))) -
          ((powHi q s : ℝ) / (powD : ℝ) + 2 * lam)) - -((Am : ℝ) / 1000) =
        (((((q : ℝ) - 1) * ((q : ℝ) - 1) * ((powLo q q : ℝ) - (powD : ℝ)) *
              ((powLo q q : ℝ) - (powHi q s : ℝ)) -
            ((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powHi q s : ℝ) -
            2 * (q : ℝ) * ((q : ℝ) - (s : ℝ)) * (powD : ℝ) * (powD : ℝ)) * 1000) -
          (-(Am : ℝ) * (((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ)))) /
          (((q : ℝ) - (s : ℝ)) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) * 1000) := by
        dsimp [lam]; field_simp [hq1pos.ne', hqs_pos.ne', hDpos.ne']; ring
      rw [hrew]; exact div_nonneg (by linarith only [hR]) hden_pos.le
    exact hstep.trans hFq_lb
  · -- `ba / 1000 ≤ bVal q s + 1 / (q - 1)`
    intro s hs1 hsq
    have hmem : s - 1 ∈ List.range (q - 1) := List.mem_range.mpr (by omega)
    have hsall := List.all_eq_true.mp hokS (s - 1) hmem
    simp only [show s - 1 + 1 = s by omega, Bool.and_eq_true] at hsall
    have hnnZ := of_decide_eq_true hsall.1.2
    have hZ := of_decide_eq_true hsall.2
    have hR : (ba : ℝ) * (((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ)) ≤
        ((powLo q s : ℝ) * (((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) -
          (2 * (q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ)) * 1000 := by
      have hc : ((ba * (((q : ℤ) - 1) * (powD : ℤ) * (powD : ℤ)) : ℤ) : ℝ) ≤
          ((((powLo q s : ℤ) * (((q : ℤ) - 1) * (powLo q q : ℤ) - ((q : ℤ) + (s : ℤ) - 1) * (powD : ℤ)) -
            (2 * (q : ℤ) - 1) * (powD : ℤ) * (powD : ℤ)) * scaleM : ℤ) : ℝ) := by
        exact_mod_cast hZ
      push_cast [scaleM] at hc; exact hc
    have hstep : (ba : ℝ) / 1000 ≤
        (((powLo q s : ℝ) * (((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) -
            (2 * (q : ℝ) - 1) * (powD : ℝ) ^ 2) / (((q : ℝ) - 1) * (powD : ℝ) ^ 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (mul_pos hq1pos (sq_pos_of_pos hDpos))]
      nlinarith only [hR]
    exact hstep.trans (hbVal_lo_of_int s hs1 hsq hnnZ)
  · -- `hb_pair`
    intro _ s hs2 hsq
    have hmemP : s - 2 ∈ List.range (q - 2) := List.mem_range.mpr (by omega)
    have hZ := of_decide_eq_true (List.all_eq_true.mp hokPair (s - 2) hmemP)
    simp only [show s - 2 + 2 = s by omega] at hZ
    have hsall1 := List.all_eq_true.mp hokS (s - 1) (List.mem_range.mpr (by omega))
    simp only [show s - 1 + 1 = s by omega, Bool.and_eq_true] at hsall1
    have hsall2 := List.all_eq_true.mp hokS (q - s) (List.mem_range.mpr (by omega))
    simp only [show q - s + 1 = q + 1 - s by omega, Bool.and_eq_true] at hsall2
    have hb1 := hbVal_lo_of_int s (by omega) hsq (of_decide_eq_true hsall1.1.2)
    have hb2 := hbVal_lo_of_int (q + 1 - s) (by omega) (by omega) (of_decide_eq_true hsall2.1.2)
    have hR : ((ba : ℝ) + (bh : ℝ)) * (((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ)) ≤
        ((((powLo q s : ℝ) * (((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) -
            (2 * (q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ)) +
          ((powLo q (q + 1 - s) : ℝ) * (((q : ℝ) - 1) * (powLo q q : ℝ) -
              ((q : ℝ) + ((q + 1 - s : ℕ) : ℝ) - 1) * (powD : ℝ)) -
            (2 * (q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ))) * 1000) := by
      have hc : (((ba + bh) * (((q : ℤ) - 1) * (powD : ℤ) * (powD : ℤ)) : ℤ) : ℝ) ≤
          (((((powLo q s : ℤ) * (((q : ℤ) - 1) * (powLo q q : ℤ) - ((q : ℤ) + (s : ℤ) - 1) * (powD : ℤ)) -
              (2 * (q : ℤ) - 1) * (powD : ℤ) * (powD : ℤ)) +
            ((powLo q (q + 1 - s) : ℤ) * (((q : ℤ) - 1) * (powLo q q : ℤ) -
                ((q : ℤ) + ((q + 1 - s : ℕ) : ℤ) - 1) * (powD : ℤ)) -
              (2 * (q : ℤ) - 1) * (powD : ℤ) * (powD : ℤ))) * scaleM : ℤ) : ℝ) := by
        exact_mod_cast hZ
      push_cast [scaleM] at hc; exact hc
    have hstep : (ba : ℝ) / 1000 + (bh : ℝ) / 1000 ≤
        (((powLo q s : ℝ) * (((q : ℝ) - 1) * (powLo q q : ℝ) - ((q : ℝ) + (s : ℝ) - 1) * (powD : ℝ)) -
            (2 * (q : ℝ) - 1) * (powD : ℝ) ^ 2) / (((q : ℝ) - 1) * (powD : ℝ) ^ 2)) +
        (((powLo q (q + 1 - s) : ℝ) * (((q : ℝ) - 1) * (powLo q q : ℝ) -
              ((q : ℝ) + ((q + 1 - s : ℕ) : ℝ) - 1) * (powD : ℝ)) -
            (2 * (q : ℝ) - 1) * (powD : ℝ) ^ 2) / (((q : ℝ) - 1) * (powD : ℝ) ^ 2)) := by
      rw [← add_div, ← add_div, div_le_div_iff₀ (by norm_num) (mul_pos hq1pos (sq_pos_of_pos hDpos))]
      nlinarith only [hR]
    linarith only [hstep, hb1, hb2]
  · -- `ba / 1000 ≤ 1 / (q - 1)`
    have hZ := of_decide_eq_true hokB0a
    have hR : (ba : ℝ) * ((q : ℝ) - 1) ≤ 1000 := by
      have hc : ((ba * ((q : ℤ) - 1) : ℤ) : ℝ) ≤ (scaleM : ℝ) := by exact_mod_cast hZ
      push_cast [scaleM] at hc; exact hc
    rw [div_le_div_iff₀ (by norm_num) hq1pos]; linarith only [hR]
  · -- `bh / 1000 ≤ 1 / (q - 1)`
    intro _
    have hZ := of_decide_eq_true hokB0h
    have hR : (bh : ℝ) * ((q : ℝ) - 1) ≤ 1000 := by
      have hc : ((bh * ((q : ℤ) - 1) : ℤ) : ℝ) ≤ (scaleM : ℝ) := by exact_mod_cast hZ
      push_cast [scaleM] at hc; exact hc
    rw [div_le_div_iff₀ (by norm_num) hq1pos]; linarith only [hR]
  · -- `hEw_hi`
    intro _ t ht3 htq
    have hmem : t - 3 ∈ List.range (q - 2) := List.mem_range.mpr (by omega)
    have htall := List.all_eq_true.mp hokT (t - 3) hmem
    simp only [show t - 3 + 3 = t by omega, Bool.and_eq_true] at htall
    have hDlt := of_decide_eq_true htall.1.1.1
    have hEnn := of_decide_eq_true htall.1.1.2
    have hZ := of_decide_eq_true htall.1.2
    have hltlo_gt : (powD : ℝ) < (powLo q t : ℝ) := by exact_mod_cast hDlt
    have hlmtlo_pos : (0 : ℝ) < (powLo q (t - 2) : ℝ) := hpowLo_pos (t - 2)
    have hltlo_pos : (0 : ℝ) < (powLo q t : ℝ) := by linarith only [hDpos, hltlo_gt]
    have ht2_pos : (0 : ℝ) < (t : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
      linarith
    have hEnnR : (4 * (q : ℝ) - 1 - (t : ℝ)) * (powD : ℝ) ≤ 2 * ((q : ℝ) - 1) * (powLo q q : ℝ) := by
      have hc : (((4 * (q : ℤ) - 1 - (t : ℤ)) * (powD : ℤ) : ℤ) : ℝ) ≤
          ((2 * ((q : ℤ) - 1) * (powLo q q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hEnn
      push_cast at hc; exact hc
    have hR : (((powHi q (q + 2 - t) : ℝ) * ((t : ℝ) - 2) *
          (2 * ((q : ℝ) - 1) * (powHi q q : ℝ) - (4 * (q : ℝ) - 1 - (t : ℝ)) * (powD : ℝ)) *
          (powLo q (t - 2) : ℝ) -
        4 * (q : ℝ) * (q : ℝ) * (powD : ℝ) * (powD : ℝ) * ((powLo q (t - 2) : ℝ) - (powD : ℝ))) *
          (powLo q t : ℝ) * 1000) ≤
        (Ep : ℝ) * (2 * (q : ℝ) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) * (powLo q (t - 2) : ℝ)) *
          ((powLo q t : ℝ) - (powD : ℝ)) := by
      have hc : ((((powHi q (q + 2 - t) : ℤ) * ((t : ℤ) - 2) *
            (2 * ((q : ℤ) - 1) * (powHi q q : ℤ) - (4 * (q : ℤ) - 1 - (t : ℤ)) * (powD : ℤ)) *
            (powLo q (t - 2) : ℤ) -
          4 * (q : ℤ) * (q : ℤ) * (powD : ℤ) * (powD : ℤ) * ((powLo q (t - 2) : ℤ) - (powD : ℤ))) *
            (powLo q t : ℤ) * scaleM : ℤ) : ℝ) ≤
          ((Ep * (2 * (q : ℤ) * ((q : ℤ) - 1) * (powD : ℤ) * (powD : ℤ) * (powLo q (t - 2) : ℤ)) *
            ((powLo q t : ℤ) - (powD : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hZ
      push_cast [scaleM] at hc; exact hc
    have hrem := (powLo_le_pow_le_powHi hq (q + 2 - t)).2
    have hlmt := (powLo_le_pow_le_powHi hq (t - 2)).1
    have hlt := (powLo_le_pow_le_powHi hq t).1
    have hinv_lmt : (lam ^ (t - 2))⁻¹ ≤ (powD : ℝ) / (powLo q (t - 2) : ℝ) := by
      rw [← inv_div]; exact inv_anti₀ (div_pos hlmtlo_pos hDpos) hlmt
    have hinv_lt : (lam ^ t)⁻¹ ≤ (powD : ℝ) / (powLo q t : ℝ) := by
      rw [← inv_div]; exact inv_anti₀ (div_pos hltlo_pos hDpos) hlt
    have hinner_nn : 0 ≤ L - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1)) := by
      have h1 : (powLo q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1)) =
          (2 * ((q : ℝ) - 1) * (powLo q q : ℝ) - (4 * (q : ℝ) - 1 - (t : ℝ)) * (powD : ℝ)) /
            (2 * ((q : ℝ) - 1) * (powD : ℝ)) := by
        dsimp [lam]; field_simp [hq1pos.ne', hDpos.ne']; ring
      have h2 : 0 ≤ (2 * ((q : ℝ) - 1) * (powLo q q : ℝ) - (4 * (q : ℝ) - 1 - (t : ℝ)) * (powD : ℝ)) /
            (2 * ((q : ℝ) - 1) * (powD : ℝ)) :=
        div_nonneg (by linarith only [hEnnR]) (by positivity)
      linarith only [hL_lo, h1, h2]
    have hEw_ub : Ew1 q t ≤ ((powHi q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) *
        ((powHi q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
        2 * lam * (1 - (powD : ℝ) / (powLo q (t - 2) : ℝ)) := by
      dsimp only [Ew1]
      rw [ite_eq_right (by omega : ¬(t ≤ 2))]
      change (lam ^ (q + 2 - t) / (q : ℝ)) * ((t : ℝ) - 2) *
          (L - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
        2 * lam * (1 - (lam ^ (t - 2))⁻¹) ≤ _
      have h1 : (lam ^ (q + 2 - t) / (q : ℝ)) * ((t : ℝ) - 2) ≤
          ((powHi q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrem hqpos.le) ht2_pos.le
      have h2 : (lam ^ (q + 2 - t) / (q : ℝ)) * ((t : ℝ) - 2) *
            (L - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) ≤
          ((powHi q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) *
            ((powHi q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) :=
        mul_le_mul h1 (by linarith only [hL_hi]) hinner_nn (by positivity)
      have h3 : 2 * lam * (1 - (powD : ℝ) / (powLo q (t - 2) : ℝ)) ≤ 2 * lam * (1 - (lam ^ (t - 2))⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith only [hinv_lmt]) (by linarith only [hlam_gt1])
      linarith only [h2, h3]
    have hstep : ((powHi q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) *
        ((powHi q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
        2 * lam * (1 - (powD : ℝ) / (powLo q (t - 2) : ℝ)) ≤
        ((Ep : ℝ) / 1000) * (1 - (powD : ℝ) / (powLo q t : ℝ)) := by
      have hden_pos : (0 : ℝ) < 2 * (q : ℝ) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) *
          (powLo q (t - 2) : ℝ) * (powLo q t : ℝ) * 1000 := by positivity
      rw [← sub_nonneg]
      have hrew : ((Ep : ℝ) / 1000) * (1 - (powD : ℝ) / (powLo q t : ℝ)) -
          (((powHi q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) *
            ((powHi q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
            2 * lam * (1 - (powD : ℝ) / (powLo q (t - 2) : ℝ))) =
        ((Ep : ℝ) * (2 * (q : ℝ) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) * (powLo q (t - 2) : ℝ)) *
            ((powLo q t : ℝ) - (powD : ℝ)) -
          (((powHi q (q + 2 - t) : ℝ) * ((t : ℝ) - 2) *
              (2 * ((q : ℝ) - 1) * (powHi q q : ℝ) - (4 * (q : ℝ) - 1 - (t : ℝ)) * (powD : ℝ)) *
              (powLo q (t - 2) : ℝ) -
            4 * (q : ℝ) * (q : ℝ) * (powD : ℝ) * (powD : ℝ) * ((powLo q (t - 2) : ℝ) - (powD : ℝ))) *
              (powLo q t : ℝ) * 1000)) /
          (2 * (q : ℝ) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) *
            (powLo q (t - 2) : ℝ) * (powLo q t : ℝ) * 1000) := by
        dsimp [lam]; field_simp [hqpos.ne', hq1pos.ne', hDpos.ne', hlmtlo_pos.ne', hltlo_pos.ne']; ring
      rw [hrew]; exact div_nonneg (by linarith only [hR]) hden_pos.le
    have hmon : ((Ep : ℝ) / 1000) * (1 - (powD : ℝ) / (powLo q t : ℝ)) ≤
        ((Ep : ℝ) / 1000) * (1 - (lam ^ t)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith only [hinv_lt]) hEp0
    exact (hEw_ub.trans hstep).trans hmon
  · -- `hEw_lo`
    intro _ t ht3 htq
    have hmem : t - 3 ∈ List.range (q - 2) := List.mem_range.mpr (by omega)
    have htall := List.all_eq_true.mp hokT (t - 3) hmem
    simp only [show t - 3 + 3 = t by omega, Bool.and_eq_true] at htall
    have hDlt := of_decide_eq_true htall.1.1.1
    have hEnn := of_decide_eq_true htall.1.1.2
    have hZ := of_decide_eq_true htall.2
    have hltlo_gt : (powD : ℝ) < (powLo q t : ℝ) := by exact_mod_cast hDlt
    have hlmthi_pos : (0 : ℝ) < (powHi q (t - 2) : ℝ) := hpowHi_pos (t - 2)
    have hltlo_pos : (0 : ℝ) < (powLo q t : ℝ) := by linarith only [hDpos, hltlo_gt]
    have ht2_pos : (0 : ℝ) < (t : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
      linarith
    have hEnnR : (4 * (q : ℝ) - 1 - (t : ℝ)) * (powD : ℝ) ≤ 2 * ((q : ℝ) - 1) * (powLo q q : ℝ) := by
      have hc : (((4 * (q : ℤ) - 1 - (t : ℤ)) * (powD : ℤ) : ℤ) : ℝ) ≤
          ((2 * ((q : ℤ) - 1) * (powLo q q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hEnn
      push_cast at hc; exact hc
    have hR : -(Em : ℝ) * (2 * (q : ℝ) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) * (powHi q (t - 2) : ℝ)) *
          ((powLo q t : ℝ) - (powD : ℝ)) ≤
        (((powLo q (q + 2 - t) : ℝ) * ((t : ℝ) - 2) *
            (2 * ((q : ℝ) - 1) * (powLo q q : ℝ) - (4 * (q : ℝ) - 1 - (t : ℝ)) * (powD : ℝ)) *
            (powHi q (t - 2) : ℝ) -
          4 * (q : ℝ) * (q : ℝ) * (powD : ℝ) * (powD : ℝ) * ((powHi q (t - 2) : ℝ) - (powD : ℝ))) *
            (powLo q t : ℝ) * 1000) := by
      have hc : ((-Em * (2 * (q : ℤ) * ((q : ℤ) - 1) * (powD : ℤ) * (powD : ℤ) * (powHi q (t - 2) : ℤ)) *
            ((powLo q t : ℤ) - (powD : ℤ)) : ℤ) : ℝ) ≤
          ((((powLo q (q + 2 - t) : ℤ) * ((t : ℤ) - 2) *
              (2 * ((q : ℤ) - 1) * (powLo q q : ℤ) - (4 * (q : ℤ) - 1 - (t : ℤ)) * (powD : ℤ)) *
              (powHi q (t - 2) : ℤ) -
            4 * (q : ℤ) * (q : ℤ) * (powD : ℤ) * (powD : ℤ) * ((powHi q (t - 2) : ℤ) - (powD : ℤ))) *
              (powLo q t : ℤ) * scaleM : ℤ) : ℝ) := by exact_mod_cast hZ
      push_cast [scaleM] at hc; exact hc
    have hrem := (powLo_le_pow_le_powHi hq (q + 2 - t)).1
    have hlmt := (powLo_le_pow_le_powHi hq (t - 2)).2
    have hlt := (powLo_le_pow_le_powHi hq t).1
    have hinv_lmt : (powD : ℝ) / (powHi q (t - 2) : ℝ) ≤ (lam ^ (t - 2))⁻¹ := by
      rw [← inv_div]; exact inv_anti₀ (pow_pos (by linarith only [hlam_gt1]) _) hlmt
    have hinv_lt : (lam ^ t)⁻¹ ≤ (powD : ℝ) / (powLo q t : ℝ) := by
      rw [← inv_div]; exact inv_anti₀ (div_pos hltlo_pos hDpos) hlt
    have hinner_nn : 0 ≤ (powLo q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1)) := by
      have h1 : (powLo q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1)) =
          (2 * ((q : ℝ) - 1) * (powLo q q : ℝ) - (4 * (q : ℝ) - 1 - (t : ℝ)) * (powD : ℝ)) /
            (2 * ((q : ℝ) - 1) * (powD : ℝ)) := by
        dsimp [lam]; field_simp [hq1pos.ne', hDpos.ne']; ring
      rw [h1]; exact div_nonneg (by linarith only [hEnnR]) (by positivity)
    have hEw_lb : ((powLo q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) *
        ((powLo q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
        2 * lam * (1 - (powD : ℝ) / (powHi q (t - 2) : ℝ)) ≤ Ew1 q t := by
      dsimp only [Ew1]
      rw [ite_eq_right (by omega : ¬(t ≤ 2))]
      change _ ≤ (lam ^ (q + 2 - t) / (q : ℝ)) * ((t : ℝ) - 2) *
          (L - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
        2 * lam * (1 - (lam ^ (t - 2))⁻¹)
      have h1 : ((powLo q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) ≤
          (lam ^ (q + 2 - t) / (q : ℝ)) * ((t : ℝ) - 2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrem hqpos.le) ht2_pos.le
      have h2 : ((powLo q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) *
            ((powLo q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) ≤
          (lam ^ (q + 2 - t) / (q : ℝ)) * ((t : ℝ) - 2) *
            (L - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) :=
        mul_le_mul h1 (by linarith only [hL_lo]) hinner_nn (by positivity)
      have h3 : 2 * lam * (1 - (lam ^ (t - 2))⁻¹) ≤ 2 * lam * (1 - (powD : ℝ) / (powHi q (t - 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hinv_lmt]) (by linarith only [hlam_gt1])
      linarith only [h2, h3]
    have hstep : -((Em : ℝ) / 1000) * (1 - (powD : ℝ) / (powLo q t : ℝ)) ≤
        ((powLo q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) *
        ((powLo q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
        2 * lam * (1 - (powD : ℝ) / (powHi q (t - 2) : ℝ)) := by
      have hden_pos : (0 : ℝ) < 2 * (q : ℝ) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) *
          (powHi q (t - 2) : ℝ) * (powLo q t : ℝ) * 1000 := by positivity
      rw [← sub_nonneg]
      have hrew : (((powLo q (q + 2 - t) : ℝ) / (powD : ℝ) / (q : ℝ)) * ((t : ℝ) - 2) *
            ((powLo q q : ℝ) / (powD : ℝ) - lam - (2 * (q : ℝ) - 1 - (t : ℝ)) / (2 * ((q : ℝ) - 1))) -
            2 * lam * (1 - (powD : ℝ) / (powHi q (t - 2) : ℝ))) -
          (-((Em : ℝ) / 1000) * (1 - (powD : ℝ) / (powLo q t : ℝ))) =
        ((((powLo q (q + 2 - t) : ℝ) * ((t : ℝ) - 2) *
              (2 * ((q : ℝ) - 1) * (powLo q q : ℝ) - (4 * (q : ℝ) - 1 - (t : ℝ)) * (powD : ℝ)) *
              (powHi q (t - 2) : ℝ) -
            4 * (q : ℝ) * (q : ℝ) * (powD : ℝ) * (powD : ℝ) * ((powHi q (t - 2) : ℝ) - (powD : ℝ))) *
              (powLo q t : ℝ) * 1000) -
          (-(Em : ℝ) * (2 * (q : ℝ) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) * (powHi q (t - 2) : ℝ)) *
            ((powLo q t : ℝ) - (powD : ℝ)))) /
          (2 * (q : ℝ) * ((q : ℝ) - 1) * (powD : ℝ) * (powD : ℝ) *
            (powHi q (t - 2) : ℝ) * (powLo q t : ℝ) * 1000) := by
        dsimp [lam]; field_simp [hqpos.ne', hq1pos.ne', hDpos.ne', hlmthi_pos.ne', hltlo_pos.ne']; ring
      rw [hrew]; exact div_nonneg (by linarith only [hR]) hden_pos.le
    have hmon : -((Em : ℝ) / 1000) * (1 - (lam ^ t)⁻¹) ≤
        -((Em : ℝ) / 1000) * (1 - (powD : ℝ) / (powLo q t : ℝ)) := by
      nlinarith only [hEm0, hinv_lt]
    exact (hmon.trans hstep).trans hEw_lb

private theorem checkBand_3_5 :
    (List.range 3).all (fun i => checkQBand (i + 3) 95 55 46 1 643 0 248) = true := by decide

private theorem checkBand_6_15 :
    (List.range 10).all (fun i => checkQBand (i + 6) 59 56 36 52 695 (-206) 68) = true := by decide

private theorem checkBand_16_22 :
    (List.range 7).all (fun i => checkQBand (i + 16) 42 56 36 72 714 (-264) (-4)) = true := by decide

private theorem checkBand_23_29 :
    (List.range 7).all (fun i => checkQBand (i + 23) 42 56 36 72 714 (-264) (-4)) = true := by decide

private theorem checkBand_30_36 :
    (List.range 7).all (fun i => checkQBand (i + 30) 42 56 36 72 714 (-264) (-4)) = true := by decide

private theorem checkBand_37_43 :
    (List.range 7).all (fun i => checkQBand (i + 37) 42 56 36 72 714 (-264) (-4)) = true := by decide

set_option maxRecDepth 2048 in
private theorem checkBand_44_50 :
    (List.range 7).all (fun i => checkQBand (i + 44) 42 56 36 72 714 (-264) (-4)) = true := by decide

/-- **All-`3 ≤ q ≤ 50`, All-`3 ≤ r` Sign Law** via 3 zero-table multiplication-only `decide` bands! -/
theorem signLaw_r_ge_3_small_q {q r : ℕ} (hq3 : 3 ≤ q) (hq50 : q ≤ 50) (hr : 3 ≤ r) :
    SignLaw q (q * r + 1) := by
  by_cases h5 : q ≤ 5
  · have hchk := List.all_eq_true.mp checkBand_3_5 (q - 3) (List.mem_range.mpr (by omega))
    rw [show q - 3 + 3 = q by omega] at hchk
    exact signLaw_of_checkQBand hq3 hr 95 55 46 1 643 0 248
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
  · by_cases h15 : q ≤ 15
    · have hchk := List.all_eq_true.mp checkBand_6_15 (q - 6) (List.mem_range.mpr (by omega))
      rw [show q - 6 + 6 = q by omega] at hchk
      exact signLaw_of_checkQBand hq3 hr 59 56 36 52 695 (-206) 68
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
    · have hchk : checkQBand q 42 56 36 72 714 (-264) (-4) = true := by
        by_cases h22 : q ≤ 22
        · have h := List.all_eq_true.mp checkBand_16_22 (q - 16) (List.mem_range.mpr (by omega))
          rwa [show q - 16 + 16 = q by omega] at h
        · by_cases h29 : q ≤ 29
          · have h := List.all_eq_true.mp checkBand_23_29 (q - 23) (List.mem_range.mpr (by omega))
            rwa [show q - 23 + 23 = q by omega] at h
          · by_cases h36 : q ≤ 36
            · have h := List.all_eq_true.mp checkBand_30_36 (q - 30) (List.mem_range.mpr (by omega))
              rwa [show q - 30 + 30 = q by omega] at h
            · by_cases h43 : q ≤ 43
              · have h := List.all_eq_true.mp checkBand_37_43 (q - 37) (List.mem_range.mpr (by omega))
                rwa [show q - 37 + 37 = q by omega] at h
              · have h := List.all_eq_true.mp checkBand_44_50 (q - 44) (List.mem_range.mpr (by omega))
                rwa [show q - 44 + 44 = q by omega] at h
      exact signLaw_of_checkQBand hq3 hr 42 56 36 72 714 (-264) (-4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk

/-! ### Section 5: Master All-`3 ≤ q` Interval Sign Law & Capstone `SingleArcNeighbourWitness` Lifts -/

/-- **MASTER THEOREM (`sign_all_q`)**:
`SingleArcNeighbourWitness.SignLaw q (q * r + 1)` holds unconditionally for **ALL `3 ≤ q`**
and **ALL `0 < r`**! -/
theorem sign_all_q {q r : ℕ} (hq : 3 ≤ q) (hr : 0 < r) :
    SignLaw q (q * r + 1) := by
  by_cases hr1 : r = 1
  · subst hr1; exact signLaw_r1 (by omega)
  · by_cases hr2 : r = 2
    · subst hr2; exact signLaw_r2 hq
    · have hr3 : 3 ≤ r := by omega
      by_cases hq50 : q ≤ 50
      · exact signLaw_r_ge_3_small_q hq hq50 hr3
      · exact signLaw_r_ge_3_large_q (by omega) hr3

/-- All-`3 ≤ q` lift of `SingleArcNeighbourWitness.interval_witness` (previously restricted to `q = 3`!). -/
theorem interval_witness_all_q {V : Finset ℕ} (E : CH.Digraph) {q r : ℕ}
    (hq : 3 ≤ q) (hr : 0 < r)
    (e : ZMod (q * r + 1) ≃ V) (table : IntervalTable E q r e) (a b : V) (off : E a b = false)
    (u : ℝ) (up : 0 < u) :
    ∃ v k : V, E a v = true ∧ E k b = true ∧
      SharedArcFlatResponse.test (WeightedSD.realMatrix q E V)⁻¹ (fun _ => u) (fun _ => u) q a b v k < 0 :=
  witness_of_sign E (by omega) hr (sign_all_q hq hr) e table a b off u up

/-- All-`3 ≤ q` lift of `SingleArcNeighbourWitness.progress` (unlocks `hIntervalNeighbourExit`
in `Capstone.lean` for ALL `3 ≤ q`!). -/
theorem progress_all_q {q n : ℕ} (X : ShortestCycleWeights.Model q n) (hq : 3 ≤ q)
    (F : MarkedCyclePeeling.Family) (B : Finset ℕ)
    (H : Matrix X.V X.V ℝ) (p : ℕ → ℚ) (c : ℚ) {r : ℕ} (hr : 0 < r)
    (e : ZMod (q * r + 1) ≃ X.V) (table : IntervalTable (FirstPacketBarrier.graph X.D F) q r e)
    (f : SharedArcFlatCut.Missing X F) : SharedArcPivotGate.ProgressAt X F B H p c :=
  progress_of_sign X (by omega) F B H p c hr (sign_all_q hq hr) e table f

/-- All-`3 ≤ q` lift of `SingleArcNeighbourWitness.excluded` (unlocks `hTriangleIntervalExcluded`
in `Capstone.lean` for ALL `3 ≤ q`, excluding EVERY interval arc table at ANY `3 ≤ q`!). -/
theorem excluded_all_q {q n : ℕ} (X : ShortestCycleWeights.Model q n) (hq : 3 ≤ q)
    {F : MarkedCyclePeeling.Family} {B : Finset ℕ}
    (step : SharedArcBarrier.Boundary X F B)
    (good : WeightedSD.SmallRow q (FirstPacketBarrier.graph X.D F) X.V)
    (stop : ∀ M, SharedArcBarrier.Boundary X F M →
      ¬WeightedSD.SmallRow q (FirstPacketBarrier.graph X.D (insert M F)) X.V)
    {H : Matrix X.V X.V ℝ} {p : ℕ → ℚ} {c : ℚ}
    (blocked : ¬SharedArcPivotGate.ProgressAt X F B H p c)
    {r : ℕ} (hr : 0 < r) (e : ZMod (q * r + 1) ≃ X.V) :
    ¬IntervalTable (FirstPacketBarrier.graph X.D F) q r e := by
  classical
  intro table
  obtain ⟨_, _, a, aa, b, bb, _, off, _, edge, _⟩ :=
    SharedArcAffordablePaths.boundary_turn X (by omega) step good stop
  have cycle : ShenCycleSuccessor.Cycle X.D X.V q B := (mem_filter.mp step.1).2
  exact blocked (progress_all_q X hq F B H p c hr e table ⟨(⟨a, cycle.sub aa⟩, ⟨b, cycle.sub bb⟩), edge, off⟩)

/-! ### Axiom Audits -/

#print axioms signLaw_r1
#print axioms signLaw_r2
#print axioms signLaw_r_ge_3_large_q
#print axioms signLaw_r_ge_3_small_q
#print axioms sign_all_q
#print axioms interval_witness_all_q
#print axioms progress_all_q
#print axioms excluded_all_q

end LeanCH.BR.Closure.AllQIntervalSignLaw
