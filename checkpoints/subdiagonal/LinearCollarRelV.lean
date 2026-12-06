import checkpoints.subdiagonal.CollarRelV

/-!
# Subdiagonal Linear Collar Floor (`checkpoints/subdiagonal/LinearCollarRelV.lean`)

Proves **Theorem 2** — the sharp subdiagonal linear collar floor `|puncture(u, j)| ≥ (r - 1) * j + 1`
(`1 ≤ j ≤ q - q / 2`) for `q`-free `r`-out-regular digraphs strictly below the diagonal (`q + 2 ≤ r ≤ 2 * q`):

1. **`pLin_abel_rhs`:** Exact closed-form Abel residual for `pLin r s = (r - 1) * s + 1` (`s ≥ 1`),
   showing the `-2 * (r - 1) * k` linear collar gain.
2. **`pLin_safe` & `billSubdiag_pLin_le`:** Unconditional safety `(N.card - 1) / q ≤ e + 1` and
   exact `|N| ≤ 4 * q` peeling shift bound for all `q + 2 ≤ r ≤ 2 * q`.
3. **`subdiag_lin_collar_step_of_params`:** Reusable 1-piece parameterized step lemma.
4. **`subdiag_lin_collar_floor_q2_ge_232`:** Symbolic closure of `r = q + 2` for ALL `232 ≤ q`.
5. **`subdiag_lin_collar_floor_450`:** Symbolic closure of the entire subdiagonal wedge
   `q + 2 ≤ r ≤ 2 * q ∧ 450 * r ^ 2 < q ^ 3` (reaching all the way to `r = 2 * q`!).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Linear Collar Floor `pLin`, Exact Convolution & Abel Residual -/

/-- Sharp subdiagonal linear collar floor `pLin r s = (r - 1) * s + 1` for `s ≥ 1` (`0` at `s = 0`). -/
def pLin (r s : ℕ) : ℕ := if s = 0 then 0 else (r - 1) * s + 1

theorem pLin_zero (r : ℕ) : pLin r 0 = 0 := rfl

theorem pLin_one {r : ℕ} (hr1 : 1 ≤ r) : pLin r 1 = r := by
  unfold pLin; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one]; omega

theorem pLin_two {r : ℕ} (hr1 : 1 ≤ r) : pLin r 2 = 2 * r - 1 := by
  unfold pLin; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]; omega

theorem pLin_succ {r s : ℕ} (hs : 1 ≤ s) : pLin r (s + 1) = pLin r s + (r - 1) := by
  unfold pLin
  have h1 : s ≠ 0 := by omega
  have h2 : s + 1 ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [Nat.mul_succ]; omega

theorem pLin_mono (r : ℕ) : ∀ s, pLin r s ≤ pLin r (s + 1) := by
  intro s
  cases s with
  | zero => simp [pLin]
  | succ s => rw [pLin_succ (s := s + 1) (by omega)]; exact Nat.le_add_right _ _

theorem pLin_diff_ge {r j : ℕ} (hr1 : 1 ≤ r) (hj : 1 ≤ j) :
    ((r - 1 : ℕ) : ℤ) ≤ (pLin r j : ℤ) - (pLin r (j - 1) : ℤ) := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, pLin_zero, pLin_one hr1, Nat.cast_zero, sub_zero]
      exact_mod_cast (show r - 1 ≤ r by omega)
    | succ j =>
      simp only [Nat.add_sub_cancel]
      rw [pLin_succ (by omega : 1 ≤ j + 1)]
      push_cast; linarith

private theorem sum_Icc_diff' (P : ℕ → ℕ) (hP0 : P 0 = 0) :
    ∀ m, ∑ i ∈ Icc 1 m, ((P i : ℤ) - (P (i - 1) : ℤ)) = (P m : ℤ) := by
  intro m
  induction m with
  | zero => simp [hP0]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    simp only [Nat.add_sub_cancel]; ring

private theorem pLin_conv_closed {r : ℕ} (hr1 : 1 ≤ r) :
    ∀ k, 1 ≤ k →
      2 * (∑ j ∈ Icc 1 k,
        ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * (pLin r (k - j + 1) : ℤ)) =
        ((r - 1 : ℕ) : ℤ) ^ 2 * (k : ℤ) * ((k : ℤ) + 1) +
          4 * ((r - 1 : ℕ) : ℤ) * (k : ℤ) + 2 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.zero_add, Icc_self, sum_singleton, Nat.sub_self, pLin_zero, pLin_one hr1]
    have hrZ : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub hr1
    rw [hrZ]; push_cast; ring
  | succ m ih =>
    have ih' := ih (by omega)
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
    have hshift : ∑ j ∈ Icc 1 (m + 1),
        ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * (pLin r (m + 1 + 1 - j + 1) : ℤ) =
        (∑ j ∈ Icc 1 (m + 1),
          ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * (pLin r (m + 1 - j + 1) : ℤ)) +
        ((r - 1 : ℕ) : ℤ) * (pLin r (m + 1) : ℤ) := by
      rw [← sum_Icc_diff' (pLin r) (pLin_zero r) (m + 1), mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hjk := (mem_Icc.mp hj).2
      have heq : m + 1 + 1 - j + 1 = (m + 1 - j + 1) + 1 := by omega
      rw [heq, pLin_succ (by omega : 1 ≤ m + 1 - j + 1)]; push_cast; ring
    rw [hshift]
    have h1 : m + 1 + 1 - (m + 1 + 1) + 1 = 1 := by omega
    have h2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h1, h2, pLin_one hr1, pLin_succ (by omega : 1 ≤ m + 1)]
    have hp : (pLin r (m + 1) : ℤ) = ((r - 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) + 1 := by
      unfold pLin; simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring
    have hrZ : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub hr1
    push_cast [hp, hrZ] at ih' ⊢
    linarith only [ih']

/-- Exact `pLin` Abel residual identity:
`U * (U - 1) - S_0 = rp * k * (rp - 3 + 2 * e) + x * (x - 1) + 2 * (nCard - r) * x + 2 * rp + 2 * e - 2`. -/
theorem pLin_abel_rhs {r k e x nCard : ℕ} (hr1 : 1 ≤ r) (hk1 : 1 ≤ k)
    (hNx : nCard + x = (r - 1) + e) :
    let rp : ℤ := ((r - 1 : ℕ) : ℤ)
    let U : ℤ := (pLin r k : ℤ) + (x : ℤ)
    let S0 : ℤ :=
      (∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) *
        (2 * ((pLin r (k - j + 1) : ℤ) - (nCard : ℤ)))) +
      (x : ℤ) * (2 * ((pLin r 1 : ℤ) - (nCard : ℤ)))
    U * (U - 1) - S0 =
      rp * (k : ℤ) * (rp - 3 + 2 * (e : ℤ)) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((nCard : ℤ) - (r : ℤ)) * (x : ℤ) + 2 * rp + 2 * (e : ℤ) - 2 := by
  intro rp U S0
  have hS0_split : S0 =
      2 * (∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * (pLin r (k - j + 1) : ℤ)) -
      2 * (pLin r k : ℤ) * (nCard : ℤ) + 2 * (x : ℤ) * ((r : ℤ) - (nCard : ℤ)) := by
    dsimp only [S0]
    have h1 : ∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) *
        (2 * ((pLin r (k - j + 1) : ℤ) - (nCard : ℤ))) =
        2 * (∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * (pLin r (k - j + 1) : ℤ)) -
        2 * (nCard : ℤ) * (∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ))) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [h1, sum_Icc_diff' (pLin r) (pLin_zero r) k, pLin_one hr1]; ring
  have hconv := pLin_conv_closed hr1 k hk1
  have hp : (pLin r k : ℤ) = rp * (k : ℤ) + 1 := by
    unfold pLin; have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]; dsimp only [rp]; push_cast; ring
  have hrZ : (r : ℤ) = rp + 1 := by
    dsimp only [rp]; rw [Nat.cast_sub hr1]; ring
  have hNxZ : (nCard : ℤ) = rp + (e : ℤ) - (x : ℤ) := by
    have : (nCard : ℤ) + (x : ℤ) = ((r - 1 : ℕ) : ℤ) + (e : ℤ) := by exact_mod_cast hNx
    dsimp only [rp]; linarith only [this]
  dsimp only [U]
  rw [hS0_split, hconv, hp, hrZ, hNxZ]
  dsimp only [rp]; ring

/-! ### 2. Unconditional Safety & Exact Peeling Shift Bound for `q + 2 ≤ r ≤ 2 * q` -/

/-- Worst-case peeling cost `peelCap q (2 * (r - 1) - 1)` for `r ≤ 2 * q` (bounded by `3 * (r - 1)`). -/
def peelHiLin (q r : ℕ) : ℕ :=
  (2 * (r - 1) - 1 - q) + (2 * (r - 1) - 1 - 2 * q) + (2 * (r - 1) - 1 - 3 * q)

theorem peelHiLin_le_three_rp {q r : ℕ} (hqr : q + 2 ≤ r) (hr2q : r ≤ 2 * q) :
    peelHiLin q r ≤ 3 * (r - 1) := by
  unfold peelHiLin; omega

/-- Unconditional safety `(nCard - 1) / q ≤ e + 1` for EVERY `q + 2 ≤ r ≤ 2 * q` and `e < r - 1`! -/
theorem pLin_safe {q r e nCard x : ℕ} (hq1 : 1 ≤ q) (hr2q : r ≤ 2 * q)
    (he : e < r - 1) (hNx : nCard + x = (r - 1) + e) :
    (nCard - 1) / q ≤ e + 1 := by
  by_cases he0 : e = 0
  · have hlt : nCard - 1 < 2 * q := by omega
    have : (nCard - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  · by_cases he1 : e = 1
    · have hlt : nCard - 1 < 2 * q := by omega
      have : (nCard - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    · have hlt : nCard - 1 < 4 * q := by omega
      have : (nCard - 1) / q < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega

/-- Exact `billSubdiag` shift bound for `pLin` across ALL `q + 2 ≤ r ≤ 2 * q`! -/
theorem billSubdiag_pLin_le {q r d eLo e nCard x : ℕ}
    (hqr : q + 2 ≤ r) (hr2q : r ≤ 2 * q) (d2 : 2 ≤ d) (dq : d ≤ q)
    (heLo : eLo ≤ e) (he : e < r - 1) (hNx : nCard + x = (r - 1) + e) (hn1 : 1 ≤ nCard) :
    let rp := r - 1
    let bEx := (rp - q) + (rp + d - 2 * q)
    (billSubdiag q r (e + 1) nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤
      ((max (d * d - eLo * eLo + bEx) (d + rp + peelHiLin q r) : ℕ) : ℤ) := by
  intro rp bEx
  have hmaxR : ((d + rp + peelHiLin q r : ℕ) : ℤ) ≤
      ((max (d * d - eLo * eLo + bEx) (d + rp + peelHiLin q r) : ℕ) : ℤ) := by
    exact_mod_cast le_max_right (d * d - eLo * eLo + bEx) (d + rp + peelHiLin q r)
  have hmaxL : ((d * d - eLo * eLo + bEx : ℕ) : ℤ) ≤
      ((max (d * d - eLo * eLo + bEx) (d + rp + peelHiLin q r) : ℕ) : ℤ) := by
    exact_mod_cast le_max_left (d * d - eLo * eLo + bEx) (d + rp + peelHiLin q r)
  have heLo_sq : eLo * eLo ≤ e * e := Nat.mul_le_mul heLo heLo
  have hN_le : nCard ≤ 2 * rp - 1 := by dsimp only [rp]; omega
  have hN4q : nCard ≤ 4 * q := by dsimp only [rp] at hN_le; omega
  have hpeel_hi : peelCap q nCard - peelCap q (nCard - max 1 (nCard + d - r)) ≤ peelHiLin q r := by
    have h1 := peelCap_le_of_le_four_q hN4q
    unfold peelHiLin; dsimp only [rp] at hN_le; omega
  unfold billSubdiag; dsimp only
  set h := max 1 (nCard + d - r)
  by_cases hhigh : d ≤ e + 2
  · have h0 : d - (e + 1 + 1) = 0 := by omega
    rw [h0, Nat.mul_zero, Nat.add_zero]
    have h1 : ((h + (peelCap q nCard - peelCap q (nCard - h)) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤
        ((d + rp + peelHiLin q r : ℕ) : ℤ) := by
      by_cases hsmall : nCard + d ≤ r
      · have hh : h = 1 := by dsimp only [h]; omega
        dsimp only [rp] at hpeel_hi ⊢; omega
      · have hh : h = nCard + d - r := by dsimp only [h]; omega
        dsimp only [rp] at hpeel_hi ⊢; omega
    linarith only [h1, hmaxR]
  · have hed : e + 2 < d := by omega
    by_cases hsmall : nCard + d ≤ r
    · have hh : h = 1 := by dsimp only [h]; omega
      rw [hh, one_mul]
      have h1 : ((1 + (d - (e + 1 + 1)) + (peelCap q nCard - peelCap q (nCard - 1)) : ℕ) : ℤ) +
          (x : ℤ) - (e : ℤ) ≤ ((d + rp + peelHiLin q r : ℕ) : ℤ) := by
        have hph : peelCap q nCard - peelCap q (nCard - 1) ≤ peelHiLin q r := by
          rw [← hh]; exact hpeel_hi
        dsimp only [rp] at hph ⊢; omega
      linarith only [h1, hmaxR]
    · have hh : h = nCard + d - r := by dsimp only [h]; omega
      have hhZ : (h : ℤ) = (d : ℤ) + (e : ℤ) - (x : ℤ) - 1 := by dsimp only [rp] at *; omega
      have hdeZ : ((d - (e + 1) : ℕ) : ℤ) = (d : ℤ) - (e : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hmul_eq : h + h * (d - (e + 1 + 1)) = h * (d - (e + 1)) := by
        have : 1 + (d - (e + 1 + 1)) = d - (e + 1) := by omega
        calc h + h * (d - (e + 1 + 1)) = h * (1 + (d - (e + 1 + 1))) := by ring
          _ = h * (d - (e + 1)) := by rw [this]
      have hsqZ : ((d * d - eLo * eLo : ℕ) : ℤ) = (d : ℤ) * d - (eLo : ℤ) * eLo := by
        have : eLo * eLo ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.cast_sub this]; push_cast; ring
      have hesqZ : (eLo : ℤ) * eLo ≤ (e : ℤ) * e := by exact_mod_cast heLo_sq
      have hprod : ((h * (d - (e + 1)) : ℕ) : ℤ) =
          ((d : ℤ) + (e : ℤ) - (x : ℤ) - 1) * ((d : ℤ) - (e : ℤ) - 1) := by
        rw [Nat.cast_mul, hhZ, hdeZ]
      have hN3q : nCard ≤ 3 * q := by dsimp only [rp] at *; omega
      have hpeel3q : peelCap q nCard ≤ (nCard - q) + (nCard - 2 * q) := by
        have h4 := peelCap_le_of_le_four_q (show nCard ≤ 4 * q by omega)
        have h3 : nCard - 3 * q = 0 := by omega
        omega
      by_cases hnq : nCard ≤ q
      · have hpeel0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by
          have := peelCap_le_of_le_two_q (show nCard ≤ 2 * q by omega); omega
        rw [hpeel0, Nat.add_zero, hmul_eq]
        have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ) - 2) :=
          mul_nonneg (Nat.cast_nonneg x) (by omega)
        have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ) - 1) * ((d : ℤ) - (e : ℤ) - 1) + (x : ℤ) - (e : ℤ) =
            (d : ℤ) * d - (e : ℤ) * e - 2 * (d : ℤ) + 1 - (e : ℤ) - (x : ℤ) * ((d : ℤ) - (e : ℤ) - 2) := by
          ring
        have hbEx0 : (0 : ℤ) ≤ (bEx : ℤ) := Nat.cast_nonneg _
        have hL : ((d * d - eLo * eLo + bEx : ℕ) : ℤ) = ((d * d - eLo * eLo : ℕ) : ℤ) + (bEx : ℤ) :=
          Nat.cast_add _ _
        linarith only [hprod, hxnon, hident, hsqZ, hesqZ, hbEx0, hL, hmaxL,
          show (2 : ℤ) ≤ (d : ℤ) by exact_mod_cast d2, show (0 : ℤ) ≤ (e : ℤ) from Nat.cast_nonneg e]
      · have hpeelZ : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤
            (bEx : ℤ) := by
          have : peelCap q nCard - peelCap q (nCard - h) ≤ (nCard - q) + (nCard - 2 * q) := by omega
          have hN_ub : nCard ≤ rp + d := by dsimp only [rp]; omega
          dsimp only [bEx, rp] at *; omega
        rw [hmul_eq, Nat.cast_add]
        have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) :=
          mul_nonneg (Nat.cast_nonneg x) (by omega)
        have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ) - 1) * ((d : ℤ) - (e : ℤ) - 1) =
            (d : ℤ) * d - (e : ℤ) * e - 2 * (d : ℤ) + 1 - (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) := by
          ring
        have hL : ((d * d - eLo * eLo + bEx : ℕ) : ℤ) = ((d * d - eLo * eLo : ℕ) : ℤ) + (bEx : ℤ) :=
          Nat.cast_add _ _
        linarith only [hprod, hxnon, hident, hsqZ, hesqZ, hpeelZ, hL, hmaxL,
          show (2 : ℤ) ≤ (d : ℤ) by exact_mod_cast d2]

/-! ### 3. Reusable 1-Piece Parameterized Step for `pLin` (`subdiag_lin_collar_step_of_params`) -/

/-- Universal 1-piece parameterized step for `pLin r`: closes level `k + 2` for ANY `(d, t, z)`
satisfying the two pure-`ℕ` moment inequalities! -/
theorem subdiag_lin_collar_step_of_params {D : CH.Digraph} {V : Finset ℕ} {u q r k e d t z : ℕ}
    (hqr : q + 2 ≤ r) (hr2q : r ≤ 2 * q) (hq2 : 2 ≤ q)
    (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = r)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLin r j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pLin r (k + 1) + e)
    (hd2 : 2 ≤ d) (hdq : d ≤ q) (hdk : d ≤ k + 2) (hda : d < q - k)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hz1 : 1 ≤ z) (hzk : z ≤ k)
    (hB_ge2 : 2 * (r - 1) ≤ d * (q - k - d) - ((r - 1 - q) + (r - 1 + d - 2 * q)) - 1)
    (hC_ge2 : 2 * (r - 1) ≤ d * (q - k) - d - (r - 1) - peelHiLin q r - 1)
    (hp1 : t * ((r - 1) * t * (t - 1)) + 2 * t * k * (r - 4) + 2 * k * k + 2 * t * 4 <
      2 * t * t * (d * (q - k - d) - ((r - 1 - q) + (r - 1 + d - 2 * q)) - 1))
    (hp2 : (r - 1) * z * (z - 1) + 2 * k * (3 * r - 8) + 8 <
      2 * z * (d * (q - k) - d - (r - 1) - peelHiLin q r - 1)) :
    pLin r (k + 2) ≤ (puncture D V u (k + 2)).card := by
  classical
  have hnxt := puncture_next_card D V u (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega] at hnxt
  by_contra! hfail
  set rp := r - 1
  have hrp_pos : 3 ≤ rp := by dsimp only [rp]; omega
  have hp_step1 : pLin r (k + 1) = pLin r k + rp := pLin_succ hk1
  have hp_step2 : pLin r (k + 2) = pLin r (k + 1) + rp := pLin_succ (by omega)
  have he : e < rp := by omega
  let loss := e + 1
  have hshort : (bfs D V u (k + 2)).card + loss < r := by dsimp only [loss, rp] at *; omega
  have hPge := low u hu k (by omega)
  let x := (puncture D V u k).card - pLin r k
  have hUcard : (puncture D V u k).card = pLin r k + x := by dsimp only [x]; omega
  have hNcard : (bfs D V u (k + 1)).card + x = rp + e := by
    have := puncture_next_card D V u k; omega
  have hP2_le : 2 * r - 1 ≤ pLin r (k + 1) := by
    have := Nat.rec (motive := fun n => pLin r 2 ≤ pLin r (2 + n)) le_rfl
      (fun n ih => ih.trans (pLin_mono r (2 + n))) (k - 1)
    rw [show 2 + (k - 1) = k + 1 by omega, pLin_two (by omega)] at this
    exact this
  have hNpos : 1 ≤ (bfs D V u (k + 1)).card :=
    layer_next_pos_subdiag (P := pLin r) (r := r) free hu hk1 (by omega)
      (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
  set N := bfs D V u (k + 1)
  have hN_le : N.card ≤ 2 * rp - 1 := by omega
  have hN4q : N.card ≤ 4 * q := by omega
  have hnq : N.card ≤ q * q := by
    have hq4 : 4 ≤ q := by omega
    nlinarith only [hN4q, hq4]
  have hsafe : (N.card - 1) / q ≤ loss := pLin_safe (by omega) hr2q he hNcard
  have hrel := closed_layer_relV_sum_subdiag (L := bfs D V u) (q := q) (r := r) (k := k)
    (b := k) (loss := loss) (P := pLin r) (ds := [d]) free (by omega) hk1 hk1 le_rfl (by omega)
    (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
    (fun v hv => (reg v hv).ge) (pLin_mono r) (fun v hv s hs => low v hv s (by omega))
    hshort hNpos hnq hsafe (by intro d' hd'; rw [List.mem_singleton.mp hd']; omega)
  have habel := abel_antitone_lower (L := bfs D V u) (P := pLin r)
    (g := gSubdiag q r k k N.card loss (pLin r) [d]) (k := k) (x := x)
    hk1 (pLin_zero r) (fun a _ b _ hne => bfs_disj a b hne)
    (fun j _ hjk => low u hu j (by omega)) hUcard
    (fun j _ hjk => gSubdiag_antitone_j (pLin_mono r) (by omega) (by omega))
  let g := gSubdiag q r k k N.card loss (pLin r) [d]
  let f : ℕ → ℤ := fun j => g j - 2 * ((pLin r (k - j + 1) : ℤ) - (N.card : ℤ))
  have hf_sum : (∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * f j) + (x : ℤ) * f k ≤
      (rp : ℤ) * k * ((rp : ℤ) - 3 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((N.card : ℤ) - (rp : ℤ)) * x + 2 * (rp : ℤ) + 2 * (e : ℤ) - 2 := by
    have hsplit : (∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * g j) + (x : ℤ) * g k =
        ((∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * f j) + (x : ℤ) * f k) +
        ((∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) *
          (2 * ((pLin r (k - j + 1) : ℤ) - (N.card : ℤ)))) +
          (x : ℤ) * (2 * ((pLin r 1 : ℤ) - (N.card : ℤ)))) := by
      have h1 : ∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * g j =
          (∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * f j) +
          ∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) *
            (2 * ((pLin r (k - j + 1) : ℤ) - (N.card : ℤ))) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => by dsimp only [f]; ring
      have h2 : g k = f k + 2 * ((pLin r 1 : ℤ) - (N.card : ℤ)) := by
        dsimp only [f]; rw [Nat.sub_self, Nat.zero_add]; ring
      rw [h1, h2]; ring
    have hrhs := pLin_abel_rhs (r := r) (k := k) (e := e) (x := x) (nCard := N.card)
      (by omega) hk1 hNcard
    dsimp only at hrhs hrel
    have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = (pLin r k : ℤ) + (x : ℤ) := by
      exact_mod_cast hUcard
    rw [hUZ] at hrel
    have hnr_le : 2 * ((N.card : ℤ) - (r : ℤ)) * (x : ℤ) ≤ 2 * ((N.card : ℤ) - (rp : ℤ)) * (x : ℤ) := by
      have hrp_lt : (rp : ℤ) ≤ (r : ℤ) := by dsimp only [rp]; omega
      have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
      nlinarith only [hrp_lt, hx0]
    linarith only [hrel, habel, hsplit, hrhs, hnr_le]
  -- Minorize `f j` by `lb j = max 0 (H - rp * (k - j))`!
  let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - (billSubdiag q r loss N.card d : ℤ) +
      ((N.card : ℤ) - (rp : ℤ)) - 1
  let lb : ℕ → ℤ := fun j => max 0 (H - (rp : ℤ) * ((k - j : ℕ) : ℤ))
  have hlb_le : ∀ j ∈ Icc 1 k, lb j ≤ f j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    set s := k - j with hs
    have hdm_eq : deltaMaxSubdiag q r k k N.card loss (pLin r) [d] j =
        dpMonoSubdiag q r d (q - k) (pLin r) s - billSubdiag q r loss N.card d := by
      simp [deltaMaxSubdiag, deltaSubdiag, ← hs]
    have hell_ge : ((pLin r (s + 1) : ℤ) - (N.card : ℤ)) ≤
        (ellSubdiag r k k N.card loss (pLin r) j : ℤ) := by
      unfold ellSubdiag; rw [← hs]
      have h1 : ¬ k ≤ s := by omega
      simp only [h1, ↓reduceIte]
      split_ifs
      · by_cases hle : N.card ≤ pLin r (s + 1)
        · rw [Nat.cast_sub hle]
        · omega
      · have hstep : pLin r (s + 1) ≤ pLin r (s + 2) + loss + 1 - r := by
          rw [pLin_succ (by omega : 1 ≤ s + 1)]; dsimp only [loss]; omega
        by_cases hle : N.card ≤ pLin r (s + 2) + loss + 1 - r
        · rw [Nat.cast_sub hle]; omega
        · omega
    have hf_expand : f j =
        (max (ellSubdiag r k k N.card loss (pLin r) j)
             (deltaMaxSubdiag q r k k N.card loss (pLin r) [d] j) : ℤ) +
        (ellSubdiag r k k N.card loss (pLin r) j : ℤ) -
        2 * ((pLin r (s + 1) : ℤ) - (N.card : ℤ)) := by
      dsimp only [f, g, gSubdiag]; rw [← hs, Nat.cast_add, Nat.cast_max]
    dsimp only [lb]; rw [← hs, hf_expand]
    apply max_le
    · have : (ellSubdiag r k k N.card loss (pLin r) j : ℤ) ≤
          max (ellSubdiag r k k N.card loss (pLin r) j : ℤ)
              (deltaMaxSubdiag q r k k N.card loss (pLin r) [d] j : ℤ) := le_max_left _ _
      linarith only [hell_ge, this]
    · have h1 : (deltaMaxSubdiag q r k k N.card loss (pLin r) [d] j : ℤ) ≤
          max (ellSubdiag r k k N.card loss (pLin r) j : ℤ)
              (deltaMaxSubdiag q r k k N.card loss (pLin r) [d] j : ℤ) := le_max_right _ _
      have hF_dm : (dpMonoSubdiag q r d (q - k) (pLin r) s : ℤ) -
          (billSubdiag q r loss N.card d : ℤ) ≤
          (deltaMaxSubdiag q r k k N.card loss (pLin r) [d] j : ℤ) := by
        rw [hdm_eq]
        by_cases hle : billSubdiag q r loss N.card d ≤ dpMonoSubdiag q r d (q - k) (pLin r) s
        · rw [Nat.cast_sub hle]
        · omega
      have hlin := dpMonoSubdiag_ge_linear (q := q) (r := r) (d := d) (a := q - k) (t := s)
        (P := pLin r) hd2 (by omega) (by omega) (pLin_zero r) (by rw [pLin_one (by omega)])
      have hlinZ : ((d * (q - k) : ℕ) : ℤ) ≤ (dpMonoSubdiag q r d (q - k) (pLin r) s : ℤ) := by
        rw [Nat.mul_comm] at hlin; exact_mod_cast hlin
      have hp_eq : (pLin r (s + 1) : ℤ) = (rp : ℤ) * (s : ℤ) + (rp : ℤ) + 1 := by
        unfold pLin; simp only [Nat.succ_ne_zero, ↓reduceIte]; dsimp only [rp]; push_cast; ring
      dsimp only [H]; linarith only [hell_ge, h1, hF_dm, hlinZ, hp_eq]
  -- Two cases for `H` from `billSubdiag_pLin_le`!
  have hbill := billSubdiag_pLin_le hqr hr2q hd2 hdq le_rfl he hNcard hNpos
  set bEx := (rp - q) + (rp + d - 2 * q)
  have hNxZ : (N.card : ℤ) - (rp : ℤ) = (e : ℤ) - (x : ℤ) := by
    have : (N.card : ℤ) + (x : ℤ) = (rp : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
    linarith only [this]
  have hH_ge : ((d * (q - k) : ℕ) : ℤ) -
      ((max (d * d - e * e + bEx) (d + rp + peelHiLin q r) : ℕ) : ℤ) - 1 ≤ H := by
    dsimp only [H, loss, bEx, rp] at hbill ⊢; linarith only [hbill, hNxZ]
  set Bnat := d * (q - k - d) - bEx - 1
  set Cnat := d * (q - k) - d - rp - peelHiLin q r - 1
  have hcasesH : (Bnat : ℤ) + (e : ℤ) ^ 2 ≤ H ∨ (Cnat : ℤ) ≤ H := by
    by_cases hm : d + rp + peelHiLin q r ≤ d * d - e * e + bEx
    · left
      rw [max_eq_left hm] at hH_ge
      have hB_pos : bEx + 1 ≤ d * (q - k - d) := by dsimp only [Bnat] at hB_ge2; omega
      have hBNZ : (Bnat : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) * d - (bEx : ℤ) - 1 := by
        have h1 : ((d * (q - k - d) : ℕ) : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) * d := by
          rw [Nat.cast_mul, Nat.cast_sub hda.le, Nat.cast_mul]; ring
        have h2 : (Bnat : ℤ) = ((d * (q - k - d) : ℕ) : ℤ) - (bEx : ℤ) - 1 := by
          dsimp only [Bnat]; omega
        linarith only [h1, h2]
      have hed : e ≤ d := by
        by_contra hgt
        have h0 : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
        dsimp only [bEx, rp] at hm; omega
      have hsq : e * e ≤ d * d := Nat.mul_le_mul hed hed
      have h1 : ((d * d - e * e + bEx : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e + (bEx : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_mul]
      nlinarith only [hH_ge, hBNZ, h1]
    · right
      rw [max_eq_right (by omega)] at hH_ge
      have hCNZ : (Cnat : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) - (rp : ℤ) - (peelHiLin q r : ℤ) - 1 := by
        dsimp only [Cnat] at hC_ge2 ⊢; omega
      push_cast at hH_ge hCNZ; linarith only [hH_ge, hCNZ]
  have hH_big : 2 * (rp : ℤ) ≤ H := by
    have hB2Z : 2 * (rp : ℤ) ≤ (Bnat : ℤ) := by exact_mod_cast hB_ge2
    have hC2Z : 2 * (rp : ℤ) ≤ (Cnat : ℤ) := by exact_mod_cast hC_ge2
    rcases hcasesH with h | h
    · linarith only [h, hB2Z, sq_nonneg (e : ℤ)]
    · linarith only [h, hC2Z]
  have hlb_nonneg : ∀ j ∈ Icc 1 k, (0 : ℤ) ≤ lb j := fun _ _ => le_max_left _ _
  have hS_le : (rp : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤
      ∑ j ∈ Icc 1 k, ((pLin r j : ℤ) - (pLin r (j - 1) : ℤ)) * f j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h1 := pLin_diff_ge (by omega : 1 ≤ r) (mem_Icc.mp hj).1
    have h2 := hlb_le j hj
    have h3 := hlb_nonneg j hj
    have hrp0 : (0 : ℤ) ≤ (rp : ℤ) := Nat.cast_nonneg _
    nlinarith only [h1, h2, h3, hrp0]
  have hfk_ge : H ≤ f k := by
    have h1 := hlb_le k (mem_Icc.mpr ⟨hk1, le_rfl⟩)
    dsimp only [lb] at h1
    rw [Nat.sub_self, Nat.cast_zero, mul_zero, sub_zero, max_eq_right (by linarith only [hH_big])] at h1
    exact h1
  have hx_end : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - (rp : ℤ)) * x ≤ (x : ℤ) * f k := by
    have hNx_ub : (x : ℤ) + 2 * ((N.card : ℤ) - (rp : ℤ)) ≤ 2 * (rp : ℤ) := by
      have : (e : ℤ) ≤ (rp : ℤ) := by exact_mod_cast he.le
      have : (N.card : ℤ) ≤ 2 * (rp : ℤ) := by exact_mod_cast (show N.card ≤ 2 * rp by omega)
      linarith only [hNxZ, ‹(e : ℤ) ≤ (rp : ℤ)›, ‹(N.card : ℤ) ≤ 2 * (rp : ℤ)›]
    have h4 : 0 ≤ (x : ℤ) * (f k - ((x : ℤ) - 1 + 2 * ((N.card : ℤ) - (rp : ℤ)))) :=
      mul_nonneg (Nat.cast_nonneg x) (by linarith only [hfk_ge, hH_big, hNx_ub])
    linarith only [h4]
  have hS_upper : (∑ j ∈ Icc 1 k, lb j) ≤ (k : ℤ) * ((rp : ℤ) - 3 + 2 * e) + 4 := by
    have htail_e : 2 * (rp : ℤ) + 2 * (e : ℤ) - 2 ≤ 4 * (rp : ℤ) := by
      have : (e : ℤ) ≤ (rp : ℤ) := by exact_mod_cast he.le
      linarith only [this]
    have hring : (rp : ℤ) * ((k : ℤ) * ((rp : ℤ) - 3 + 2 * e) + 4) =
        (rp : ℤ) * k * ((rp : ℤ) - 3 + 2 * e) + 4 * (rp : ℤ) := by ring
    have h1 : (rp : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤
        (rp : ℤ) * ((k : ℤ) * ((rp : ℤ) - 3 + 2 * e) + 4) := by
      rw [hring]; linarith only [hf_sum, hS_le, hx_end, htail_e]
    exact le_of_mul_le_mul_left h1 (by positivity)
  have htail_lb : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      2 * (m : ℤ) * H - (m : ℤ) * ((m : ℤ) - 1) * (rp : ℤ) ≤ 2 * (∑ j ∈ Icc 1 k, lb j) := by
    intro m hm1 hmk
    have h := last_layers_twoPiece (r := rp) (d := rp) (R := rp) (tcap := 0)
      (k := k) (t := m) (m1 := 1) H le_rfl le_rfl le_rfl hm1 hmk (by omega)
    have hpen : (twoPiecePenalty rp rp m 1 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * (rp : ℤ) := by
      unfold twoPiecePenalty
      push_cast [Nat.cast_sub hm1]; ring
    have heq : ∑ j ∈ Icc 1 k, rampBoost H rp rp 0 k j = ∑ j ∈ Icc 1 k, lb j := by
      refine sum_congr rfl fun j _ => ?_
      dsimp only [rampBoost, lb]; simp
    rw [hpen, heq] at h; exact h
  rcases hcasesH with hlow | hbig
  · have hlayers := htail_lb t ht1 htk
    have hp1Z : (t : ℤ) * ((rp : ℤ) * (t : ℤ) * ((t : ℤ) - 1)) +
        2 * (t : ℤ) * (k : ℤ) * ((rp : ℤ) - 3) + 2 * (k : ℤ) ^ 2 + 2 * (t : ℤ) * 4 <
        2 * (t : ℤ) ^ 2 * (Bnat : ℤ) := by
      have hcast : ((t * (rp * t * (t - 1)) + 2 * t * k * (r - 4) + 2 * k * k + 2 * t * 4 : ℕ) : ℤ) <
          ((2 * t * t * Bnat : ℕ) : ℤ) := Nat.cast_lt.mpr hp1
      have hr4 : ((r - 4 : ℕ) : ℤ) = (rp : ℤ) - 3 := by dsimp only [rp]; clear * - hqr hq2; omega
      push_cast [Nat.cast_sub ht1, hr4] at hcast
      linarith only [hcast]
    have hdebt := mul_le_mul_of_nonneg_left hS_upper (show (0 : ℤ) ≤ 2 * (t : ℤ) by positivity)
    have harea := mul_le_mul_of_nonneg_left hlayers (Nat.cast_nonneg t)
    have hup := mul_le_mul_of_nonneg_left hlow (show (0 : ℤ) ≤ 2 * (t : ℤ) ^ 2 by positivity)
    linarith only [hdebt, harea, hup, hp1Z, sq_nonneg ((t : ℤ) * (e : ℤ) - (k : ℤ))]
  · have hlayers := htail_lb z hz1 hzk
    have hp2Z : (rp : ℤ) * (z : ℤ) * ((z : ℤ) - 1) + 2 * (k : ℤ) * (3 * (rp : ℤ) - 5) + 8 <
        2 * (z : ℤ) * (Cnat : ℤ) := by
      have hcast : ((rp * z * (z - 1) + 2 * k * (3 * r - 8) + 8 : ℕ) : ℤ) <
          ((2 * z * Cnat : ℕ) : ℤ) := Nat.cast_lt.mpr hp2
      have hr8 : ((3 * r - 8 : ℕ) : ℤ) = 3 * (rp : ℤ) - 5 := by dsimp only [rp]; clear * - hqr hq2; omega
      push_cast [Nat.cast_sub hz1, hr8] at hcast
      linarith only [hcast]
    have hup := mul_le_mul_of_nonneg_left hbig (show (0 : ℤ) ≤ 2 * (z : ℤ) by positivity)
    have hecap : (k : ℤ) * ((rp : ℤ) - 3 + 2 * e) ≤ (k : ℤ) * (3 * (rp : ℤ) - 5) := by
      have h1 : (e : ℤ) ≤ (rp : ℤ) - 1 := by dsimp only [rp] at he ⊢; clear * - he; omega
      exact mul_le_mul_of_nonneg_left (by linarith only [h1]) (Nat.cast_nonneg k)
    linarith only [hS_upper, hlayers, hup, hecap, hp2Z]

/-! ### 4. Theorem 2A: Symbolic Closure of `r = q + 2` for ALL `232 ≤ q` -/

private theorem pLin_q2_moments_ge_232 {q : ℕ} (hq232 : 232 ≤ q) :
    let d := q / 4 + 1
    let rp := q + 1
    2 * rp ≤ d * (q / 2 + 2 - d) - 2 ∧
    2 * rp ≤ d * (q / 2 + 2) - d - 2 * q - 4 ∧
    16 * (rp * 16 * 15) + 2 * 16 * (q - q / 2 - 2) * (q - 2) +
        2 * (q - q / 2 - 2) * (q - q / 2 - 2) + 2 * 16 * 4 <
      2 * 16 * 16 * (d * (q / 2 + 2 - d) - 2) ∧
    rp * 29 * 28 + 2 * (q - q / 2 - 2) * (3 * q - 2) + 8 <
      2 * 29 * (d * (q / 2 + 2) - d - 2 * q - 4) := by
  intro d rp
  let v := q / 4 - 58
  have hcases : q = 4 * v + 232 ∨ q = 4 * v + 233 ∨ q = 4 * v + 234 ∨ q = 4 * v + 235 := by
    dsimp only [v]; omega
  rcases hcases with hq | hq | hq | hq
  all_goals
    have hd_eq : d = v + 59 := by dsimp only [d]; omega
    dsimp only [rp]; rw [hd_eq]
  · rw [show q / 2 + 2 = 2 * v + 118 by omega, show q - q / 2 - 2 = 2 * v + 114 by omega,
        show 2 * v + 118 - (v + 59) = v + 59 by omega, show q - 2 = 4 * v + 230 by omega,
        show 3 * q - 2 = 12 * v + 694 by omega, hq]
    have hsub1 : (v + 59) * (v + 59) - 2 = v * v + 118 * v + 3479 := by
      have : (v + 59) * (v + 59) = (v * v + 118 * v + 3479) + 2 := by ring
      omega
    have hsub2 : (v + 59) * (2 * v + 118) - (v + 59) - 2 * (4 * v + 232) - 4 = 2 * v * v + 227 * v + 6435 := by
      have : (v + 59) * (2 * v + 118) = (2 * v * v + 227 * v + 6435) + (v + 59) + 2 * (4 * v + 232) + 4 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  · rw [show q / 2 + 2 = 2 * v + 118 by omega, show q - q / 2 - 2 = 2 * v + 115 by omega,
        show 2 * v + 118 - (v + 59) = v + 59 by omega, show q - 2 = 4 * v + 231 by omega,
        show 3 * q - 2 = 12 * v + 697 by omega, hq]
    have hsub1 : (v + 59) * (v + 59) - 2 = v * v + 118 * v + 3479 := by
      have : (v + 59) * (v + 59) = (v * v + 118 * v + 3479) + 2 := by ring
      omega
    have hsub2 : (v + 59) * (2 * v + 118) - (v + 59) - 2 * (4 * v + 233) - 4 = 2 * v * v + 227 * v + 6433 := by
      have : (v + 59) * (2 * v + 118) = (2 * v * v + 227 * v + 6433) + (v + 59) + 2 * (4 * v + 233) + 4 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  · rw [show q / 2 + 2 = 2 * v + 119 by omega, show q - q / 2 - 2 = 2 * v + 115 by omega,
        show 2 * v + 119 - (v + 59) = v + 60 by omega, show q - 2 = 4 * v + 232 by omega,
        show 3 * q - 2 = 12 * v + 700 by omega, hq]
    have hsub1 : (v + 59) * (v + 60) - 2 = v * v + 119 * v + 3538 := by
      have : (v + 59) * (v + 60) = (v * v + 119 * v + 3538) + 2 := by ring
      omega
    have hsub2 : (v + 59) * (2 * v + 119) - (v + 59) - 2 * (4 * v + 234) - 4 = 2 * v * v + 228 * v + 6490 := by
      have : (v + 59) * (2 * v + 119) = (2 * v * v + 228 * v + 6490) + (v + 59) + 2 * (4 * v + 234) + 4 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  · rw [show q / 2 + 2 = 2 * v + 119 by omega, show q - q / 2 - 2 = 2 * v + 116 by omega,
        show 2 * v + 119 - (v + 59) = v + 60 by omega, show q - 2 = 4 * v + 233 by omega,
        show 3 * q - 2 = 12 * v + 703 by omega, hq]
    have hsub1 : (v + 59) * (v + 60) - 2 = v * v + 119 * v + 3538 := by
      have : (v + 59) * (v + 60) = (v * v + 119 * v + 3538) + 2 := by ring
      omega
    have hsub2 : (v + 59) * (2 * v + 119) - (v + 59) - 2 * (4 * v + 235) - 4 = 2 * v * v + 228 * v + 6488 := by
      have : (v + 59) * (2 * v + 119) = (2 * v * v + 228 * v + 6488) + (v + 59) + 2 * (4 * v + 235) + 4 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩

/-- Helper: low-depth step for `pLin r` at `dL = q / 2` whenever `pLin r k + lowCap ≤ q * (q / 2)`. -/
theorem low_depth_pLin_step {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (hqr : q + 2 ≤ r) (hr2q : r ≤ 2 * q) (hq12 : 12 ≤ q)
    (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = r)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLin r j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pLin r (k + 1) + e)
    (hcap : pLin r k + (q / 2) * (q / 2) + ((r - 1 - q) + (r - 1 + q / 2 - 2 * q)) ≤ q * (q / 2))
    (hcap2 : pLin r k + q / 2 + 2 * (r - 1) + peelHiLin q r ≤ q * (q / 2)) :
    pLin r (k + 2) ≤ (puncture D V u (k + 2)).card := by
  have hnxt := puncture_next_card D V u (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega] at hnxt
  by_contra! hfail
  set rp := r - 1
  have hp_step1 : pLin r (k + 1) = pLin r k + rp := pLin_succ hk1
  have hp_step2 : pLin r (k + 2) = pLin r (k + 1) + rp := pLin_succ (by omega)
  have he : e < rp := by omega
  have hPge := low u hu k (by omega)
  let x := (puncture D V u k).card - pLin r k
  have hUcard : (puncture D V u k).card = pLin r k + x := by dsimp only [x]; omega
  have hNcard : (bfs D V u (k + 1)).card + x = rp + e := by
    have := puncture_next_card D V u k; omega
  have hP2_le : 2 * r - 1 ≤ pLin r (k + 1) := by
    have := Nat.rec (motive := fun n => pLin r 2 ≤ pLin r (2 + n)) le_rfl
      (fun n ih => ih.trans (pLin_mono r (2 + n))) (k - 1)
    rw [show 2 + (k - 1) = k + 1 by omega, pLin_two (by omega)] at this
    exact this
  have hNpos : 1 ≤ (bfs D V u (k + 1)).card :=
    layer_next_pos_subdiag (P := pLin r) (r := r) free hu hk1 (by omega)
      (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
  have hN4q : (bfs D V u (k + 1)).card ≤ 4 * q := by omega
  have hnq : (bfs D V u (k + 1)).card ≤ q * q := by nlinarith only [hN4q, hq12]
  have hsafe : ((bfs D V u (k + 1)).card - 1) / q ≤ e + 1 :=
    pLin_safe (by omega) hr2q he hNcard
  set dL := q / 2
  have hshift := billSubdiag_pLin_le (d := dL) hqr hr2q (by dsimp only [dL]; omega)
    (by dsimp only [dL]; omega) le_rfl he hNcard hNpos
  set bEx := (rp - q) + (rp + dL - 2 * q)
  have hbill_le : x + billSubdiag q r (e + 1) (bfs D V u (k + 1)).card dL ≤
      max (dL * dL + bEx) (dL + 2 * rp + peelHiLin q r) := by
    dsimp only [bEx, rp] at hshift ⊢
    have hZ : ((x + billSubdiag q r (e + 1) (bfs D V u (k + 1)).card dL : ℕ) : ℤ) ≤
        ((max (dL * dL + ((r - 1 - q) + (r - 1 + dL - 2 * q)))
              (dL + 2 * (r - 1) + peelHiLin q r) : ℕ) : ℤ) := by
      by_cases hm : dL + (r - 1) + peelHiLin q r ≤ dL * dL - e * e + ((r - 1 - q) + (r - 1 + dL - 2 * q))
      · rw [max_eq_left hm] at hshift
        have hle_max : ((dL * dL + ((r - 1 - q) + (r - 1 + dL - 2 * q)) : ℕ) : ℤ) ≤
            ((max (dL * dL + ((r - 1 - q) + (r - 1 + dL - 2 * q)))
                  (dL + 2 * (r - 1) + peelHiLin q r) : ℕ) : ℤ) := by
          exact_mod_cast le_max_left (dL * dL + ((r - 1 - q) + (r - 1 + dL - 2 * q)))
            (dL + 2 * (r - 1) + peelHiLin q r)
        by_cases hed : e ≤ dL
        · have hesq : e ≤ e * e := by
            rcases Nat.eq_zero_or_pos e with rfl | hp
            · simp
            · exact Nat.le_mul_of_pos_left e hp
          have hsub : e * e ≤ dL * dL := Nat.mul_le_mul hed hed
          have h1 : ((dL * dL - e * e : ℕ) : ℤ) + (e : ℤ) ≤ ((dL * dL : ℕ) : ℤ) := by
            rw [Nat.cast_sub hsub]; have : (e : ℤ) ≤ ((e * e : ℕ) : ℤ) := by exact_mod_cast hesq
            linarith only [this]
          push_cast at hshift h1 hle_max ⊢; linarith only [hshift, h1, hle_max]
        · have h0 : dL * dL - e * e = 0 :=
            Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
          rw [h0, Nat.zero_add] at hshift
          have he_le : e ≤ dL * dL := by
            have hdL6 : 6 ≤ dL := by dsimp only [dL]; omega
            have hq_le : q ≤ 2 * dL + 1 := by dsimp only [dL]; omega
            have her : e < r := by dsimp only [rp] at he; omega
            nlinarith only [hdL6, hq_le, hr2q, her]
          have h1 : (e : ℤ) ≤ ((dL * dL : ℕ) : ℤ) := by exact_mod_cast he_le
          push_cast at hshift h1 hle_max ⊢; linarith only [hshift, h1, hle_max]
      · rw [max_eq_right (by omega)] at hshift
        have hle_max : ((dL + 2 * (r - 1) + peelHiLin q r : ℕ) : ℤ) ≤
            ((max (dL * dL + ((r - 1 - q) + (r - 1 + dL - 2 * q)))
                  (dL + 2 * (r - 1) + peelHiLin q r) : ℕ) : ℤ) := by
          exact_mod_cast le_max_right (dL * dL + ((r - 1 - q) + (r - 1 + dL - 2 * q)))
            (dL + 2 * (r - 1) + peelHiLin q r)
        have he_le : (e : ℤ) ≤ ((r - 1 : ℕ) : ℤ) := by exact_mod_cast he.le
        push_cast at hshift hle_max ⊢; linarith only [hshift, he_le, hle_max]
    exact_mod_cast hZ
  have hbud : (puncture D V u k).card + billSubdiag q r (e + 1) (bfs D V u (k + 1)).card dL ≤ q * dL := by
    rw [hUcard]
    rcases le_total (dL * dL + bEx) (dL + 2 * rp + peelHiLin q r) with hle | hle
    · rw [max_eq_right hle] at hbill_le; omega
    · rw [max_eq_left hle] at hbill_le; omega
  have hok := low_depth_subdiag_step free (by omega) hu (fun v hv => (reg v hv).ge)
    (by dsimp only [dL]; omega) (by dsimp only [dL]; omega) (by dsimp only [dL]; omega)
    (by omega) hNpos hnq hsafe hbud
  omega

/-- **Theorem 2A Symbolic Tail (`r = q + 2`, ALL `232 ≤ q`):**
In EVERY `q`-free `(q + 2)`-out-regular digraph (`232 ≤ q`) of arbitrary order,
`|puncture(u, j)| ≥ (q + 1) * j + 1` for every `u ∈ V` and every `1 ≤ j ≤ q - q / 2`! -/
theorem subdiag_lin_collar_floor_q2_ge_232 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq232 : 232 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2) :
    ∀ j, 1 ≤ j → j ≤ q - q / 2 → ∀ u ∈ V, (q + 1) * j + 1 ≤ (puncture D V u j).card := by
  have hgen : ∀ j ≤ q - q / 2, ∀ u ∈ V, pLin (q + 2) j ≤ (puncture D V u j).card := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj u hu
      by_cases hj2 : j ≤ 2
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · simp [pLin_zero, puncture_zero]
        · rw [pLin_one (by omega), puncture_card, Icc_self, sum_singleton,
              bfs_one_eq_outN free (by omega) hu, reg u hu]
        · have h1 : (bfs D V u 1).card = q + 2 := by
            rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
          have h2 := bfs_layer2_ge_subdiag free (by omega) (by omega) (by omega) hu reg
          rw [pLin_two (by omega), puncture_card, show Icc 1 2 = {1, 2} by decide,
              sum_pair (by decide : (1 : ℕ) ≠ 2)]
          omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        have low : ∀ v ∈ V, ∀ s, s < k + 2 → pLin (q + 2) s ≤ (puncture D V v s).card :=
          fun v hv s hs => ih s hs (by omega) v hv
        obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
        by_cases hlowk : k < q / 4
        · apply low_depth_pLin_step (by omega) (by omega) (by omega) free hu reg (by omega) hj low prev
          · have hk_ub : k ≤ q / 4 - 1 := by omega
            have hp_k : pLin (q + 2) k ≤ (q + 1) * (q / 4 - 1) + 1 := by
              unfold pLin; split_ifs; · omega
              rw [show q + 2 - 1 = q + 1 by omega]
              have := Nat.mul_le_mul_left (q + 1) hk_ub; omega
            have h1 : 4 * (q / 4) ≤ q := by omega
            have h2 : 2 * (q / 2) ≤ q := by omega
            have h3 : q ≤ 2 * (q / 2) + 1 := by omega
            have hq4 : 58 ≤ q / 4 := by omega
            have hsub : (q + 1) * (q / 4 - 1) + (q + 1) = (q + 1) * (q / 4) := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
            have hzero : q + 2 - 1 + q / 2 - 2 * q = 0 := by omega
            have hone : q + 2 - 1 - q = 1 := by omega
            rw [hzero, hone]
            nlinarith only [hp_k, h1, h2, h3, hq4, hq232, hsub]
          · have hk_ub : k ≤ q / 4 - 1 := by omega
            have hp_k : pLin (q + 2) k ≤ (q + 1) * (q / 4 - 1) + 1 := by
              unfold pLin; split_ifs; · omega
              rw [show q + 2 - 1 = q + 1 by omega]
              have := Nat.mul_le_mul_left (q + 1) hk_ub; omega
            have hpeel : peelHiLin q (q + 2) = q + 2 := by unfold peelHiLin; omega
            have h1 : 4 * (q / 4) ≤ q := by omega
            have h2 : 2 * (q / 2) ≤ q := by omega
            have h3 : q ≤ 2 * (q / 2) + 1 := by omega
            have hq4 : 58 ≤ q / 4 := by omega
            have hsub : (q + 1) * (q / 4 - 1) + (q + 1) = (q + 1) * (q / 4) := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
            rw [hpeel, show q + 2 - 1 = q + 1 by omega]
            nlinarith only [hp_k, h1, h2, h3, hq4, hq232, hsub]
        · obtain ⟨hB2, hC2, hp1, hp2⟩ := pLin_q2_moments_ge_232 hq232
          set d := q / 4 + 1
          have ha_lo : q / 2 + 2 ≤ q - k := by omega
          have hk_hi : k ≤ q - q / 2 - 2 := by omega
          have hpeel : peelHiLin q (q + 2) = q + 2 := by unfold peelHiLin; omega
          have hbEx : (q + 2 - 1 - q) + (q + 2 - 1 + d - 2 * q) = 1 := by dsimp only [d]; omega
          have hB_mono : d * (q / 2 + 2 - d) - 2 ≤ d * (q - k - d) - ((q + 2 - 1 - q) + (q + 2 - 1 + d - 2 * q)) - 1 := by
            rw [hbEx]; have := Nat.mul_le_mul_left d (show q / 2 + 2 - d ≤ q - k - d by omega); omega
          have hC_mono : d * (q / 2 + 2) - d - 2 * q - 4 ≤
              d * (q - k) - d - (q + 2 - 1) - peelHiLin q (q + 2) - 1 := by
            rw [hpeel]; have := Nat.mul_le_mul_left d ha_lo; omega
          apply subdiag_lin_collar_step_of_params (d := d) (t := 16) (z := 29)
            (by omega) (by omega) (by omega) free hu reg (by omega) hj low prev
            (by dsimp only [d]; omega) (by dsimp only [d]; omega) (by dsimp only [d]; omega)
            (by dsimp only [d]; omega) (by decide) (by omega) (by decide) (by omega)
            (hB2.trans hB_mono) (hC2.trans hC_mono)
          · have hm1 : 2 * 16 * k * (q + 2 - 4) ≤ 2 * 16 * (q - q / 2 - 2) * (q - 2) := by
              rw [show q + 2 - 4 = q - 2 by omega]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk_hi)
            have hm2 : 2 * k * k ≤ 2 * (q - q / 2 - 2) * (q - q / 2 - 2) := by
              rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk_hi hk_hi)
            have hm3 : 2 * 16 * 16 * (d * (q / 2 + 2 - d) - 2) ≤
                2 * 16 * 16 * (d * (q - k - d) - ((q + 2 - 1 - q) + (q + 2 - 1 + d - 2 * q)) - 1) :=
              Nat.mul_le_mul_left _ hB_mono
            have hp1' : 16 * ((q + 2 - 1) * 16 * (16 - 1)) + 2 * 16 * (q - q / 2 - 2) * (q - 2) +
                2 * (q - q / 2 - 2) * (q - q / 2 - 2) + 2 * 16 * 4 <
                2 * 16 * 16 * (d * (q / 2 + 2 - d) - 2) := hp1
            omega
          · have hm1 : 2 * k * (3 * (q + 2) - 8) ≤ 2 * (q - q / 2 - 2) * (3 * q - 2) := by
              rw [show 3 * (q + 2) - 8 = 3 * q - 2 by omega]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk_hi)
            have hm2 : 2 * 29 * (d * (q / 2 + 2) - d - 2 * q - 4) ≤
                2 * 29 * (d * (q - k) - d - (q + 2 - 1) - peelHiLin q (q + 2) - 1) :=
              Nat.mul_le_mul_left _ hC_mono
            have hp2' : (q + 2 - 1) * 29 * (29 - 1) + 2 * (q - q / 2 - 2) * (3 * q - 2) + 8 <
                2 * 29 * (d * (q / 2 + 2) - d - 2 * q - 4) := hp2
            omega
  intro j hj1 hj u hu
  have h := hgen j hj u hu
  unfold pLin at h; simp only [show j ≠ 0 by omega, ↓reduceIte, show q + 2 - 1 = q + 1 by omega] at h
  exact h

/-! ### 5. Theorem 2B: Symbolic Subdiagonal Wedge `q + 2 ≤ r ≤ 2 * q ∧ 450 * r ^ 2 < q ^ 3` -/

private theorem wedge_red1 {r k B : ℕ} (hqr : 452 ≤ r) (hk1 : 1 ≤ k) (hk100 : 100 ≤ k + 2)
    (hk_rp : 2 * k ≤ r - 1) (hB25 : 25 * (r - 1) ≤ B)
    (hdiv : max 1 (min k (4 * B / (3 * (r - 1)))) = 4 * B / (3 * (r - 1)) →
      61 * k * (r - 1) < 20 * B * (max 1 (min k (4 * B / (3 * (r - 1)))))) :
    let rp := r - 1
    let t := max 1 (min k (4 * B / (3 * rp)))
    t * (rp * t * (t - 1)) + 2 * t * k * (r - 4) + 2 * k * k + 2 * t * 4 < 2 * t * t * B := by
  intro rp t
  have hrp_pos : 451 ≤ rp := by dsimp only [rp]; omega
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_eq : t = min k (4 * B / (3 * rp)) := by
    dsimp only [t]; apply max_eq_right; apply le_min hk1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ht_le_div : 3 * rp * t ≤ 4 * B := by
    have h1 : t ≤ 4 * B / (3 * rp) := by rw [ht_eq]; exact min_le_right _ _
    exact (Nat.mul_le_mul_left (3 * rp) h1).trans (Nat.mul_div_le (4 * B) (3 * rp))
  have hstep : 3 * (t * (rp * t * (t - 1))) + 2 * B * t * t ≤ 3 * (2 * t * t * B) := by
    have h1 : rp * t * (t - 1) ≤ rp * t * t := Nat.mul_le_mul_left (rp * t) (Nat.sub_le t 1)
    have h2 : 3 * (t * (rp * t * (t - 1))) ≤ (3 * rp * t) * (t * t) := by nlinarith only [h1]
    have h3 : (3 * rp * t) * (t * t) ≤ (4 * B) * (t * t) := Nat.mul_le_mul_right (t * t) ht_le_div
    nlinarith only [h2, h3]
  have h2k_le : 2 * k * (r - 4) + 8 ≤ 2 * k * rp := by
    have hsub : rp = (r - 4) + 3 := by dsimp only [rp]; omega
    rw [hsub]; nlinarith only [hk100]
  suffices hgoal : 6 * t * k * rp + 6 * k * k < 2 * B * t * t by
    have h5 : 2 * t * k * (r - 4) + 2 * t * 4 ≤ 2 * t * k * rp := by nlinarith only [h2k_le]
    nlinarith only [hstep, h5, hgoal]
  by_cases htk_eq : k ≤ 4 * B / (3 * rp)
  · have htk' : t = k := by rw [ht_eq, min_eq_left htk_eq]
    rw [htk']
    have h1 : 6 * rp + 6 < 2 * B := by omega
    have hkpos : 0 < k * k := by nlinarith only [hk1]
    have h2 := Nat.mul_lt_mul_of_pos_right h1 hkpos
    nlinarith only [h2]
  · have htd : t = 4 * B / (3 * rp) := by rw [ht_eq, min_eq_right (by omega)]
    have ht30 : 30 ≤ t := by
      rw [htd]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h6k2 : 10 * (6 * k * k) ≤ t * k * rp := by
      have h1 : 60 * k ≤ t * rp := by nlinarith only [hk_rp, ht30]
      have h2 := Nat.mul_le_mul_left k h1
      nlinarith only [h2]
    have hmain := hdiv htd
    change 61 * k * rp < 20 * B * t at hmain
    have h3 := Nat.mul_lt_mul_of_pos_left hmain (by omega : 0 < t)
    nlinarith only [h6k2, h3]

private theorem wedge_red2 {r k C : ℕ} (hqr : 452 ≤ r) (hk1 : 1 ≤ k) (hk100 : 100 ≤ k + 2)
    (hC50 : 50 * (r - 1) ≤ C)
    (hdiv : max 1 (min k (C / (r - 1))) = C / (r - 1) →
      6 * k * (r - 1) < (max 1 (min k (C / (r - 1)))) * C) :
    let rp := r - 1
    let z := max 1 (min k (C / rp))
    rp * z * (z - 1) + 2 * k * (3 * r - 8) + 8 < 2 * z * C := by
  intro rp z
  have hrp_pos : 451 ≤ rp := by dsimp only [rp]; omega
  have hz_eq : z = min k (C / rp) := by
    dsimp only [z]; apply max_eq_right; apply le_min hk1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hz_le_div : rp * z ≤ C := by
    have h1 : z ≤ C / rp := by rw [hz_eq]; exact min_le_right _ _
    exact (Nat.mul_le_mul_left rp h1).trans (Nat.mul_div_le C rp)
  have hstep : rp * z * (z - 1) + z * C ≤ 2 * z * C := by
    have h1 : rp * z * (z - 1) ≤ (rp * z) * z := by
      have := Nat.mul_le_mul_left (rp * z) (Nat.sub_le z 1); nlinarith only [this]
    have h2 : (rp * z) * z ≤ C * z := Nat.mul_le_mul_right z hz_le_div
    nlinarith only [h1, h2]
  have h3k_le : 2 * k * (3 * r - 8) + 8 ≤ 6 * k * rp := by
    have hsub : 3 * rp = (3 * r - 8) + 5 := by dsimp only [rp]; omega
    nlinarith only [hsub, hk100]
  suffices hgoal : 6 * k * rp < z * C by nlinarith only [hstep, h3k_le, hgoal]
  by_cases hzk_eq : k ≤ C / rp
  · have hzk' : z = k := by rw [hz_eq, min_eq_left hzk_eq]
    rw [hzk']
    have h1 : 6 * rp < C := by omega
    have h2 := Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < k)
    nlinarith only [h2]
  · have hzd : z = C / rp := by rw [hz_eq, min_eq_right (by omega)]
    exact hdiv hzd

private theorem wedge_450_case1 {q r k : ℕ}
    (hqr : q + 2 ≤ r) (hr2q : r ≤ 2 * q) (hq450 : 450 < q)
    (hwedge_rp : 450 * (r - 1) * (r - 1) < q * q * q)
    (h450_rp : 450 * (r - 1) < q * q)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2) (hk_ge_100 : 100 ≤ k + 2)
    (hcase : (q - k) / 2 ≤ k + 2) :
    let rp := r - 1
    let d := (q - k) / 2
    let B := d * (q - k - d) - ((rp - q) + (rp + d - 2 * q)) - 1
    let C := d * (q - k) - d - rp - peelHiLin q r - 1
    let t := max 1 (min k (4 * B / (3 * rp)))
    let z := max 1 (min k (C / rp))
    2 * rp ≤ B ∧ 2 * rp ≤ C ∧
    t * (rp * t * (t - 1)) + 2 * t * k * (r - 4) + 2 * k * k + 2 * t * 4 < 2 * t * t * B ∧
    rp * z * (z - 1) + 2 * k * (3 * r - 8) + 8 < 2 * z * C := by
  intro rp d B C t z
  have hpeel_le : peelHiLin q r ≤ 3 * rp := peelHiLin_le_three_rp hqr hr2q
  have hbEx_le : (rp - q) + (rp + d - 2 * q) ≤ 2 * rp := by dsimp only [rp, d]; omega
  have hdq : d ≤ q := by dsimp only [d]; omega
  have h4d : q ≤ 4 * d + 1 := by dsimp only [d]; omega
  have h4ad : q ≤ 4 * (q - k - d) := by dsimp only [d]; omega
  have h2a : q + 2 ≤ 2 * (q - k) := by omega
  have h16B : q * q ≤ 16 * B + 32 * rp + 4 * q + 16 := by
    have hmul : q * q ≤ 16 * (d * (q - k - d)) + 4 * q := by
      have h1 : q * q ≤ (4 * d + 1) * (4 * (q - k - d)) := Nat.mul_le_mul h4d h4ad
      have h2 : q - k - d ≤ q := by omega
      nlinarith only [h1, h2]
    have hBdef : d * (q - k - d) ≤ B + ((rp - q) + (rp + d - 2 * q)) + 1 := by dsimp only [B]; omega
    nlinarith only [hmul, hBdef, hbEx_le]
  have h8C : q * q ≤ 8 * C + 32 * rp + 10 * q + 8 := by
    have hmul : q * q ≤ 8 * (d * (q - k)) + 2 * q := by
      have h1 : q * (q + 2) ≤ (4 * d + 1) * (2 * (q - k)) := Nat.mul_le_mul h4d h2a
      have h2 : q - k ≤ q := by omega
      nlinarith only [h1, h2]
    have hCdef : d * (q - k) ≤ C + d + rp + peelHiLin q r + 1 := by dsimp only [C]; omega
    nlinarith only [hmul, hCdef, hpeel_le, hdq]
  have h18B : q * q ≤ 18 * B := by
    have hrp_gt_q : q < rp := by dsimp only [rp]; omega
    nlinarith only [h16B, h450_rp, hrp_gt_q, hq450]
  have h9C : q * q ≤ 9 * C := by
    have hrp_gt_q : q < rp := by dsimp only [rp]; omega
    nlinarith only [h8C, h450_rp, hrp_gt_q, hq450]
  have hB25 : 25 * rp ≤ B := by nlinarith only [h18B, h450_rp]
  have hC50 : 50 * rp ≤ C := by nlinarith only [h9C, h450_rp]
  refine ⟨by omega, by omega,
    wedge_red1 (by omega) hk1 hk_ge_100 (by omega) hB25 ?_,
    wedge_red2 (by omega) hk1 hk_ge_100 hC50 ?_⟩
  · intro htd
    change t = 4 * B / (3 * rp) at htd
    have ht_lb : 4 * B < 3 * rp * (t + 1) := by
      rw [htd]; exact Nat.lt_mul_div_succ (4 * B) (by dsimp only [rp]; omega)
    have h4rt : 5 * B ≤ 4 * rp * t := by nlinarith only [ht_lb, hB25]
    have hq4_B : q * q * (q * q) ≤ 324 * (B * B) := by
      have := Nat.mul_le_mul h18B h18B; nlinarith only [this]
    have hk_half : 2 * k ≤ q := by omega
    have hq4_rp : 450 * (q * (rp * rp)) < q * q * (q * q) := by
      have := Nat.mul_lt_mul_of_pos_left hwedge_rp (by omega : 0 < q)
      nlinarith only [this]
    have hneed : 324 * (244 * k * rp * rp) < 324 * (100 * (B * B)) := by
      have h1 : 2 * (k * (rp * rp)) ≤ q * (rp * rp) := by nlinarith only [hk_half]
      nlinarith only [hq4_B, hq4_rp, h1]
    have h244 : 244 * k * rp * rp < 100 * (B * B) := by nlinarith only [hneed]
    have hmul_rhs : 100 * (B * B) ≤ 20 * B * (4 * rp * t) := by nlinarith only [h4rt]
    have hmul_lt : (4 * rp) * (61 * k * rp) < (4 * rp) * (20 * B * t) := by
      nlinarith only [h244, hmul_rhs]
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  · intro hzd
    change z = C / rp at hzd
    have hz_lb : C < rp * (z + 1) := by
      rw [hzd]; exact Nat.lt_mul_div_succ C (by dsimp only [rp]; omega)
    have h10rz : 9 * C ≤ 10 * rp * z := by nlinarith only [hz_lb, hC50]
    have hq4_C : q * q * (q * q) ≤ 81 * (C * C) := by
      have := Nat.mul_le_mul h9C h9C; nlinarith only [this]
    have hk_half : 2 * k ≤ q := by omega
    have hq4_rp : 450 * (q * (rp * rp)) < q * q * (q * q) := by
      have := Nat.mul_lt_mul_of_pos_left hwedge_rp (by omega : 0 < q)
      nlinarith only [this]
    have hneed : 81 * (60 * k * rp * rp) < 81 * (9 * (C * C)) := by
      have h1 : 2 * (k * (rp * rp)) ≤ q * (rp * rp) := by nlinarith only [hk_half]
      nlinarith only [hq4_C, hq4_rp, h1]
    have h60 : 60 * k * rp * rp < 9 * (C * C) := by nlinarith only [hneed]
    have hmul_rhs : 9 * (C * C) ≤ (10 * rp) * (z * C) := by nlinarith only [h10rz]
    have hmul_lt : (10 * rp) * (6 * k * rp) < (10 * rp) * (z * C) := by
      nlinarith only [h60, hmul_rhs]
    exact Nat.lt_of_mul_lt_mul_left hmul_lt

private theorem wedge_450_case2_divB {q rp k B t : ℕ}
    (hq0 : 0 < q) (hrp_pos : 0 < rp) (hrp_le : rp ≤ 2 * q)
    (hwedge_rp : 450 * rp * rp < q * q * q)
    (h13B : q * q * q ≤ 13 * rp * B) (hB34 : 34 * rp ≤ B) (hkq_B : k * q ≤ 4 * B)
    (htd : t = 4 * B / (3 * rp)) :
    61 * k * rp < 20 * B * t := by
  have ht_lb : 4 * B < 3 * rp * (t + 1) := by
    rw [htd]; exact Nat.lt_mul_div_succ (4 * B) (by omega)
  have h4rt : 5 * B ≤ 4 * rp * t := by nlinarith only [ht_lb, hB34]
  have h1 : 13 * 244 * (k * q) * (rp * rp * rp) ≤ 13 * 244 * (4 * B) * (rp * rp * rp) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkq_B)
  have h2 : rp * (rp * rp) ≤ 2 * q * (rp * rp) :=
    Nat.mul_le_mul_right _ hrp_le
  have h3 : 13 * 244 * 4 * (2 * q * (rp * rp)) < 100 * (q * (q * q * q)) := by
    have h4 := Nat.mul_lt_mul_of_pos_left hwedge_rp hq0
    nlinarith only [h4]
  have hBpos : 0 < B := by omega
  have h3B : 13 * 244 * (4 * B) * (rp * rp * rp) < 100 * B * (q * (q * q * q)) := by
    have ha : 13 * 244 * (4 * B) * (rp * rp * rp) ≤ B * (13 * 244 * 4 * (2 * q * (rp * rp))) := by
      have hmul := Nat.mul_le_mul_left (13 * 244 * 4 * B) h2
      calc 13 * 244 * (4 * B) * (rp * rp * rp)
          = 13 * 244 * 4 * B * (rp * (rp * rp)) := by ring
        _ ≤ 13 * 244 * 4 * B * (2 * q * (rp * rp)) := hmul
        _ = B * (13 * 244 * 4 * (2 * q * (rp * rp))) := by ring
    have hb : B * (13 * 244 * 4 * (2 * q * (rp * rp))) < 100 * B * (q * (q * q * q)) := by
      have hlt := Nat.mul_lt_mul_of_pos_left h3 hBpos
      calc B * (13 * 244 * 4 * (2 * q * (rp * rp)))
          < B * (100 * (q * (q * q * q))) := hlt
        _ = 100 * B * (q * (q * q * q)) := by ring
    exact lt_of_le_of_lt ha hb
  have h4 : 100 * B * (q * (q * q * q)) ≤ 100 * B * (q * (13 * rp * B)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q h13B)
  have h5 : (13 * rp * q) * (244 * k * rp * rp) < (13 * rp * q) * (100 * (B * B)) := by
    calc (13 * rp * q) * (244 * k * rp * rp)
        = 13 * 244 * (k * q) * (rp * rp * rp) := by ring
      _ ≤ 13 * 244 * (4 * B) * (rp * rp * rp) := h1
      _ < 100 * B * (q * (q * q * q)) := h3B
      _ ≤ 100 * B * (q * (13 * rp * B)) := h4
      _ = (13 * rp * q) * (100 * (B * B)) := by ring
  have h244 : 244 * k * rp * rp < 100 * (B * B) := Nat.lt_of_mul_lt_mul_left h5
  have hmul_rhs : 100 * (B * B) ≤ 20 * B * (4 * rp * t) := by
    have hmul := Nat.mul_le_mul_left (20 * B) h4rt
    calc 100 * (B * B) = 20 * B * (5 * B) := by ring
      _ ≤ 20 * B * (4 * rp * t) := hmul
  have hmul_lt : (4 * rp) * (61 * k * rp) < (4 * rp) * (20 * B * t) := by
    calc (4 * rp) * (61 * k * rp) = 244 * k * rp * rp := by ring
      _ < 100 * (B * B) := h244
      _ ≤ 20 * B * (4 * rp * t) := hmul_rhs
      _ = (4 * rp) * (20 * B * t) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

private theorem wedge_450_case2_divC {q rp k C z : ℕ}
    (hq0 : 0 < q) (hrp_pos : 0 < rp) (hrp_le : rp ≤ 2 * q)
    (hwedge_rp : 450 * rp * rp < q * q * q)
    (h7C : q * q * q ≤ 7 * rp * C) (hC64 : 64 * rp ≤ C) (hkqC : k * q ≤ 4 * C)
    (hzd : z = C / rp) :
    6 * k * rp < z * C := by
  have hz_lb : C < rp * (z + 1) := by
    rw [hzd]; exact Nat.lt_mul_div_succ C hrp_pos
  have h10rz : 9 * C ≤ 10 * rp * z := by nlinarith only [hz_lb, hC64]
  have h1 : 7 * 60 * (k * q) * (rp * rp * rp) ≤ 7 * 60 * (4 * C) * (rp * rp * rp) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkqC)
  have h2 : rp * (rp * rp) ≤ 2 * q * (rp * rp) :=
    Nat.mul_le_mul_right _ hrp_le
  have h3 : 7 * 60 * 4 * (2 * q * (rp * rp)) < 9 * (q * (q * q * q)) := by
    have h4 := Nat.mul_lt_mul_of_pos_left hwedge_rp hq0
    nlinarith only [h4]
  have hCpos : 0 < C := by omega
  have h3C : 7 * 60 * (4 * C) * (rp * rp * rp) < 9 * C * (q * (q * q * q)) := by
    have ha : 7 * 60 * (4 * C) * (rp * rp * rp) ≤ C * (7 * 60 * 4 * (2 * q * (rp * rp))) := by
      have hmul := Nat.mul_le_mul_left (7 * 60 * 4 * C) h2
      calc 7 * 60 * (4 * C) * (rp * rp * rp)
          = 7 * 60 * 4 * C * (rp * (rp * rp)) := by ring
        _ ≤ 7 * 60 * 4 * C * (2 * q * (rp * rp)) := hmul
        _ = C * (7 * 60 * 4 * (2 * q * (rp * rp))) := by ring
    have hb : C * (7 * 60 * 4 * (2 * q * (rp * rp))) < 9 * C * (q * (q * q * q)) := by
      have hlt := Nat.mul_lt_mul_of_pos_left h3 hCpos
      calc C * (7 * 60 * 4 * (2 * q * (rp * rp)))
          < C * (9 * (q * (q * q * q))) := hlt
        _ = 9 * C * (q * (q * q * q)) := by ring
    exact lt_of_le_of_lt ha hb
  have h4 : 9 * C * (q * (q * q * q)) ≤ 9 * C * (q * (7 * rp * C)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q h7C)
  have h5 : (7 * rp * q) * (60 * k * rp * rp) < (7 * rp * q) * (9 * (C * C)) := by
    calc (7 * rp * q) * (60 * k * rp * rp)
        = 7 * 60 * (k * q) * (rp * rp * rp) := by ring
      _ ≤ 7 * 60 * (4 * C) * (rp * rp * rp) := h1
      _ < 9 * C * (q * (q * q * q)) := h3C
      _ ≤ 9 * C * (q * (7 * rp * C)) := h4
      _ = (7 * rp * q) * (9 * (C * C)) := by ring
  have h60 : 60 * k * rp * rp < 9 * (C * C) := Nat.lt_of_mul_lt_mul_left h5
  have hmul_rhs : 9 * (C * C) ≤ (10 * rp) * (z * C) := by
    have hmul := Nat.mul_le_mul_right C h10rz
    calc 9 * (C * C) = 9 * C * C := by ring
      _ ≤ 10 * rp * z * C := hmul
      _ = (10 * rp) * (z * C) := by ring
  have hmul_lt : (10 * rp) * (6 * k * rp) < (10 * rp) * (z * C) := by
    calc (10 * rp) * (6 * k * rp) = 60 * k * rp * rp := by ring
      _ < 9 * (C * C) := h60
      _ ≤ (10 * rp) * (z * C) := hmul_rhs
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

private theorem wedge_450_case2 {q r k : ℕ}
    (hqr : q + 2 ≤ r) (hr2q : r ≤ 2 * q) (hq450 : 450 < q)
    (hwedge_rp : 450 * (r - 1) * (r - 1) < q * q * q)
    (hq2_deep : q * q ≤ 4 * (r - 1) * (k + 2) + 4)
    (hk1 : 1 ≤ k) (_hkq : k + 2 ≤ q - q / 2) (hk_ge_100 : 100 ≤ k + 2)
    (hcase : ¬ ((q - k) / 2 ≤ k + 2)) :
    let rp := r - 1
    let d := k + 2
    let B := d * (q - k - d) - ((rp - q) + (rp + d - 2 * q)) - 1
    let C := d * (q - k) - d - rp - peelHiLin q r - 1
    let t := max 1 (min k (4 * B / (3 * rp)))
    let z := max 1 (min k (C / rp))
    2 * rp ≤ B ∧ 2 * rp ≤ C ∧
    t * (rp * t * (t - 1)) + 2 * t * k * (r - 4) + 2 * k * k + 2 * t * 4 < 2 * t * t * B ∧
    rp * z * (z - 1) + 2 * k * (3 * r - 8) + 8 < 2 * z * C := by
  intro rp d B C t z
  have hpeel_le : peelHiLin q r ≤ 3 * rp := peelHiLin_le_three_rp hqr hr2q
  have hbEx_le : (rp - q) + (rp + d - 2 * q) ≤ 2 * rp := by dsimp only [rp, d]; omega
  have h3d : 3 * d ≤ q + 1 := by dsimp only [d]; omega
  have h3ad : q ≤ 3 * (q - k - d) + 2 := by dsimp only [d]; omega
  have h3a : 2 * q ≤ 3 * (q - k) := by omega
  have hdqB : d * q ≤ 3 * B + 6 * rp + 2 * d + 3 := by
    have h1 : d * q ≤ 3 * (d * (q - k - d)) + 2 * d := by nlinarith only [h3ad]
    have hBdef : d * (q - k - d) ≤ B + ((rp - q) + (rp + d - 2 * q)) + 1 := by dsimp only [B]; omega
    nlinarith only [h1, hBdef, hbEx_le]
  have hdqC : 2 * (d * q) ≤ 3 * C + 3 * d + 12 * rp + 3 := by
    have h1 : 2 * (d * q) ≤ 3 * (d * (q - k)) := by nlinarith only [h3a]
    have hCdef : d * (q - k) ≤ C + d + rp + peelHiLin q r + 1 := by dsimp only [C]; omega
    nlinarith only [h1, hCdef, hpeel_le]
  have h13B : q * q * q ≤ 13 * rp * B := by
    have h3 : 4 * rp * (d * q) ≤ 12 * rp * B + 24 * rp * rp + 8 * rp * d + 12 * rp := by nlinarith only [hdqB]
    have h4 : q * q * q ≤ 4 * rp * (d * q) + 4 * q := by
      change q * q ≤ 4 * rp * d + 4 at hq2_deep; nlinarith only [hq2_deep]
    have h5 : 8 * rp * d ≤ 4 * rp * q := by
      have : 8 * d ≤ 4 * q := by omega
      nlinarith only [this]
    have h6 : 4 * rp * q ≤ 4 * rp * rp := by
      have : q < rp := by dsimp only [rp]; omega
      nlinarith only [this]
    have h7 : 12 * rp + 4 * q ≤ 16 * rp := by dsimp only [rp]; omega
    have h8 : 16 * rp ≤ rp * rp := by
      have : 16 ≤ rp := by dsimp only [rp]; omega
      nlinarith only [this]
    nlinarith only [h3, h4, h5, h6, h7, h8, hwedge_rp]
  have h7C : q * q * q ≤ 7 * rp * C := by
    have h3 : 8 * rp * (d * q) ≤ 12 * rp * C + 12 * rp * d + 48 * rp * rp + 12 * rp := by nlinarith only [hdqC]
    have h4 : 2 * (q * q * q) ≤ 8 * rp * (d * q) + 8 * q := by
      change q * q ≤ 4 * rp * d + 4 at hq2_deep; nlinarith only [hq2_deep]
    have h5 : 12 * rp * d ≤ 5 * rp * q := by nlinarith only [h3d, hq450]
    have h6 : 5 * rp * q ≤ 5 * rp * rp := by
      have : q < rp := by dsimp only [rp]; omega
      nlinarith only [this]
    have h7 : 12 * rp + 8 * q ≤ 20 * rp := by dsimp only [rp]; omega
    have h8 : 20 * rp ≤ rp * rp := by
      have : 20 ≤ rp := by dsimp only [rp]; omega
      nlinarith only [this]
    nlinarith only [h3, h4, h5, h6, h7, h8, hwedge_rp]
  have hB34 : 34 * rp ≤ B := by nlinarith only [h13B, hwedge_rp, hq450, hqr]
  have hC64 : 64 * rp ≤ C := by nlinarith only [h7C, hwedge_rp, hq450, hqr]
  have hkq_B : k * q ≤ 4 * B := by
    have h3 : 6 * rp + 2 * d + 3 ≤ 15 * q := by dsimp only [rp, d]; omega
    have h4 : 15 * q ≤ B := by
      have : 15 * q ≤ 34 * rp := by dsimp only [rp]; omega
      omega
    have h5 : k * q ≤ d * q := Nat.mul_le_mul_right q (by dsimp only [d]; omega)
    nlinarith only [hdqB, h3, h4, h5]
  have hkqC : k * q ≤ 4 * C := by
    have h3' : 3 * d + 12 * rp + 3 ≤ 26 * q := by dsimp only [rp, d]; omega
    have h4' : 26 * q ≤ C := by
      have : 26 * q ≤ 64 * rp := by dsimp only [rp]; omega
      omega
    have h5' : k * q ≤ d * q := Nat.mul_le_mul_right q (by dsimp only [d]; omega)
    nlinarith only [hdqC, h3', h4', h5']
  refine ⟨by omega, by omega,
    wedge_red1 (by omega) hk1 hk_ge_100 (by omega) (by omega) ?_,
    wedge_red2 (by omega) hk1 hk_ge_100 (by omega) ?_⟩
  · intro htd
    exact wedge_450_case2_divB (by omega) (by omega) (by omega)
      hwedge_rp h13B hB34 hkq_B htd
  · intro hzd
    exact wedge_450_case2_divC (by omega) (by omega) (by omega)
      hwedge_rp h7C hC64 hkqC hzd

private theorem wedge_450_arith {q r k : ℕ}
    (hqr : q + 2 ≤ r) (hr2q : r ≤ 2 * q) (hwedge : 450 * r ^ 2 < q ^ 3)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (hdeep : q * (q / 2) < (r - 1) * k + 1 + (q / 2) * (q / 2) + 2 * (r - 1)) :
    let rp := r - 1
    let d := min ((q - k) / 2) (k + 2)
    let B := d * (q - k - d) - ((rp - q) + (rp + d - 2 * q)) - 1
    let C := d * (q - k) - d - rp - peelHiLin q r - 1
    let t := max 1 (min k (4 * B / (3 * rp)))
    let z := max 1 (min k (C / rp))
    2 ≤ d ∧ d ≤ q ∧ d ≤ k + 2 ∧ d < q - k ∧ 1 ≤ t ∧ t ≤ k ∧ 1 ≤ z ∧ z ≤ k ∧
    2 * rp ≤ B ∧ 2 * rp ≤ C ∧
    t * (rp * t * (t - 1)) + 2 * t * k * (r - 4) + 2 * k * k + 2 * t * 4 < 2 * t * t * B ∧
    rp * z * (z - 1) + 2 * k * (3 * r - 8) + 8 < 2 * z * C := by
  intro rp d B C t z
  have hq450 : 450 < q := by
    by_contra hle
    have hq_le : q ≤ 450 := by omega
    have h1 : q ^ 3 ≤ 450 * q ^ 2 := by
      have : q ^ 3 = q * q ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hq_le
    have h2 : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith only [hwedge, h1, h2]
  have hwedge_rp : 450 * rp * rp < q * q * q := by
    have h1 : rp * rp ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    have h2 : r ^ 2 = r * r := by ring
    have h3 : q ^ 3 = q * q * q := by ring
    nlinarith only [hwedge, h1, h2, h3]
  have h450_rp : 450 * rp < q * q := by
    have hq_lt_rp : q < rp := by dsimp only [rp]; omega
    nlinarith only [hwedge_rp, hq_lt_rp]
  have hq2_deep : q * q ≤ 4 * rp * (k + 2) + 4 := by
    have h1 : q ≤ 2 * (q / 2) + 1 := by omega
    have h2 : 2 * (q / 2) ≤ q := by omega
    have h3 : q * q ≤ 4 * (q * (q / 2) - (q / 2) * (q / 2)) + 1 := by
      have hle : (q / 2) * (q / 2) ≤ q * (q / 2) := Nat.mul_le_mul_right _ (by omega)
      zify [hle]; nlinarith only [h1, h2]
    have hmul : (r - 1) * k + 2 * (r - 1) = rp * (k + 2) := by dsimp only [rp]; ring
    have h4 : q * (q / 2) - (q / 2) * (q / 2) < rp * (k + 2) + 1 := by omega
    have h5 : 4 * (q * (q / 2) - (q / 2) * (q / 2)) + 1 ≤ 4 * rp * (k + 2) + 4 := by
      have : 4 * (rp * (k + 2)) = 4 * rp * (k + 2) := by ring
      omega
    omega
  have hk_ge_100 : 100 ≤ k + 2 := by
    have hrp_pos : 450 < rp := by dsimp only [rp]; omega
    nlinarith only [hq2_deep, h450_rp, hrp_pos]
  have hd_ge_10 : 10 ≤ d := by dsimp only [d]; apply le_min <;> omega
  have hdq : d ≤ q := le_trans (min_le_left _ _) (by omega)
  have hdk : d ≤ k + 2 := min_le_right _ _
  have hda : d < q - k := lt_of_le_of_lt (min_le_left _ _) (by omega)
  have ht_bd : 1 ≤ t ∧ t ≤ k := ⟨le_max_left _ _, max_le hk1 (min_le_left _ _)⟩
  have hz_bd : 1 ≤ z ∧ z ≤ k := ⟨le_max_left _ _, max_le hk1 (min_le_left _ _)⟩
  have hBC_moms : 2 * rp ≤ B ∧ 2 * rp ≤ C ∧
      t * (rp * t * (t - 1)) + 2 * t * k * (r - 4) + 2 * k * k + 2 * t * 4 < 2 * t * t * B ∧
      rp * z * (z - 1) + 2 * k * (3 * r - 8) + 8 < 2 * z * C := by
    by_cases hcase : (q - k) / 2 ≤ k + 2
    · have hd_eq : d = (q - k) / 2 := min_eq_left hcase
      have hc := wedge_450_case1 hqr hr2q hq450 hwedge_rp h450_rp hk1 hkq hk_ge_100 hcase
      dsimp only [B, C, t, z]; rw [hd_eq]; exact hc
    · have hd_eq : d = k + 2 := min_eq_right (by omega)
      have hc := wedge_450_case2 hqr hr2q hq450 hwedge_rp hq2_deep hk1 hkq hk_ge_100 hcase
      dsimp only [B, C, t, z]; rw [hd_eq]; exact hc
  exact ⟨by omega, hdq, hdk, hda, ht_bd.1, ht_bd.2, hz_bd.1, hz_bd.2,
    hBC_moms.1, hBC_moms.2.1, hBC_moms.2.2.1, hBC_moms.2.2.2⟩

/-- **Theorem 2B (Subdiagonal Wedge `q + 2 ≤ r ≤ 2 * q ∧ 450 * r ^ 2 < q ^ 3`):**
For EVERY `(q, r)` with `q + 2 ≤ r ≤ 2 * q` and `450 * r ^ 2 < q ^ 3` (reaching all the way
to `r = 2 * q`!), EVERY `q`-free `r`-out-regular digraph of arbitrary order satisfies the sharp
linear collar floor `|puncture(u, j)| ≥ (r - 1) * j + 1` for all `1 ≤ j ≤ q - q / 2`! -/
theorem subdiag_lin_collar_floor_450 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hqr : q + 2 ≤ r) (hr2q : r ≤ 2 * q) (hwedge : 450 * r ^ 2 < q ^ 3)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = r) :
    ∀ j, 1 ≤ j → j ≤ q - q / 2 → ∀ u ∈ V, (r - 1) * j + 1 ≤ (puncture D V u j).card := by
  have hq450 : 450 < q := by
    by_contra hle
    have hq_le : q ≤ 450 := by omega
    have h1 : q ^ 3 ≤ 450 * q ^ 2 := by
      have : q ^ 3 = q * q ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hq_le
    have h2 : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith only [hwedge, h1, h2]
  have hgen : ∀ j ≤ q - q / 2, ∀ u ∈ V, pLin r j ≤ (puncture D V u j).card := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj u hu
      by_cases hj2 : j ≤ 2
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · simp [pLin_zero, puncture_zero]
        · rw [pLin_one (by omega), puncture_card, Icc_self, sum_singleton,
              bfs_one_eq_outN free (by omega) hu, reg u hu]
        · have h1 : (bfs D V u 1).card = r := by
            rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
          have h2 := bfs_layer2_ge_subdiag free (by omega) hr2q (by omega) hu reg
          rw [pLin_two (by omega), puncture_card, show Icc 1 2 = {1, 2} by decide,
              sum_pair (by decide : (1 : ℕ) ≠ 2)]
          omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        have low : ∀ v ∈ V, ∀ s, s < k + 2 → pLin r s ≤ (puncture D V v s).card :=
          fun v hv s hs => ih s hs (by omega) v hv
        obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
        by_cases hlowk : (r - 1) * k + 1 + (q / 2) * (q / 2) + 2 * (r - 1) ≤ q * (q / 2)
        · apply low_depth_pLin_step hqr hr2q (by omega) free hu reg (by omega) hj low prev
          · have hp : pLin r k = (r - 1) * k + 1 := by unfold pLin; simp only [show k ≠ 0 by omega, ↓reduceIte]
            rw [hp]; omega
          · have hp : pLin r k = (r - 1) * k + 1 := by unfold pLin; simp only [show k ≠ 0 by omega, ↓reduceIte]
            have hpeel := peelHiLin_le_three_rp hqr hr2q
            have hdL_big : q / 2 + 5 * (r - 1) ≤ (q / 2) * (q / 2) := by
              have h1 : 225 ≤ q / 2 := by omega
              have h2 : q ≤ 2 * (q / 2) + 1 := by omega
              have h3 : r - 1 ≤ 2 * q := by omega
              nlinarith only [h1, h2, h3]
            rw [hp]; omega
        · have hdeep : q * (q / 2) < (r - 1) * k + 1 + (q / 2) * (q / 2) + 2 * (r - 1) := by omega
          obtain ⟨hd2, hdq, hdk, hda, ht1, htk, hz1, hzk, hB2, hC2, hp1, hp2⟩ :=
            wedge_450_arith hqr hr2q hwedge (by omega) hj hdeep
          exact subdiag_lin_collar_step_of_params hqr hr2q (by omega) free hu reg (by omega) hj
            low prev hd2 hdq hdk hda ht1 htk hz1 hzk hB2 hC2 hp1 hp2
  intro j hj1 hj u hu
  have h := hgen j hj u hu
  unfold pLin at h; simp only [show j ≠ 0 by omega, ↓reduceIte] at h
  exact h

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.subdiag_lin_collar_floor_q2_ge_232' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag_lin_collar_floor_q2_ge_232
/-- info: 'LeanCH.Subdiagonal.subdiag_lin_collar_floor_450' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag_lin_collar_floor_450
