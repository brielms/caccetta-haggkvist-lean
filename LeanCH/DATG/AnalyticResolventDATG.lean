/-
  LeanCH/DATG/AnalyticResolventDATG.lean
  Stage `§5.24` Modular Leaf Module #2 (Module 29) — Universal Closed-Form
  Fredholm Taylor Coefficients `b_j^[q](a)` & All-`j` Tail Negativity (`q = 3, 4`),
  LHP & RHP Möbius Cubic Positivity + Zero-Subdivision Bernstein Closure,
  Riccati All-`k` Hilbert–Schmidt Lyapunov Identity, Bilateral Accretive
  Resolvent Congruence, and Binary-Only Analytic Resolvent Separation Suite
  `R4a`–`R4d`. (`DATG Ext #3` §§1–4.)

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.HodgeAndFredholm
import LeanCH.DATG.AllQComplementaryGames

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.24B. All-`q` Resolvent-Cubic Taylor/Möbius/Bernstein Theory,
            Riccati All-`k` HS Lyapunov, & Binary Separation Suite `R4a`–`R4d`
    ========================================================================== -/

/-! ### Part 1 — Closed-Form Fredholm Taylor Coefficients `b_j^[q](a)` & Tail Negativity
    (`Ext #3` Thms 1.1, 1.2(1–2)) -/

/-- Universal closed-form Taylor coefficient `b_j^[q](a) = j! [R^j] ℬ_q(R, a)`. -/
def fredholmTaylorCoeff (q j : ℕ) (a : ℝ) : ℝ :=
  -(j * a - 1) * ∑ m ∈ Finset.range q, (-1 : ℝ) ^ m * (j.choose m : ℝ) * (1 - m * a) ^ (j - 2)

private lemma finDiff_pow_eq_zero : ∀ (n k : ℕ), k < n →
    ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) * (m : ℝ) ^ k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
      intro k hk
      have hpascal : ∀ f : ℕ → ℝ,
          ∑ m ∈ Finset.range (n + 2), (-1 : ℝ) ^ m * ((n + 1).choose m : ℝ) * f m =
            ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) * (f m - f (m + 1)) := by
        intro f
        have hstep1 : ∑ m ∈ Finset.range (n + 2), (-1 : ℝ) ^ m * ((n + 1).choose m : ℝ) * f m =
            f 0 + ∑ m ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (m + 1) * (((n.choose m : ℝ) + (n.choose (m + 1) : ℝ))) * f (m + 1) := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ,
            Nat.cast_add]
          ring
        have hsplit : ∑ m ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (m + 1) * ((n.choose m : ℝ) + (n.choose (m + 1) : ℝ)) * f (m + 1) =
            -(∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) * f (m + 1)) +
            ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ (m + 1) * (n.choose (m + 1) : ℝ) * f (m + 1) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
        have hshift : f 0 + ∑ m ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (m + 1) * (n.choose (m + 1) : ℝ) * f (m + 1) =
            ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) * f m := by
          have h := Finset.sum_range_succ' (fun m => (-1 : ℝ) ^ m * (n.choose m : ℝ) * f m) (n + 1)
          have htop : (-1 : ℝ) ^ (n + 1) * (n.choose (n + 1) : ℝ) * f (n + 1) = 0 := by
            simp
          rw [Finset.sum_range_succ, htop, add_zero] at h
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one] at h
          linarith
        rw [hstep1, hsplit]
        have : ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) * (f m - f (m + 1)) =
            (∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) * f m) -
            (∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) * f (m + 1)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      rw [hpascal (fun m => (m : ℝ) ^ k)]
      cases k with
      | zero => simp
      | succ k' =>
          have hdiff : ∀ m : ℕ, ((m : ℝ) ^ (k' + 1) - ((m + 1 : ℕ) : ℝ) ^ (k' + 1)) =
              -(∑ r ∈ Finset.range (k' + 1), ((k' + 1).choose r : ℝ) * (m : ℝ) ^ r) := by
            intro m
            have hbin := add_pow (m : ℝ) 1 (k' + 1)
            simp only [one_pow, mul_one] at hbin
            rw [Nat.cast_add, Nat.cast_one, hbin, Finset.sum_range_succ]
            simp only [Nat.choose_self, Nat.cast_one]
            have hcon : ∑ r ∈ Finset.range (k' + 1), (m : ℝ) ^ r * ((k' + 1).choose r : ℝ) =
                ∑ r ∈ Finset.range (k' + 1), ((k' + 1).choose r : ℝ) * (m : ℝ) ^ r :=
              Finset.sum_congr rfl fun r _ => by ring
            linarith
          simp_rw [hdiff, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
          rw [Finset.sum_comm, neg_eq_zero]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_lt : r < n := by
            have := Finset.mem_range.mp hr; omega
          have hpull : ∑ m ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ m * (n.choose m : ℝ) * (((k' + 1).choose r : ℝ) * (m : ℝ) ^ r) =
              ((k' + 1).choose r : ℝ) *
                ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) * (m : ℝ) ^ r := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
          rw [hpull, ih r hr_lt, mul_zero]

private lemma finDiff_affine_pow_eq_zero (j : ℕ) (hj : 2 ≤ j) (a : ℝ) :
    ∑ m ∈ Finset.range (j + 1), (-1 : ℝ) ^ m * (j.choose m : ℝ) * (1 - m * a) ^ (j - 2) = 0 := by
  have hexp : ∀ m : ℕ, (1 - (m : ℝ) * a) ^ (j - 2) =
      ∑ k ∈ Finset.range (j - 1), ((j - 2).choose k : ℝ) * (-a) ^ k * (m : ℝ) ^ k := by
    intro m
    have h := add_pow (-(m : ℝ) * a) 1 (j - 2)
    have hr : j - 2 + 1 = j - 1 := by omega
    rw [hr] at h
    have h1 : 1 - (m : ℝ) * a = -(m : ℝ) * a + 1 := by ring
    rw [h1, h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (-(m : ℝ) * a) ^ k = (-a) ^ k * (m : ℝ) ^ k := by
      rw [show -(m : ℝ) * a = (-a) * (m : ℝ) by ring, mul_pow]
    rw [this]; ring
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk_lt : k < j := by have := Finset.mem_range.mp hk; omega
  have hpull : ∑ m ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ m * (j.choose m : ℝ) * (((j - 2).choose k : ℝ) * (-a) ^ k * (m : ℝ) ^ k) =
      (((j - 2).choose k : ℝ) * (-a) ^ k) *
        ∑ m ∈ Finset.range (j + 1), (-1 : ℝ) ^ m * (j.choose m : ℝ) * (m : ℝ) ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hpull, finDiff_pow_eq_zero j k hk_lt, mul_zero]

/-- **Theorem 1.1(a) (`Ext #3`):** `b_j^[q](a) = 0` identically for all `2 ≤ j < q`. -/
theorem fredholmTaylorCoeff_eq_zero_of_lt {q j : ℕ} (_hq : 3 ≤ q) (hj2 : 2 ≤ j) (hjq : j < q)
    (a : ℝ) : fredholmTaylorCoeff q j a = 0 := by
  unfold fredholmTaylorCoeff
  have hsub : ∑ m ∈ Finset.range q, (-1 : ℝ) ^ m * (j.choose m : ℝ) * (1 - m * a) ^ (j - 2) =
      ∑ m ∈ Finset.range (j + 1), (-1 : ℝ) ^ m * (j.choose m : ℝ) * (1 - m * a) ^ (j - 2) :=
    (Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ q)) fun m _ hm => by
      have hgt : j < m := by simp only [Finset.mem_range] at hm; omega
      simp [Nat.choose_eq_zero_of_lt hgt]).symm
  rw [hsub, finDiff_affine_pow_eq_zero j hj2 a, mul_zero]

/-- **Theorem 1.1(b) (`Ext #3`):** `b_q^[q](a) = (q a - 1)^(q - 1)` for all `q ≥ 3`. -/
theorem fredholmTaylorCoeff_diag {q : ℕ} (hq : 3 ≤ q) (a : ℝ) :
    fredholmTaylorCoeff q q a = (q * a - 1) ^ (q - 1) := by
  unfold fredholmTaylorCoeff
  have hzero := finDiff_affine_pow_eq_zero q (by omega) a
  rw [Finset.sum_range_succ] at hzero
  simp only [Nat.choose_self, Nat.cast_one, mul_one] at hzero
  have hsum : ∑ m ∈ Finset.range q, (-1 : ℝ) ^ m * (q.choose m : ℝ) * (1 - m * a) ^ (q - 2) =
      -((-1 : ℝ) ^ q * (1 - q * a) ^ (q - 2)) := by linarith
  have hsign : (-1 : ℝ) ^ q * (1 - q * a) ^ (q - 2) = (q * a - 1) ^ (q - 2) := by
    have : 1 - (q : ℝ) * a = (-1 : ℝ) * ((q : ℝ) * a - 1) := by ring
    rw [this, mul_pow, ← mul_assoc, ← pow_add]
    have hev : Even (q + (q - 2)) := ⟨q - 1, by omega⟩
    rw [hev.neg_one_pow, one_mul]
  rw [hsum, hsign]
  have hp : (q * a - 1) ^ (q - 1) = (q * a - 1) * (q * a - 1) ^ (q - 2) := by
    conv_lhs => rw [show q - 1 = (q - 2) + 1 by omega, pow_succ']
  rw [hp]; ring

/-- **Theorem 1.2(1) (`Ext #3`):** Tail negativity `b_j^[3](a) ≤ 0` for all `j ≥ 6` and `a ∈ [1/3, 1/2]`. -/
theorem fredholmTaylorCoeff_q3_tail_nonpos {j : ℕ} (hj : 6 ≤ j) {a : ℝ}
    (ha1 : 1 / 3 ≤ a) (ha2 : a ≤ 1 / 2) :
    fredholmTaylorCoeff 3 j a ≤ 0 := by
  unfold fredholmTaylorCoeff
  have hja : 0 ≤ (j : ℝ) * a - 1 := by
    have hjR : (6 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith
  have hS_nn : 0 ≤ ∑ m ∈ Finset.range 3, (-1 : ℝ) ^ m * (j.choose m : ℝ) * (1 - m * a) ^ (j - 2) := by
    have hsum3 : ∑ m ∈ Finset.range 3, (-1 : ℝ) ^ m * (j.choose m : ℝ) * (1 - m * a) ^ (j - 2) =
        1 - (j : ℝ) * (1 - a) ^ (j - 2) + (j.choose 2 : ℝ) * (1 - 2 * a) ^ (j - 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_one_right]; ring
    rw [hsum3]
    by_cases h6 : j = 6
    · subst h6
      have hc2 : ((6 : ℕ).choose 2 : ℝ) = 15 := by exact_mod_cast (by decide : Nat.choose 6 2 = 15)
      rw [hc2]
      let u : ℝ := 3 - 6 * a
      let t : ℝ := 6 * a - 2
      have hu : 0 ≤ u := by dsimp [u]; linarith
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have hbern : (1 : ℝ) - 6 * (1 - a) ^ 4 + 15 * (1 - 2 * a) ^ 4 =
          (4 / 9 : ℝ) * u ^ 3 * t + 2 * u ^ 2 * t ^ 2 + 2 * u * t ^ 3 + (5 / 8 : ℝ) * t ^ 4 := by
        dsimp [u, t]; ring
      change 0 ≤ (1 : ℝ) - 6 * (1 - a) ^ 4 + 15 * (1 - 2 * a) ^ 4
      rw [hbern]; positivity
    · have hj7 : 7 ≤ j := by omega
      have hterm2 : 0 ≤ (j.choose 2 : ℝ) * (1 - 2 * a) ^ (j - 2) :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
      have hpow_le : (1 - a) ^ (j - 2) ≤ (2 / 3 : ℝ) ^ (j - 2) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have hind : ∀ r : ℕ, ((r + 7 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (r + 5) ≤ 1 := by
        intro r; induction r with
        | zero => norm_num
        | succ r ih =>
            have hstep : ((r + 8 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (r + 6) =
                (((r + 8 : ℕ) : ℝ) * 2 / (((r + 7 : ℕ) : ℝ) * 3)) *
                  (((r + 7 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (r + 5)) := by
              have hne : ((r + 7 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [pow_succ]; field_simp [hne]
            have hrat : ((r + 8 : ℕ) : ℝ) * 2 / (((r + 7 : ℕ) : ℝ) * 3) ≤ 1 := by
              rw [div_le_one (by positivity)]; push_cast; linarith
            rw [show r + 1 + 7 = r + 8 by omega, show r + 1 + 5 = r + 6 by omega, hstep]
            nlinarith [show 0 ≤ ((r + 7 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (r + 5) by positivity]
      have hbound : (j : ℝ) * (2 / 3 : ℝ) ^ (j - 2) ≤ 1 := by
        have h := hind (j - 7)
        rwa [show j - 7 + 7 = j by omega, show j - 7 + 5 = j - 2 by omega] at h
      have h1 : (j : ℝ) * (1 - a) ^ (j - 2) ≤ (j : ℝ) * (2 / 3 : ℝ) ^ (j - 2) :=
        mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      linarith
  nlinarith

/-- **Theorem 1.2(2) (`Ext #3`):** Tail negativity `b_j^[4](a) ≤ 0` for all `j ≥ 8` and `a ∈ [1/4, 1/3]`. -/
theorem fredholmTaylorCoeff_q4_tail_nonpos {j : ℕ} (hj : 8 ≤ j) {a : ℝ}
    (ha1 : 1 / 4 ≤ a) (ha2 : a ≤ 1 / 3) :
    fredholmTaylorCoeff 4 j a ≤ 0 := by
  unfold fredholmTaylorCoeff
  have hja : 0 ≤ (j : ℝ) * a - 1 := by
    have hjR : (8 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith
  have hS_nn : 0 ≤ ∑ m ∈ Finset.range 4, (-1 : ℝ) ^ m * (j.choose m : ℝ) * (1 - m * a) ^ (j - 2) := by
    have hsum4 : ∑ m ∈ Finset.range 4, (-1 : ℝ) ^ m * (j.choose m : ℝ) * (1 - m * a) ^ (j - 2) =
        1 - (j : ℝ) * (1 - a) ^ (j - 2) + (j.choose 2 : ℝ) * (1 - 2 * a) ^ (j - 2) -
          (j.choose 3 : ℝ) * (1 - 3 * a) ^ (j - 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_one_right]; ring
    rw [hsum4]
    let u : ℝ := 4 - 12 * a
    let t : ℝ := 12 * a - 3
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have ht : 0 ≤ t := by dsimp [t]; linarith
    by_cases h8 : j = 8
    · subst h8
      have hc2 : ((8 : ℕ).choose 2 : ℝ) = 28 := by exact_mod_cast (by decide : Nat.choose 8 2 = 28)
      have hc3 : ((8 : ℕ).choose 3 : ℝ) = 56 := by exact_mod_cast (by decide : Nat.choose 8 3 = 56)
      rw [hc2, hc3]
      have hbern : (1 : ℝ) - 8 * (1 - a) ^ 6 + 28 * (1 - 2 * a) ^ 6 - 56 * (1 - 3 * a) ^ 6 =
          (5 / 32 : ℝ) * u ^ 5 * t + (25 / 24 : ℝ) * u ^ 4 * t ^ 2 +
          (70 / 27 : ℝ) * u ^ 3 * t ^ 3 + (80 / 27 : ℝ) * u ^ 2 * t ^ 4 +
          (130 / 81 : ℝ) * u * t ^ 5 + (245 / 729 : ℝ) * t ^ 6 := by
        dsimp [u, t]; ring
      change 0 ≤ (1 : ℝ) - 8 * (1 - a) ^ 6 + 28 * (1 - 2 * a) ^ 6 - 56 * (1 - 3 * a) ^ 6
      rw [hbern]; positivity
    · by_cases h9 : j = 9
      · subst h9
        have hc2 : ((9 : ℕ).choose 2 : ℝ) = 36 := by exact_mod_cast (by decide : Nat.choose 9 2 = 36)
        have hc3 : ((9 : ℕ).choose 3 : ℝ) = 84 := by exact_mod_cast (by decide : Nat.choose 9 3 = 84)
        rw [hc2, hc3]
        have hbern : (1 : ℝ) - 9 * (1 - a) ^ 7 + 36 * (1 - 2 * a) ^ 7 - 84 * (1 - 3 * a) ^ 7 =
            (1225 / 16384 : ℝ) * u ^ 7 + (1715 / 2048 : ℝ) * u ^ 6 * t +
            (945 / 256 : ℝ) * u ^ 5 * t ^ 2 + (805 / 96 : ℝ) * u ^ 4 * t ^ 3 +
            (385 / 36 : ℝ) * u ^ 3 * t ^ 4 + (70 / 9 : ℝ) * u ^ 2 * t ^ 5 +
            (245 / 81 : ℝ) * u * t ^ 6 + (119 / 243 : ℝ) * t ^ 7 := by
          dsimp [u, t]; ring
        change 0 ≤ (1 : ℝ) - 9 * (1 - a) ^ 7 + 36 * (1 - 2 * a) ^ 7 - 84 * (1 - 3 * a) ^ 7
        rw [hbern]; positivity
      · by_cases h10 : j = 10
        · subst h10
          have hc2 : ((10 : ℕ).choose 2 : ℝ) = 45 := by exact_mod_cast (by decide : Nat.choose 10 2 = 45)
          have hc3 : ((10 : ℕ).choose 3 : ℝ) = 120 := by exact_mod_cast (by decide : Nat.choose 10 3 = 120)
          rw [hc2, hc3]
          have hbern : (1 : ℝ) - 10 * (1 - a) ^ 8 + 45 * (1 - 2 * a) ^ 8 - 120 * (1 - 3 * a) ^ 8 =
              (5663 / 32768 : ℝ) * u ^ 8 + (931 / 512 : ℝ) * u ^ 7 * t +
              (1029 / 128 : ℝ) * u ^ 6 * t ^ 2 + (469 / 24 : ℝ) * u ^ 5 * t ^ 3 +
              (2065 / 72 : ℝ) * u ^ 4 * t ^ 4 + (707 / 27 : ℝ) * u ^ 3 * t ^ 5 +
              (1183 / 81 : ℝ) * u ^ 2 * t ^ 6 + (3332 / 729 : ℝ) * u * t ^ 7 +
              (4046 / 6561 : ℝ) * t ^ 8 := by
            dsimp [u, t]; ring
          change 0 ≤ (1 : ℝ) - 10 * (1 - a) ^ 8 + 45 * (1 - 2 * a) ^ 8 - 120 * (1 - 3 * a) ^ 8
          rw [hbern]; positivity
        · have hj11 : 11 ≤ j := by omega
          have hterm2 : 0 ≤ (j.choose 2 : ℝ) * (1 - 2 * a) ^ (j - 2) :=
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
          have hp1 : (1 - a) ^ (j - 2) ≤ (3 / 4 : ℝ) ^ (j - 2) :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
          have hp3 : (1 - 3 * a) ^ (j - 2) ≤ (1 / 4 : ℝ) ^ (j - 2) :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
          have hind : ∀ r : ℕ,
              ((r + 11 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (r + 9) +
                ((r + 11).choose 3 : ℝ) * (1 / 4 : ℝ) ^ (r + 9) ≤ 1 := by
            intro r; induction r with
            | zero =>
                have hc3 : ((11 : ℕ).choose 3 : ℝ) = 165 := by
                  exact_mod_cast (by decide : Nat.choose 11 3 = 165)
                rw [hc3]; norm_num
            | succ r ih =>
                have hA : ((r + 12 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (r + 10) ≤
                    ((r + 11 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (r + 9) := by
                  rw [pow_succ]
                  have : ((r + 12 : ℕ) : ℝ) * (3 / 4 : ℝ) ≤ ((r + 11 : ℕ) : ℝ) := by
                    push_cast; linarith
                  nlinarith [show 0 ≤ (3 / 4 : ℝ) ^ (r + 9) by positivity]
                have hch : ((r + 12).choose 3 : ℝ) * ((r + 9 : ℕ) : ℝ) =
                    ((r + 11).choose 3 : ℝ) * ((r + 12 : ℕ) : ℝ) := by
                  have hnat : (r + 12).choose 3 * (r + 9) = (r + 11).choose 3 * (r + 12) := by
                    have h5 : (r + 12).choose 3 * 3 = (r + 12) * (r + 11).choose 2 := by
                      have := Nat.add_one_mul_choose_eq (r + 11) 2; linarith
                    have h6 : (r + 11).choose 3 * 3 = (r + 11 - 2) * (r + 11).choose 2 := by
                      have := Nat.choose_succ_right_eq (r + 11) 2; linarith
                    have h7 : r + 11 - 2 = r + 9 := by omega
                    rw [h7] at h6
                    have h8 : (r + 12).choose 3 * (r + 9) * 3 = (r + 11).choose 3 * (r + 12) * 3 := by
                      calc (r + 12).choose 3 * (r + 9) * 3
                          = ((r + 12).choose 3 * 3) * (r + 9) := by ring
                        _ = (r + 12) * (r + 11).choose 2 * (r + 9) := by rw [h5]
                        _ = ((r + 9) * (r + 11).choose 2) * (r + 12) := by ring
                        _ = ((r + 11).choose 3 * 3) * (r + 12) := by rw [← h6]
                        _ = (r + 11).choose 3 * (r + 12) * 3 := by ring
                    exact Nat.eq_of_mul_eq_mul_right (by norm_num) h8
                  exact_mod_cast hnat
                have hB : ((r + 12).choose 3 : ℝ) * (1 / 4 : ℝ) ^ (r + 10) ≤
                    ((r + 11).choose 3 : ℝ) * (1 / 4 : ℝ) ^ (r + 9) := by
                  rw [pow_succ]
                  have hle : ((r + 12).choose 3 : ℝ) * (1 / 4 : ℝ) ≤ ((r + 11).choose 3 : ℝ) := by
                    have hrpos : (0 : ℝ) < ((r + 9 : ℕ) : ℝ) := by positivity
                    have hstep : ((r + 12 : ℕ) : ℝ) ≤ 4 * ((r + 9 : ℕ) : ℝ) := by
                      push_cast; linarith
                    have hmul : ((r + 12).choose 3 : ℝ) * (1 / 4 : ℝ) * ((r + 9 : ℕ) : ℝ) ≤
                        ((r + 11).choose 3 : ℝ) * ((r + 9 : ℕ) : ℝ) := by
                      have : ((r + 12).choose 3 : ℝ) * (1 / 4 : ℝ) * ((r + 9 : ℕ) : ℝ) =
                          ((r + 11).choose 3 : ℝ) * (((r + 12 : ℕ) : ℝ) / 4) := by
                        linarith [hch]
                      rw [this]
                      nlinarith [show (0 : ℝ) ≤ ((r + 11).choose 3 : ℝ) by positivity]
                    exact le_of_mul_le_mul_right hmul hrpos
                  nlinarith [show 0 ≤ (1 / 4 : ℝ) ^ (r + 9) by positivity]
                rw [show r + 1 + 11 = r + 12 by omega, show r + 1 + 9 = r + 10 by omega]
                linarith
          have hbound := hind (j - 11)
          rw [show j - 11 + 11 = j by omega, show j - 11 + 9 = j - 2 by omega] at hbound
          have h1 : (j : ℝ) * (1 - a) ^ (j - 2) ≤ (j : ℝ) * (3 / 4 : ℝ) ^ (j - 2) :=
            mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _)
          have h3 : (j.choose 3 : ℝ) * (1 - 3 * a) ^ (j - 2) ≤
              (j.choose 3 : ℝ) * (1 / 4 : ℝ) ^ (j - 2) :=
            mul_le_mul_of_nonneg_left hp3 (Nat.cast_nonneg _)
          linarith
  nlinarith

/-! ### Part 2 — LHP & RHP Möbius Cubic Positivity + Zero-Subdivision Bernstein Closure
    (`Ext #3` Lem 2.1, Thm 2.2(2), Lem 2.4) -/

/-- **Lemma 2.1 (`Ext #3`) — Exact LHP Möbius Cubic Identity:**
    For `x ≥ 0, y ∈ ℝ, R > 0` with `R²(x² + y²) < 1`, setting `t = R x`, `w = R² y²`,
    `Re(((-x + iy) / (1 - R(-x + iy)))³) + x³ / (1 + Rx)³` equals an exact positive rational form. -/
theorem lhp_mobius_cubic_identity {x y R : ℝ} (_hx : 0 ≤ x) (hR : 0 < R)
    (hnorm : R ^ 2 * (x ^ 2 + y ^ 2) < 1) :
    let t := R * x
    let w := R ^ 2 * y ^ 2
    let lam : ℂ := ⟨-x, y⟩
    ((lam / (1 - (R : ℂ) * lam)) ^ 3).re + x ^ 3 / (1 + R * x) ^ 3 =
      w * (3 * t * (1 + t) ^ 3 * (1 - t ^ 2 - w) +
           2 * (1 + t) * (2 * t + 1) * w +
           (3 * t ^ 2 + 3 * t + 1) * w * (1 - t ^ 2 - w)) /
        (R ^ 3 * (1 + t) ^ 3 * ((1 + t) ^ 2 + w) ^ 3) := by
  intro t w lam
  have h1t : 0 < 1 + t := by
    have ht_lt : t ^ 2 < 1 := by dsimp [t]; nlinarith [sq_nonneg (R * y)]
    nlinarith
  have hD : 0 < (1 + t) ^ 2 + w := by dsimp [w]; positivity
  have hden_ne : (1 - (R : ℂ) * lam) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero, lam] at hre
    linarith [h1t]
  have hnsq : Complex.normSq (1 - (R : ℂ) * lam) = (1 + t) ^ 2 + w := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, lam, t, w]
    ring
  have hdiv_re : (lam / (1 - (R : ℂ) * lam)).re = (-x - R * (x ^ 2 + y ^ 2)) / ((1 + t) ^ 2 + w) := by
    rw [Complex.div_re, hnsq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, lam]
    ring
  have hdiv_im : (lam / (1 - (R : ℂ) * lam)).im = y / ((1 + t) ^ 2 + w) := by
    rw [Complex.div_im, hnsq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, lam]
    ring
  have hcube_re : ∀ z : ℂ, (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := fun z => by
    have : z ^ 3 = z * z * z := by ring
    rw [this]
    simp only [Complex.mul_re, Complex.mul_im]
    ring
  rw [hcube_re, hdiv_re, hdiv_im]
  have hR_ne : R ≠ 0 := hR.ne'
  dsimp [t, w]
  field_simp [hR_ne, h1t.ne', hD.ne']
  ring

/-- **Lemma 2.1 (`Ext #3`) — LHP Möbius Cubic Nonnegativity:** -/
theorem lhp_mobius_cubic_nonneg {x y R : ℝ} (hx : 0 ≤ x) (hR : 0 < R)
    (hnorm : R ^ 2 * (x ^ 2 + y ^ 2) < 1) :
    let lam : ℂ := ⟨-x, y⟩
    0 ≤ ((lam / (1 - (R : ℂ) * lam)) ^ 3).re + x ^ 3 / (1 + R * x) ^ 3 := by
  intro lam
  rw [lhp_mobius_cubic_identity hx hR hnorm]
  have ht : 0 ≤ R * x := mul_nonneg hR.le hx
  have hw : 0 ≤ R ^ 2 * y ^ 2 := by positivity
  have hrem : 0 ≤ 1 - (R * x) ^ 2 - R ^ 2 * y ^ 2 := by linarith
  positivity

/-- **Lemma 2.4 (`Ext #3`) — 3-Line RHP Möbius Cubic Lower Bound:**
    For `0 ≤ x ≤ τ`, `R ≥ 0`, `R τ < 1`, and `R²(x² + y²) < 1`,
    `-3 τ y² / (1 - R τ)⁵ ≤ Re(((x + iy) / (1 - R(x + iy)))³)`. -/
theorem rhp_mobius_cubic_lower_bound {x y R τ : ℝ}
    (hx0 : 0 ≤ x) (hxτ : x ≤ τ) (hR : 0 ≤ R) (hRτ : R * τ < 1)
    (hnorm : R ^ 2 * (x ^ 2 + y ^ 2) < 1) :
    let lam : ℂ := ⟨x, y⟩
    (-3) * τ * y ^ 2 / (1 - R * τ) ^ 5 ≤ ((lam / (1 - (R : ℂ) * lam)) ^ 3).re := by
  intro lam
  let p : ℝ := x - R * (x ^ 2 + y ^ 2)
  let D : ℝ := (1 - R * x) ^ 2 + R ^ 2 * y ^ 2
  have h1Rx : 0 < 1 - R * x := by nlinarith
  have h1Rτ : 0 < 1 - R * τ := by linarith
  have hD_ge : (1 - R * x) ^ 2 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (R * y)]
  have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos h1Rx) hD_ge
  have hnsq : Complex.normSq (1 - (R : ℂ) * lam) = D := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, lam, D]
    ring
  have hre : (lam / (1 - (R : ℂ) * lam)).re = p / D := by
    rw [Complex.div_re, hnsq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, lam, p]
    ring
  have him : (lam / (1 - (R : ℂ) * lam)).im = y / D := by
    rw [Complex.div_im, hnsq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, lam]
    ring
  have hcube : ((lam / (1 - (R : ℂ) * lam)) ^ 3).re = p * (p ^ 2 - 3 * y ^ 2) / D ^ 3 := by
    have : (lam / (1 - (R : ℂ) * lam)) ^ 3 =
        (lam / (1 - (R : ℂ) * lam)) * (lam / (1 - (R : ℂ) * lam)) *
          (lam / (1 - (R : ℂ) * lam)) := by ring
    rw [this]; simp only [Complex.mul_re, Complex.mul_im, hre, him]; ring
  rw [hcube]
  have hτ_nn : 0 ≤ τ := hx0.trans hxτ
  by_cases hp : p ≤ 0
  · let q : ℝ := -p
    have hq_nn : 0 ≤ q := by linarith
    have hq_le : q ≤ R * y ^ 2 := by dsimp [q, p]; nlinarith
    have hq2_le : q ^ 2 ≤ y ^ 2 := by
      calc q ^ 2 ≤ (R * y ^ 2) ^ 2 := pow_le_pow_left₀ hq_nn hq_le 2
        _ = (R ^ 2 * y ^ 2) * y ^ 2 := by ring
        _ ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (R * x)]) (sq_nonneg y)
        _ = y ^ 2 := one_mul _
    have hnum_nn : 0 ≤ p * (p ^ 2 - 3 * y ^ 2) := by
      have : p * (p ^ 2 - 3 * y ^ 2) = q * (3 * y ^ 2 - q ^ 2) := by dsimp [q]; ring
      rw [this]; nlinarith [sq_nonneg y]
    have hL_np : -3 * τ * y ^ 2 / (1 - R * τ) ^ 5 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith [sq_nonneg y]
    exact hL_np.trans (div_nonneg hnum_nn (by positivity))
  · push Not at hp
    have hp_le : p ≤ x * (1 - R * x) := by dsimp [p]; nlinarith [sq_nonneg (R * y)]
    have hstep1 : -3 * p * y ^ 2 / D ^ 3 ≤ p * (p ^ 2 - 3 * y ^ 2) / D ^ 3 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg p]) (by positivity)
    have hstep2 : -3 * x * (1 - R * x) * y ^ 2 / (1 - R * x) ^ 6 ≤ -3 * p * y ^ 2 / D ^ 3 := by
      have h1 : -3 * x * (1 - R * x) * y ^ 2 ≤ -3 * p * y ^ 2 := by nlinarith [sq_nonneg y]
      have h2 : (1 - R * x) ^ 6 ≤ D ^ 3 := by
        calc (1 - R * x) ^ 6 = ((1 - R * x) ^ 2) ^ 3 := by ring
          _ ≤ D ^ 3 := pow_le_pow_left₀ (by positivity) hD_ge 3
      calc -3 * x * (1 - R * x) * y ^ 2 / (1 - R * x) ^ 6
          ≤ -3 * p * y ^ 2 / (1 - R * x) ^ 6 :=
              div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ -3 * p * y ^ 2 / D ^ 3 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [show 0 ≤ p * y ^ 2 by positivity]
    have hstep3 : -3 * x * (1 - R * x) * y ^ 2 / (1 - R * x) ^ 6 = -3 * x * y ^ 2 / (1 - R * x) ^ 5 := by
      field_simp [h1Rx.ne']
    have hstep4 : -3 * τ * y ^ 2 / (1 - R * τ) ^ 5 ≤ -3 * x * y ^ 2 / (1 - R * x) ^ 5 := by
      have h5 : (1 - R * τ) ^ 5 ≤ (1 - R * x) ^ 5 :=
        pow_le_pow_left₀ h1Rτ.le (by nlinarith) 5
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : 3 * x * y ^ 2 ≤ 3 * τ * y ^ 2 := by nlinarith [sq_nonneg y]
      nlinarith [show 0 ≤ (1 - R * τ) ^ 5 by positivity, show 0 ≤ 3 * x * y ^ 2 by positivity]
    linarith

/-- Surplus Taylor coefficient `c_k^[q](a)` of the LHP floor over `ℬ_q'''(R, a)`. -/
noncomputable def lhpSurplusCoeff (q k : ℕ) (a : ℝ) : ℝ :=
  ((k + 1 : ℕ) * (k + 2 : ℕ) : ℝ) * a ^ (k + 3) -
    (if k = 0 then a ^ 2 * (1 - 2 * a) else 0) -
    fredholmTaylorCoeff q (k + 3) a / (Nat.factorial k : ℝ)

/-- **Theorem 2.2(2) (`q = 3`, `Ext #3`):**
    `0 ≤ c_k^[3](a)` for ALL `k : ℕ` and ALL `a ∈ [1/3, 1/2]`. -/
theorem lhpSurplusCoeff_q3_nonneg (k : ℕ) {a : ℝ} (ha1 : 1 / 3 ≤ a) (ha2 : a ≤ 1 / 2) :
    0 ≤ lhpSurplusCoeff 3 k a := by
  let u : ℝ := 3 - 6 * a
  let t : ℝ := 6 * a - 2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  cases k with
  | zero =>
      unfold lhpSurplusCoeff fredholmTaylorCoeff
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.choose]
      have hbern : 2 * a ^ 3 - a ^ 2 * (1 - 2 * a) -
            -(3 * a - 1) * (1 - 3 * (1 - a) + 3 * (1 - 2 * a)) =
          (1 / 27 : ℝ) * u ^ 3 + (2 / 9 : ℝ) * u ^ 2 * t + (1 / 6 : ℝ) * u * t ^ 2 := by
        dsimp [u, t]; ring
      linarith [hbern, show 0 ≤ (1 / 27 : ℝ) * u ^ 3 + (2 / 9 : ℝ) * u ^ 2 * t +
        (1 / 6 : ℝ) * u * t ^ 2 by positivity]
  | succ k1 =>
      cases k1 with
      | zero =>
          unfold lhpSurplusCoeff fredholmTaylorCoeff
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          norm_num [Nat.choose]
          have hbern : 6 * a ^ 4 - -(4 * a - 1) * (1 - 4 * (1 - a) ^ 2 + 6 * (1 - 2 * a) ^ 2) =
              (1 / 27 : ℝ) * u ^ 4 + (2 / 27 : ℝ) * u ^ 3 * t +
              (1 / 3 : ℝ) * u * t ^ 3 + (3 / 8 : ℝ) * t ^ 4 := by
            dsimp [u, t]; ring
          linarith [hbern, show 0 ≤ (1 / 27 : ℝ) * u ^ 4 + (2 / 27 : ℝ) * u ^ 3 * t +
            (1 / 3 : ℝ) * u * t ^ 3 + (3 / 8 : ℝ) * t ^ 4 by positivity]
      | succ k2 =>
          cases k2 with
          | zero =>
              unfold lhpSurplusCoeff fredholmTaylorCoeff
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
              norm_num [Nat.choose, Nat.factorial]
              have hbern : 12 * a ^ 5 -
                    -(5 * a - 1) * (1 - 5 * (1 - a) ^ 3 + 10 * (1 - 2 * a) ^ 3) / 2 =
                  (1 / 81 : ℝ) * u ^ 5 + (5 / 36 : ℝ) * u ^ 4 * t +
                  (5 / 6 : ℝ) * u ^ 3 * t ^ 2 + (25 / 12 : ℝ) * u ^ 2 * t ^ 3 +
                  (65 / 32 : ℝ) * u * t ^ 4 + (21 / 32 : ℝ) * t ^ 5 := by
                dsimp [u, t]; ring
              linarith [hbern, show 0 ≤ (1 / 81 : ℝ) * u ^ 5 + (5 / 36 : ℝ) * u ^ 4 * t +
                (5 / 6 : ℝ) * u ^ 3 * t ^ 2 + (25 / 12 : ℝ) * u ^ 2 * t ^ 3 +
                (65 / 32 : ℝ) * u * t ^ 4 + (21 / 32 : ℝ) * t ^ 5 by positivity]
          | succ k3 =>
              unfold lhpSurplusCoeff
              simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
              have htail := fredholmTaylorCoeff_q3_tail_nonpos (j := k3 + 6) (by omega) ha1 ha2
              have hfac : (0 : ℝ) < (Nat.factorial (k3 + 3) : ℝ) := by positivity
              have hdiv : fredholmTaylorCoeff 3 (k3 + 6) a / (Nat.factorial (k3 + 3) : ℝ) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg htail hfac.le
              have hlead : 0 ≤ (((k3 + 4 : ℕ) : ℝ) * ((k3 + 5 : ℕ) : ℝ)) * a ^ (k3 + 6) := by
                positivity
              linarith

/-- **Theorem 2.2(2) (`q = 4`, `Ext #3`):**
    `0 ≤ c_k^[4](a)` for ALL `k : ℕ` and ALL `a ∈ [1/4, 1/3]`. -/
theorem lhpSurplusCoeff_q4_nonneg (k : ℕ) {a : ℝ} (ha1 : 1 / 4 ≤ a) (ha2 : a ≤ 1 / 3) :
    0 ≤ lhpSurplusCoeff 4 k a := by
  let u : ℝ := 4 - 12 * a
  let t : ℝ := 12 * a - 3
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  cases k with
  | zero =>
      unfold lhpSurplusCoeff fredholmTaylorCoeff
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.choose]
      have hbern : 2 * a ^ 3 - a ^ 2 * (1 - 2 * a) -
            -(3 * a - 1) * (1 - 3 * (1 - a) + 3 * (1 - 2 * a) - (1 - 3 * a)) =
          a ^ 2 * (4 * a - 1) := by ring
      linarith [hbern, show 0 ≤ a ^ 2 * (4 * a - 1) by nlinarith [sq_nonneg a]]
  | succ k1 =>
      cases k1 with
      | zero =>
          unfold lhpSurplusCoeff fredholmTaylorCoeff
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          norm_num [Nat.choose]
          have hbern : 6 * a ^ 4 -
                -(4 * a - 1) * (1 - 4 * (1 - a) ^ 2 + 6 * (1 - 2 * a) ^ 2 - 4 * (1 - 3 * a) ^ 2) =
              (3 / 128 : ℝ) * u ^ 4 + (1 / 8 : ℝ) * u ^ 3 * t + (1 / 4 : ℝ) * u ^ 2 * t ^ 2 +
              (5 / 27 : ℝ) * u * t ^ 3 + (1 / 27 : ℝ) * t ^ 4 := by
            dsimp [u, t]; ring
          linarith [hbern, show 0 ≤ (3 / 128 : ℝ) * u ^ 4 + (1 / 8 : ℝ) * u ^ 3 * t +
            (1 / 4 : ℝ) * u ^ 2 * t ^ 2 + (5 / 27 : ℝ) * u * t ^ 3 + (1 / 27 : ℝ) * t ^ 4 by positivity]
      | succ k2 =>
          cases k2 with
          | zero =>
              unfold lhpSurplusCoeff fredholmTaylorCoeff
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
              norm_num [Nat.choose, Nat.factorial]
              have hbern : 12 * a ^ 5 -
                    -(5 * a - 1) * (1 - 5 * (1 - a) ^ 3 + 10 * (1 - 2 * a) ^ 3 - 10 * (1 - 3 * a) ^ 3) / 2 =
                  (5 / 512 : ℝ) * u ^ 5 + (85 / 1536 : ℝ) * u ^ 4 * t +
                  (5 / 48 : ℝ) * u ^ 3 * t ^ 2 + (5 / 72 : ℝ) * u ^ 2 * t ^ 3 +
                  (5 / 216 : ℝ) * u * t ^ 4 + (1 / 81 : ℝ) * t ^ 5 := by
                dsimp [u, t]; ring
              linarith [hbern, show 0 ≤ (5 / 512 : ℝ) * u ^ 5 + (85 / 1536 : ℝ) * u ^ 4 * t +
                (5 / 48 : ℝ) * u ^ 3 * t ^ 2 + (5 / 72 : ℝ) * u ^ 2 * t ^ 3 +
                (5 / 216 : ℝ) * u * t ^ 4 + (1 / 81 : ℝ) * t ^ 5 by positivity]
          | succ k3 =>
              cases k3 with
              | zero =>
                  unfold lhpSurplusCoeff fredholmTaylorCoeff
                  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
                  norm_num [Nat.choose, Nat.factorial]
                  have hbern : 20 * a ^ 6 -
                        -(6 * a - 1) * (1 - 6 * (1 - a) ^ 4 + 15 * (1 - 2 * a) ^ 4 - 20 * (1 - 3 * a) ^ 4) / 6 =
                      (5 / 3072 : ℝ) * u ^ 6 + (13 / 1536 : ℝ) * u ^ 5 * t +
                      (5 / 256 : ℝ) * u ^ 4 * t ^ 2 + (5 / 108 : ℝ) * u ^ 3 * t ^ 3 +
                      (5 / 54 : ℝ) * u ^ 2 * t ^ 4 + (7 / 81 : ℝ) * u * t ^ 5 +
                      (20 / 729 : ℝ) * t ^ 6 := by
                    dsimp [u, t]; ring
                  linarith [hbern, show 0 ≤ (5 / 3072 : ℝ) * u ^ 6 + (13 / 1536 : ℝ) * u ^ 5 * t +
                    (5 / 256 : ℝ) * u ^ 4 * t ^ 2 + (5 / 108 : ℝ) * u ^ 3 * t ^ 3 +
                    (5 / 54 : ℝ) * u ^ 2 * t ^ 4 + (7 / 81 : ℝ) * u * t ^ 5 +
                    (20 / 729 : ℝ) * t ^ 6 by positivity]
              | succ k4 =>
                  cases k4 with
                  | zero =>
                      unfold lhpSurplusCoeff fredholmTaylorCoeff
                      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
                      norm_num [Nat.choose, Nat.factorial]
                      have hbern : 30 * a ^ 7 -
                            -(7 * a - 1) * (1 - 7 * (1 - a) ^ 5 + 21 * (1 - 2 * a) ^ 5 - 35 * (1 - 3 * a) ^ 5) / 24 =
                          (5 / 8192 : ℝ) * u ^ 7 + (35 / 4608 : ℝ) * u ^ 6 * t +
                          (175 / 4096 : ℝ) * u ^ 5 * t ^ 2 + (455 / 3456 : ℝ) * u ^ 4 * t ^ 3 +
                          (595 / 2592 : ℝ) * u ^ 3 * t ^ 4 + (385 / 1728 : ℝ) * u ^ 2 * t ^ 5 +
                          (245 / 2187 : ℝ) * u * t ^ 6 + (50 / 2187 : ℝ) * t ^ 7 := by
                        dsimp [u, t]; ring
                      linarith [hbern, show 0 ≤ (5 / 8192 : ℝ) * u ^ 7 + (35 / 4608 : ℝ) * u ^ 6 * t +
                        (175 / 4096 : ℝ) * u ^ 5 * t ^ 2 + (455 / 3456 : ℝ) * u ^ 4 * t ^ 3 +
                        (595 / 2592 : ℝ) * u ^ 3 * t ^ 4 + (385 / 1728 : ℝ) * u ^ 2 * t ^ 5 +
                        (245 / 2187 : ℝ) * u * t ^ 6 + (50 / 2187 : ℝ) * t ^ 7 by positivity]
                  | succ k5 =>
                      unfold lhpSurplusCoeff
                      simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
                      have htail := fredholmTaylorCoeff_q4_tail_nonpos (j := k5 + 8) (by omega) ha1 ha2
                      have hfac : (0 : ℝ) < (Nat.factorial (k5 + 5) : ℝ) := by positivity
                      have hdiv : fredholmTaylorCoeff 4 (k5 + 8) a / (Nat.factorial (k5 + 5) : ℝ) ≤ 0 :=
                        div_nonpos_of_nonpos_of_nonneg htail hfac.le
                      have hlead : 0 ≤ (((k5 + 6 : ℕ) : ℝ) * ((k5 + 7 : ℕ) : ℝ)) * a ^ (k5 + 8) := by
                        positivity
                      linarith

/-! ### Part 3 — Riccati All-`k` HS Lyapunov Identity & Bilateral Accretive Congruence
    (`Ext #3` Thms 3.1(3), 3.2) -/

/-- Squared Frobenius / Hilbert–Schmidt norm `‖M‖_F² = ∑_{i,j} M_{ij}²`. -/
def frobNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2

/-- Frobenius inner product `⟨M, N⟩_F = ∑_{i,j} M_{ij} N_{ij}`. -/
def frobInner {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, M i j * N i j

/-- For any Euclidean contraction `A`, `‖A^{k+1}‖_F² ≤ ‖A^k‖_F²` for all `k`. -/
theorem contraction_pow_frobNormSq_anti {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ v : Fin n → ℝ, ∑ i : Fin n, (A.mulVec v i) ^ 2 ≤ ∑ i : Fin n, (v i) ^ 2)
    (k : ℕ) : frobNormSq (A ^ (k + 1)) ≤ frobNormSq (A ^ k) := by
  unfold frobNormSq
  rw [pow_succ']
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hA (fun i => (A ^ k) i j)
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- **Theorem 3.1(3) (`Ext #3`) — Riccati All-`k` Hilbert–Schmidt Lyapunov Identity:**
    `2 k ⟨A^k, A^{k+1} - A^k⟩_F = -k ‖A^k - A^{k+1}‖_F² - k (‖A^k‖_F² - ‖A^{k+1}‖_F²) ≤ 0`. -/
theorem riccati_allK_hs_lyapunov_nonpos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (2 * (k : ℝ) * frobInner (A ^ k) (A ^ (k + 1) - A ^ k) =
      -(k : ℝ) * frobNormSq (A ^ k - A ^ (k + 1)) -
      (k : ℝ) * (frobNormSq (A ^ k) - frobNormSq (A ^ (k + 1)))) ∧
    ((∀ v : Fin n → ℝ, ∑ i : Fin n, (A.mulVec v i) ^ 2 ≤ ∑ i : Fin n, (v i) ^ 2) →
      2 * (k : ℝ) * frobInner (A ^ k) (A ^ (k + 1) - A ^ k) ≤ 0) := by
  have hid : 2 * frobInner (A ^ k) (A ^ (k + 1) - A ^ k) =
      -frobNormSq (A ^ k - A ^ (k + 1)) - (frobNormSq (A ^ k) - frobNormSq (A ^ (k + 1))) := by
    unfold frobInner frobNormSq
    rw [Finset.mul_sum]
    have hR : -(∑ i : Fin n, ∑ j : Fin n, ((A ^ k - A ^ (k + 1)) i j) ^ 2) -
          ((∑ i : Fin n, ∑ j : Fin n, ((A ^ k) i j) ^ 2) -
           (∑ i : Fin n, ∑ j : Fin n, ((A ^ (k + 1)) i j) ^ 2)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (-(((A ^ k - A ^ (k + 1)) i j) ^ 2) - (((A ^ k) i j) ^ 2 - ((A ^ (k + 1)) i j) ^ 2)) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    rw [hR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply]; ring
  have hmain : 2 * (k : ℝ) * frobInner (A ^ k) (A ^ (k + 1) - A ^ k) =
      -(k : ℝ) * frobNormSq (A ^ k - A ^ (k + 1)) -
      (k : ℝ) * (frobNormSq (A ^ k) - frobNormSq (A ^ (k + 1))) := by
    linear_combination (k : ℝ) * hid
  refine ⟨hmain, fun hA => ?_⟩
  rw [hmain]
  have hsq : 0 ≤ frobNormSq (A ^ k - A ^ (k + 1)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hanti := contraction_pow_frobNormSq_anti A hA k
  nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]

/-- **Theorem 3.2 (`Ext #3`) — Exact Bilateral Accretive Resolvent Congruence:**
    If `(1 + z • M) * Inv = 1` and `Inv * (1 + z • M) = 1`, then for `N = M * Inv`,
    `N + Nᵀ = Invᵀ * ((M + Mᵀ) + (2 z) • (Mᵀ * M)) * Inv`. -/
theorem bilateral_accretive_resolvent_congruence {n : ℕ}
    (M Inv : Matrix (Fin n) (Fin n) ℝ) (z : ℝ)
    (hR : (1 + z • M) * Inv = 1) (hL : Inv * (1 + z • M) = 1) :
    let N := M * Inv
    N + N.transpose =
      Inv.transpose * ((M + M.transpose) + (2 * z) • (M.transpose * M)) * Inv := by
  intro N
  have hmid : (M + M.transpose) + (2 * z) • (M.transpose * M) =
      (1 + z • M).transpose * M + M.transpose * (1 + z • M) := by
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hLt : Inv.transpose * (1 + z • M).transpose = 1 := by
    have h := congrArg Matrix.transpose hR
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using h
  have _ := hL
  rw [hmid, Matrix.mul_add, Matrix.add_mul]
  calc N + N.transpose
      = (Inv.transpose * (1 + z • M).transpose) * (M * Inv) +
          (Inv.transpose * M.transpose) * ((1 + z • M) * Inv) := by
          rw [hLt, hR, Matrix.one_mul, Matrix.mul_one]
          congr 1; simp only [N, Matrix.transpose_mul]
    _ = Inv.transpose * ((1 + z • M).transpose * M) * Inv +
          Inv.transpose * (M.transpose * (1 + z • M)) * Inv := by
          simp only [Matrix.mul_assoc]

/-! ### Part 4 — Binary-Only Analytic Resolvent Separation Suite `R4a`–`R4d`
    (`Ext #3` Thms 4.1–4.4) -/

/-- Fractionality defect `ℱ_bin(C, x) = ∑_{i,j} x_i x_j C_{ij} (1 - C_{ij})`. -/
def fractionalityDefect {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * x j * C i j * (1 - C i j)

/-- **Theorem 4.1 (`R4a`, `Ext #3`) — Exact Binary Norm Conservation & Fractionality Defect:** -/
theorem binary_norm_conservation_defect {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : ∀ i : Fin n, 0 ≤ x i) :
    (∑ i : Fin n, ∑ j : Fin n, (Real.sqrt (x i) * C i j * Real.sqrt (x j)) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, x i * C i j * x j) - fractionalityDefect C x) ∧
    ((∀ i j : Fin n, C i j = 0 ∨ C i j = 1) → fractionalityDefect C x = 0) := by
  constructor
  · unfold fractionalityDefect
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : (Real.sqrt (x i) * C i j * Real.sqrt (x j)) ^ 2 = x i * x j * (C i j) ^ 2 := by
      calc (Real.sqrt (x i) * C i j * Real.sqrt (x j)) ^ 2
          = (Real.sqrt (x i)) ^ 2 * (Real.sqrt (x j)) ^ 2 * (C i j) ^ 2 := by ring
        _ = x i * x j * (C i j) ^ 2 := by rw [Real.sq_sqrt (hx i), Real.sq_sqrt (hx j)]
    rw [hsq]; ring
  · intro hbin
    unfold fractionalityDefect
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rcases hbin i j with h | h <;> simp [h]

private lemma weighted_cauchy_schwarz_on {α : Type*} (S : Finset α)
    (μ f : α → ℝ) (hμ : ∀ p ∈ S, 0 ≤ μ p) :
    (∑ p ∈ S, μ p * f p) ^ 2 ≤ (∑ p ∈ S, μ p) * (∑ p ∈ S, μ p * (f p) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p => Real.sqrt (μ p)) (fun p => Real.sqrt (μ p) * f p)
  have hL : ∀ p ∈ S, Real.sqrt (μ p) * (Real.sqrt (μ p) * f p) = μ p * f p := fun p hp => by
    rw [← mul_assoc, Real.mul_self_sqrt (hμ p hp)]
  have hA : ∀ p ∈ S, (Real.sqrt (μ p)) ^ 2 = μ p := fun p hp => Real.sq_sqrt (hμ p hp)
  have hB : ∀ p ∈ S, (Real.sqrt (μ p) * f p) ^ 2 = μ p * (f p) ^ 2 := fun p hp => by
    rw [mul_pow, Real.sq_sqrt (hμ p hp)]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hA, Finset.sum_congr rfl hB] at h
  exact h

/-- **Theorem 4.2 (`R4b`, `Ext #3`) — Unconditional All-`R` 2-Sector Binary Resolvent HS Bound:** -/
theorem binary_two_sector_resolvent_hs_bound {n : ℕ} (D : OrientedDigraph n)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (K_R : Matrix (Fin n) (Fin n) ℝ) (hK : ∀ i j : Fin n, D.adjMat i j ≤ K_R i j)
    (ha_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j)
    (ha_lt : ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j < 1) :
    let abar := ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j
    let S := ∑ i : Fin n, ∑ j : Fin n, x i * K_R i j * x j
    let α := ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * K_R i j * x j
    abar ≤ α ∧
    S ^ 2 + (abar / (1 - abar)) * (max (1 - S) 0) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, x i * x j * (K_R i j) ^ 2 := by
  intro abar S α
  have hα_ge : abar ≤ α :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      have h1 : x i * D.adjMat i j * x j = x i * x j * D.adjMat i j := by ring
      have h2 : x i * D.adjMat i j * K_R i j * x j = x i * x j * (D.adjMat i j * K_R i j) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx_nn i) (hx_nn j))
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]
      by_cases ha : D.adj i j = true
      · have hle := hK i j; simp only [OrientedDigraph.adjMat, Matrix.of_apply, ha, ↓reduceIte] at hle
        simp [ha, hle]
      · simp [ha]
  let P : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))
  let 𝒜 := P.filter fun p => D.adj p.1 p.2 = true
  let 𝒜c := P.filter fun p => ¬D.adj p.1 p.2 = true
  let μ : Fin n × Fin n → ℝ := fun p => x p.1 * x p.2
  have hμ_nn : ∀ p ∈ P, 0 ≤ μ p := fun p _ => mul_nonneg (hx_nn p.1) (hx_nn p.2)
  have hsumP : ∑ p ∈ P, μ p = 1 := by
    dsimp [P, μ]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hx_sum, mul_one, hx_sum]
  have hμA : ∑ p ∈ 𝒜, μ p = abar := by
    dsimp [𝒜, abar, P, μ]; rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
  have hμAc : ∑ p ∈ 𝒜c, μ p = 1 - abar := by
    have hsp := Finset.sum_filter_add_sum_filter_not P (fun p => D.adj p.1 p.2 = true) μ
    change ∑ p ∈ 𝒜, μ p + ∑ p ∈ 𝒜c, μ p = ∑ p ∈ P, μ p at hsp
    linarith
  have hKA : ∑ p ∈ 𝒜, μ p * K_R p.1 p.2 = α := by
    dsimp [𝒜, α, P, μ]; rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
  have hKAc : ∑ p ∈ 𝒜c, μ p * K_R p.1 p.2 = S - α := by
    have hsp := Finset.sum_filter_add_sum_filter_not P (fun p => D.adj p.1 p.2 = true)
      (fun p => μ p * K_R p.1 p.2)
    have htot : ∑ p ∈ P, μ p * K_R p.1 p.2 = S := by
      dsimp [P, μ, S]; rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change ∑ p ∈ 𝒜, μ p * K_R p.1 p.2 + ∑ p ∈ 𝒜c, μ p * K_R p.1 p.2 = ∑ p ∈ P, μ p * K_R p.1 p.2 at hsp
    linarith
  have hcs1 : α ^ 2 / abar ≤ ∑ p ∈ 𝒜, μ p * (K_R p.1 p.2) ^ 2 := by
    have h := weighted_cauchy_schwarz_on 𝒜 μ (fun p => K_R p.1 p.2)
      (fun p hp => hμ_nn p (Finset.mem_filter.mp hp).1)
    rw [hKA, hμA] at h; exact (div_le_iff₀ ha_pos).mpr (by linarith)
  have hcs2 : (S - α) ^ 2 / (1 - abar) ≤ ∑ p ∈ 𝒜c, μ p * (K_R p.1 p.2) ^ 2 := by
    have h := weighted_cauchy_schwarz_on 𝒜c μ (fun p => K_R p.1 p.2)
      (fun p hp => hμ_nn p (Finset.mem_filter.mp hp).1)
    rw [hKAc, hμAc] at h; exact (div_le_iff₀ (by linarith : 0 < 1 - abar)).mpr (by linarith)
  have htot2 : ∑ p ∈ 𝒜, μ p * (K_R p.1 p.2) ^ 2 + ∑ p ∈ 𝒜c, μ p * (K_R p.1 p.2) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, x i * x j * (K_R i j) ^ 2 := by
    have hsp := Finset.sum_filter_add_sum_filter_not P (fun p => D.adj p.1 p.2 = true)
      (fun p => μ p * (K_R p.1 p.2) ^ 2)
    change ∑ p ∈ 𝒜, _ + ∑ p ∈ 𝒜c, _ = ∑ p ∈ P, _ at hsp
    rw [hsp]; dsimp [P, μ]; rw [Fintype.sum_prod_type]
  have hident : α ^ 2 / abar + (S - α) ^ 2 / (1 - abar) =
      S ^ 2 + (α - abar * S) ^ 2 / (abar * (1 - abar)) := by
    have h1 : abar ≠ 0 := ha_pos.ne'
    have h2 : 1 - abar ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hlower : S ^ 2 + (abar / (1 - abar)) * (max (1 - S) 0) ^ 2 ≤
      S ^ 2 + (α - abar * S) ^ 2 / (abar * (1 - abar)) := by
    have h1a : 0 < 1 - abar := by linarith
    by_cases hS : S ≤ 1
    · rw [max_eq_left (by linarith)]
      have hge : abar * (1 - S) ≤ α - abar * S := by linarith
      have hsq : (abar * (1 - S)) ^ 2 ≤ (α - abar * S) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) hge 2
      have hrew : (abar / (1 - abar)) * (1 - S) ^ 2 =
          (abar * (1 - S)) ^ 2 / (abar * (1 - abar)) := by
        field_simp [ha_pos.ne', h1a.ne']
      rw [hrew]; linarith [div_le_div_of_nonneg_right hsq (mul_pos ha_pos h1a).le]
    · rw [max_eq_right (by linarith), zero_pow (by norm_num), mul_zero, add_zero]
      linarith [div_nonneg (sq_nonneg (α - abar * S)) (mul_pos ha_pos h1a).le]
  exact ⟨hα_ge, by linarith⟩

/-- **Theorem 4.3 (`R4c`, `Ext #3`) — 3-Sector Binary `QFree(3)` Resolvent-Trace Coupling Inequality:**
    On any `QFree(3)` digraph, `A_{ij} = 1 → (A²)_{ji} = 0`, and for arbitrary probability weights `x`
    with `0 < ā < 1/2` and any `K_R ≥ A`, `α² / ā + β² / ā + (S - α - β)² / (1 - 2 ā) ≤ ∑ x_i x_j (K_R)_{ij}²`. -/
theorem binary_qfree3_three_sector_trace_bound {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (K_R : Matrix (Fin n) (Fin n) ℝ)
    (ha_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j)
    (ha_lt : ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j < 1 / 2) :
    (∀ i j : Fin n, D.adjMat i j = 1 → (D.adjMat * D.adjMat) j i = 0) ∧
    (let abar := ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j
     let α := ∑ i : Fin n, ∑ j : Fin n, x i * x j * D.adjMat i j * K_R i j
     let β := ∑ i : Fin n, ∑ j : Fin n, x i * x j * D.adjMat j i * K_R i j
     let S := ∑ i : Fin n, ∑ j : Fin n, x i * x j * K_R i j
     α ^ 2 / abar + β ^ 2 / abar + (S - α - β) ^ 2 / (1 - 2 * abar) ≤
       ∑ i : Fin n, ∑ j : Fin n, x i * x j * (K_R i j) ^ 2) := by
  constructor
  · intro i j hij
    have hij' : D.adj i j = true := by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply] at hij
      by_contra h; simp [h] at hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [OrientedDigraph.adjMat, Matrix.of_apply]
    by_cases hjk : D.adj j k = true
    · by_cases hki : D.adj k i = true
      · exact absurd ⟨3, by omega, by omega, i, j, hij', k, hjk, i, hki, rfl⟩ hfree
      · simp [hki]
    · simp [hjk]
  · intro abar α β S
    let P : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))
    let 𝒜 := P.filter fun p => D.adj p.1 p.2 = true
    let 𝒜t := P.filter fun p => D.adj p.2 p.1 = true
    let 𝒢 := P.filter fun p => ¬D.adj p.1 p.2 = true ∧ ¬D.adj p.2 p.1 = true
    let μ : Fin n × Fin n → ℝ := fun p => x p.1 * x p.2
    have hμ_nn : ∀ p ∈ P, 0 ≤ μ p := fun p _ => mul_nonneg (hx_nn p.1) (hx_nn p.2)
    have hdisj1 : Disjoint 𝒜 𝒜t := Finset.disjoint_left.mpr fun p h1 h2 => by
      have ha1 := (Finset.mem_filter.mp h1).2
      have ha2 := (Finset.mem_filter.mp h2).2
      rw [D.antisymm p.1 p.2 ha1] at ha2; cases ha2
    have hdisj2 : Disjoint (𝒜 ∪ 𝒜t) 𝒢 := Finset.disjoint_left.mpr fun p h1 h2 => by
      have hg := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hg.1 (Finset.mem_filter.mp h).2
      · exact hg.2 (Finset.mem_filter.mp h).2
    have hpart : 𝒜 ∪ 𝒜t ∪ 𝒢 = P := by
      ext p; simp only [𝒜, 𝒜t, 𝒢, Finset.mem_union, Finset.mem_filter]
      tauto
    have hsplit : ∀ f : Fin n × Fin n → ℝ,
        ∑ p ∈ 𝒜, f p + ∑ p ∈ 𝒜t, f p + ∑ p ∈ 𝒢, f p = ∑ p ∈ P, f p := fun f => by
      rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hpart]
    have hμA : ∑ p ∈ 𝒜, μ p = abar := by
      dsimp [𝒜, abar, P, μ]; rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    have hμAt : ∑ p ∈ 𝒜t, μ p = abar := by
      dsimp [𝒜t, abar, P, μ]; rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    have hsumP : ∑ p ∈ P, μ p = 1 := by
      dsimp [P, μ]; rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hx_sum, mul_one, hx_sum]
    have hμG : ∑ p ∈ 𝒢, μ p = 1 - 2 * abar := by linarith [hsplit μ]
    have hKA : ∑ p ∈ 𝒜, μ p * K_R p.1 p.2 = α := by
      dsimp [𝒜, α, P, μ]; rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    have hKAt : ∑ p ∈ 𝒜t, μ p * K_R p.1 p.2 = β := by
      dsimp [𝒜t, β, P, μ]; rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    have hSP : ∑ p ∈ P, μ p * K_R p.1 p.2 = S := by
      dsimp [P, μ, S]; rw [Fintype.sum_prod_type]
    have hKG : ∑ p ∈ 𝒢, μ p * K_R p.1 p.2 = S - α - β := by
      linarith [hsplit (fun p => μ p * K_R p.1 p.2)]
    have hcsA : α ^ 2 / abar ≤ ∑ p ∈ 𝒜, μ p * (K_R p.1 p.2) ^ 2 := by
      have h := weighted_cauchy_schwarz_on 𝒜 μ (fun p => K_R p.1 p.2)
        (fun p hp => hμ_nn p (Finset.mem_filter.mp hp).1)
      rw [hKA, hμA] at h; exact (div_le_iff₀ ha_pos).mpr (by linarith)
    have hcsAt : β ^ 2 / abar ≤ ∑ p ∈ 𝒜t, μ p * (K_R p.1 p.2) ^ 2 := by
      have h := weighted_cauchy_schwarz_on 𝒜t μ (fun p => K_R p.1 p.2)
        (fun p hp => hμ_nn p (Finset.mem_filter.mp hp).1)
      rw [hKAt, hμAt] at h; exact (div_le_iff₀ ha_pos).mpr (by linarith)
    have hcsG : (S - α - β) ^ 2 / (1 - 2 * abar) ≤ ∑ p ∈ 𝒢, μ p * (K_R p.1 p.2) ^ 2 := by
      have h := weighted_cauchy_schwarz_on 𝒢 μ (fun p => K_R p.1 p.2)
        (fun p hp => hμ_nn p (Finset.mem_filter.mp hp).1)
      rw [hKG, hμG] at h; exact (div_le_iff₀ (by linarith : 0 < 1 - 2 * abar)).mpr (by linarith)
    have htot := hsplit (fun p => μ p * (K_R p.1 p.2) ^ 2)
    have htot' : ∑ p ∈ P, μ p * (K_R p.1 p.2) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, x i * x j * (K_R i j) ^ 2 := by
      dsimp [P, μ]; rw [Fintype.sum_prod_type]
    linarith

/-- **Theorem 4.4 (`R4d`, `Ext #3`) — All-`m` Binary `QFree(2m)` Oriented-Reachability Compression:** -/
theorem binary_qfree2m_oriented_reachability_compression {n m : ℕ} (_hm : 1 ≤ m)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe (2 * m))
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (hx_sq_lt : ∑ i : Fin n, (x i) ^ 2 < 1)
    (R : ℝ) (hR : 0 ≤ R) :
    let Mt : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Real.sqrt (x i) * D.adjMat i j * Real.sqrt (x j)
    let Tm : Matrix (Fin n) (Fin n) ℝ := ∑ k ∈ Finset.range m, R ^ k • Mt ^ (k + 1)
    let Sk : ℕ → ℝ := fun k => ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (x i) * ((Mt ^ (k + 1)) i j) * Real.sqrt (x j)
    (2 / (1 - ∑ i : Fin n, (x i) ^ 2)) * (∑ k ∈ Finset.range m, R ^ k * Sk k) ^ 2 ≤ frobNormSq Tm ∧
    (∀ M_R : Matrix (Fin n) (Fin n) ℝ, (∀ i j : Fin n, Tm i j ≤ M_R i j) →
      frobNormSq Tm ≤ frobNormSq M_R) := by
  intro Mt Tm Sk
  have hMt_nn : ∀ i j : Fin n, 0 ≤ Mt i j := fun i j =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (D.adjMat_nonneg i j)) (Real.sqrt_nonneg _)
  have hpow_nn : ∀ k i j, 0 ≤ (Mt ^ k) i j := by
    intro k; induction k with
    | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
        intro i j; rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun t _ => mul_nonneg (ih i t) (hMt_nn t j)
  have hpow_supp : ∀ k i j, (Mt ^ k) i j ≠ 0 → D.hasWalk k i j := by
    intro k; induction k with
    | zero =>
        intro i j hne
        simp only [pow_zero, Matrix.one_apply] at hne
        by_contra h; exact hne (by simp [show i ≠ j from h])
    | succ k ih =>
        intro i j hne
        rw [pow_succ', Matrix.mul_apply] at hne
        obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have h1 : Mt i t ≠ 0 := left_ne_zero_of_mul ht
        have h2 : (Mt ^ k) t j ≠ 0 := right_ne_zero_of_mul ht
        have hadj : D.adj i t = true := by
          simp only [Mt, OrientedDigraph.adjMat, Matrix.of_apply] at h1
          by_contra hn; simp [hn] at h1
        exact ⟨t, hadj, ih t j h2⟩
  have hTm_nn : ∀ i j : Fin n, 0 ≤ Tm i j := fun i j => by
    simp only [Tm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hR k) (hpow_nn (k + 1) i j)
  have hTm_supp : ∀ i j : Fin n, Tm i j ≠ 0 → D.cumBall m i j = true := by
    intro i j hne
    simp only [Tm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hne
    obtain ⟨k, hk, hkn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hpow : (Mt ^ (k + 1)) i j ≠ 0 := right_ne_zero_of_mul hkn
    exact (D.cumBall_eq_true_iff m i j).mpr
      ⟨k + 1, by omega, by have := Finset.mem_range.mp hk; omega, hpow_supp (k + 1) i j hpow⟩
  let P : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))
  let Hm := P.filter fun p => D.cumBall m p.1 p.2 = true
  let Hmt := P.filter fun p => D.cumBall m p.2 p.1 = true
  let Diag := P.filter fun p => p.1 = p.2
  have hdisj1 : Disjoint Hm Hmt := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨t1, ht1a, ht1b, hw1⟩ := (D.cumBall_eq_true_iff m p.1 p.2).mp (Finset.mem_filter.mp h1).2
    obtain ⟨t2, ht2a, ht2b, hw2⟩ := (D.cumBall_eq_true_iff m p.2 p.1).mp (Finset.mem_filter.mp h2).2
    exact hfree ⟨t1 + t2, by omega, by omega, p.1, D.hasWalk_trans hw1 hw2⟩
  have hdisj2 : Disjoint (Hm ∪ Hmt) Diag := Finset.disjoint_left.mpr fun p h1 h2 => by
    have heq := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · have hb := (Finset.mem_filter.mp h).2; rw [heq] at hb
      obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff m p.2 p.2).mp hb
      exact hfree ⟨t, ht1, by omega, p.2, hw⟩
    · have hb := (Finset.mem_filter.mp h).2; rw [heq] at hb
      obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff m p.2 p.2).mp hb
      exact hfree ⟨t, ht1, by omega, p.2, hw⟩
  let μ : Fin n × Fin n → ℝ := fun p => x p.1 * x p.2
  have hμ_nn : ∀ p : Fin n × Fin n, 0 ≤ μ p := fun p => mul_nonneg (hx_nn p.1) (hx_nn p.2)
  have hμ_sum : ∑ p ∈ P, μ p = 1 := by
    dsimp [P, μ]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hx_sum, mul_one, hx_sum]
  have hμ_diag : ∑ p ∈ Diag, μ p = ∑ i : Fin n, (x i) ^ 2 := by
    dsimp [Diag, P, μ]; rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hμ_eq : ∑ p ∈ Hm, μ p = ∑ p ∈ Hmt, μ p := by
    dsimp [Hm, Hmt, P, μ]
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hμ_bound : 2 * ∑ p ∈ Hm, μ p ≤ 1 - ∑ i : Fin n, (x i) ^ 2 := by
    have hle : ∑ p ∈ (Hm ∪ Hmt) ∪ Diag, μ p ≤ ∑ p ∈ P, μ p :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p _ => by simp [P]) (fun p _ _ => hμ_nn p)
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, hμ_diag, hμ_sum, ← hμ_eq] at hle
    linarith
  have hsum_eq : ∑ k ∈ Finset.range m, R ^ k * Sk k =
      ∑ p ∈ Hm, Real.sqrt (μ p) * Tm p.1 p.2 := by
    calc ∑ k ∈ Finset.range m, R ^ k * Sk k
        = ∑ p ∈ P, Real.sqrt (μ p) * Tm p.1 p.2 := by
            dsimp [P, μ, Sk, Tm]
            rw [Fintype.sum_prod_type]
            simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            trans ∑ i : Fin n, ∑ k ∈ Finset.range m, ∑ j : Fin n,
                Real.sqrt (x i * x j) * (R ^ k * (Mt ^ (k + 1)) i j)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Real.sqrt_mul (hx_nn i)]; ring
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p ∈ Hm, Real.sqrt (μ p) * Tm p.1 p.2 :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => by
              have hnot : D.cumBall m p.1 p.2 ≠ true := fun h =>
                hn (Finset.mem_filter.mpr ⟨hp, h⟩)
              have h0 : Tm p.1 p.2 = 0 := by
                by_contra hne; exact hnot (hTm_supp p.1 p.2 hne)
              change Real.sqrt (μ p) * Tm p.1 p.2 = 0
              rw [h0, mul_zero]).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Hm (fun p => Real.sqrt (μ p)) (fun p => Tm p.1 p.2)
  have hsqμ : ∑ p ∈ Hm, (Real.sqrt (μ p)) ^ 2 = ∑ p ∈ Hm, μ p :=
    Finset.sum_congr rfl fun p _ => Real.sq_sqrt (hμ_nn p)
  have hsqT : ∑ p ∈ Hm, (Tm p.1 p.2) ^ 2 ≤ frobNormSq Tm := by
    unfold frobNormSq
    rw [← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => sq_nonneg _
  rw [hsqμ, ← hsum_eq] at hcs
  have hden_pos : 0 < 1 - ∑ i : Fin n, (x i) ^ 2 := by linarith
  have hμH_nn : 0 ≤ ∑ p ∈ Hm, μ p := Finset.sum_nonneg fun p _ => hμ_nn p
  have hfrob_nn : 0 ≤ frobNormSq Tm :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith [hcs, hsqT, hμ_bound]
  · intro M_R hMR
    unfold frobNormSq
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (hTm_nn i j) (hMR i j) 2

end DATG.Capstone
