import checkpoints.above_diagonal.RelV

/-!
# Analytic & Two-Piece Core-Surplus Tail (`checkpoints/above_diagonal/AnalyticTail.lean`)

Proves `CHdegAt q r` (under strong induction on `r`) for the entire infinite tail above the diagonal:
- `90 ≤ r` (`n ≥ r² - r + 1`),
- `r + 13 ≤ q` (`n ≥ r² + 12r + 1`), and
- `89 * r² < q³`.

Architecture (zero duplicated graph theory — sits directly on `RelV.rampV3_close`):
1. **`dpIter_linear` / `dpRawT1_ge_linear` / `dpMonotoneT1_ge_twoPiece`:** pure-`ℕ` induction
   proving `min t tcap * (r - d) + a * d ≤ dpMonotoneT1 q r d a d t`.
2. **`twoPiecePenalty` / `last_layers_twoPiece` / `bill_two_cases` / `level_margin_twoPiece`:**
   pure-`ℤ` two-piece minorant using `RelV.bill_shift_le`.
3. **`tail_level_close`:** 40-line wrapper calling `RelV.rampV3_close` with `b = k, ds = [d], loss = e`.
4. **`ch_q_ge_232` (`232 ≤ q`):** symbolic `nlinarith` closing ALL `232 ≤ q, r ≤ q`.
5. **`tail_certs_232` (`q < 232`):** fast 1-line `decide +kernel` closing all remaining
   `(q, r)` with `90 ≤ r ∨ r + 13 ≤ q ∨ 89 * r² < q³`.
-/

set_option linter.style.longLine false

namespace LeanCH.AboveDiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-! ### 1. Pure-`ℕ` Two-Piece Core-Surplus Lower Bound on `dpMonotoneT1` -/

private theorem dpIter_linear {q d : ℕ} (d2 : 2 ≤ d) :
    ∀ (steps M_prev M_curr : ℕ),
      M_curr = M_prev + d →
      (steps = 0 ∨ M_curr + (steps - 1) * d + (d - 1) * d ≤ q * d) →
      M_curr + steps * d ≤ dpIter q d steps M_prev M_curr false := by
  intro steps
  induction steps with
  | zero =>
    intro M_prev M_curr _ _
    simp [dpIter]
  | succ s ih =>
    intro M_prev M_curr hdiff hbound
    have hbound' : M_curr + s * d + (d - 1) * d ≤ q * d := by
      rcases hbound with h0 | h1
      · omega
      · simpa using h1
    have hMc_le : M_curr ≤ q * d := by omega
    unfold dpIter
    have hnoexit : ¬ (0 < q ∧ q * d < M_curr) := by omega
    simp only [hnoexit, ↓reduceIte]
    have hstep_eq : dpStep q d M_prev M_curr false = d := by
      apply le_antisymm (dpStep_le_d q d M_prev M_curr false)
      unfold dpStep
      have hMc0 : M_curr ≠ 0 := by omega
      simp only [hMc0, ↓reduceIte]
      have hdM : M_curr - M_prev = d := by omega
      have hcond : M_curr ≤ q * d ∧ 0 < M_curr - M_prev := ⟨hMc_le, by omega⟩
      have hs2_ge : d ≤ if M_curr ≤ q * d ∧ 0 < M_curr - M_prev then
          min d (min (M_curr - M_prev) (1 + (q * d - M_curr) / (M_curr - M_prev))) else 0 := by
        rw [ite_eq_left hcond, hdM]
        have hdiv : d - 1 ≤ (q * d - M_curr) / d :=
          (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
        omega
      exact hs2_ge.trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [hstep_eq]
    have hrec := ih M_curr (M_curr + d) rfl (by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact Or.inl rfl
      · right
        have hmul : (s - 1) * d + d = s * d := by
          conv_rhs => rw [show s = (s - 1) + 1 by omega]
          rw [Nat.add_mul, one_mul]
        omega)
    have hmul : d + s * d = (s + 1) * d := by rw [Nat.add_mul, one_mul]; omega
    omega

theorem dpRawT1_ge_linear {q r d a t : ℕ}
    (d2 : 2 ≤ d) (dr : d ≤ r) (_rq : r ≤ q)
    (hta : t + 1 ≤ a) (hreach : t * (r - d) + (a - 2) * d + d * d ≤ q * d) :
    t * (r - d) + a * d ≤ dpRawT1 q r d a d t := by
  unfold dpRawT1
  have hnot : ¬ a ≤ t := by omega
  simp only [hnot, ↓reduceIte]
  have hstep_le := dpStep_le_d q d (if 1 ≤ t then (t - 1) * r else 0) (t * r) (decide (1 ≤ t))
  have hmax : max (t * r + dpStep q d (if 1 ≤ t then (t - 1) * r else 0) (t * r) (decide (1 ≤ t)))
      (t * r + d) = t * r + d := max_eq_right (Nat.add_le_add_left hstep_le (t * r))
  rw [hmax]
  have htr : t * r = t * (r - d) + t * d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel dr]
  have hlin := dpIter_linear (q := q) d2 (a - (t + 1)) (t * r) (t * r + d) rfl (by
    rcases Nat.eq_zero_or_pos (a - (t + 1)) with hz | hpos
    · exact Or.inl hz
    · right
      have h1 : t * r + d + (a - (t + 1) - 1) * d + (d - 1) * d =
          t * (r - d) + (a - 2) * d + d * d := by
        rw [htr]
        have hsub1 : a - (t + 1) - 1 = a - t - 2 := by omega
        rw [hsub1]
        zify [show 1 ≤ d by omega, show t + 2 ≤ a by omega, show t ≤ a by omega,
          show 2 ≤ a - t by omega, show 2 ≤ a by omega]
        ring
      omega)
  have heq : t * r + d + (a - (t + 1)) * d = t * (r - d) + a * d := by
    rw [htr]
    zify [hta]; ring
  omega

private theorem dpRawT1_le_dpMonotoneT1 (q r d a jg : ℕ) :
    ∀ t, dpRawT1 q r d a jg t ≤ dpMonotoneT1 q r d a jg t
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

theorem dpMonotoneT1_ge_twoPiece {q r d a tcap t : ℕ}
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q)
    (hta : tcap + 1 ≤ a) (hreach : tcap * (r - d) + (a - 2) * d + d * d ≤ q * d) :
    min t tcap * (r - d) + a * d ≤ dpMonotoneT1 q r d a d t := by
  set s := min t tcap with hs_def
  have h1 : s * (r - d) + (a - 2) * d + d * d ≤ q * d := by
    have := Nat.mul_le_mul_right (r - d) (min_le_right t tcap)
    rw [← hs_def] at this; omega
  exact (dpRawT1_ge_linear d2 dr rq (by omega) h1).trans
    ((dpRawT1_le_dpMonotoneT1 q r d a d s).trans
      (dpMonotoneT1_mono_t q r d a d (min_le_left t tcap)))

/-! ### 2. Two-Piece Minorant (`twoPiecePenalty`, `rampBoost`, `last_layers_twoPiece`) -/

def twoPiecePenalty (d R t m1 : ℕ) : ℕ :=
  d * (m1 - 1) * (2 * t - m1) + R * (t - m1) * (t - m1 + 1)

def rampBoost (H : ℤ) (r d tcap k j : ℕ) : ℤ :=
  max 0 (H + ((min (k - j) tcap : ℕ) : ℤ) * ((r : ℤ) - d) - (r : ℤ) * ((k - j : ℕ) : ℤ))

private theorem sum_range_nat_id (n : ℕ) : 2 * ∑ j ∈ range n, j = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h2 : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
      cases m with
      | zero => simp
      | succ m' =>
        have e1 : m' + 1 + 1 - 1 = m' + 1 := by omega
        have e2 : m' + 1 - 1 = m' := by omega
        rw [e1, e2]; ring
    omega

theorem last_layers_twoPiece (H : ℤ) {r d R tcap k t m1 : ℕ}
    (dr : d ≤ r) (rR : r ≤ R) (hm1 : 1 ≤ m1) (hm1t : m1 ≤ t) (htk : t ≤ k)
    (hm1_cap : m1 - 1 ≤ tcap) :
    2 * (t : ℤ) * H - (twoPiecePenalty d R t m1 : ℤ) ≤
      2 * ∑ j ∈ Icc 1 k, rampBoost H r d tcap k j := by
  let g : ℕ → ℤ := fun s => rampBoost H r d tcap k (k - s)
  have hbij : ∑ j ∈ Icc 1 k, rampBoost H r d tcap k j = ∑ s ∈ range k, g s := by
    refine sum_bij (fun j _ => k - j) (fun j hj => mem_range.mpr (by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega))
      (fun a ha b hb hab => by have := (mem_Icc.mp ha).2; have := (mem_Icc.mp hb).2; omega)
      (fun s hs => ⟨k - s, mem_Icc.mpr ⟨by have := mem_range.mp hs; omega, by omega⟩, by have := mem_range.mp hs; omega⟩)
      (fun j hj => by dsimp only [g]; congr 1; have := (mem_Icc.mp hj).2; omega)
  rw [hbij]
  have hpart : ∑ s ∈ range k, g s = (∑ s ∈ range t, g s) + ∑ s ∈ range (k - t), g (t + s) := by
    have h := sum_range_add g t (k - t)
    rwa [Nat.add_sub_cancel' htk] at h
  have hnonneg : 0 ≤ ∑ s ∈ range (k - t), g (t + s) := sum_nonneg fun _ _ => le_max_left _ _
  have hsplit : ∑ s ∈ range t, g s = (∑ s ∈ range m1, g s) + ∑ l ∈ range (t - m1), g (m1 + l) := by
    have h := sum_range_add g m1 (t - m1)
    rwa [Nat.add_sub_cancel' hm1t] at h
  have h1_lb : ∑ s ∈ range m1, (H - (d : ℤ) * s) ≤ ∑ s ∈ range m1, g s := by
    refine sum_le_sum fun s hs => ?_
    have hsm : s < m1 := mem_range.mp hs
    dsimp only [g, rampBoost]
    apply le_trans _ (le_max_right _ _)
    rw [show k - (k - s) = s by omega, show min s tcap = s by omega]
    linarith
  have h2_lb : ∑ l ∈ range (t - m1), (H - (d : ℤ) * ((m1 - 1 : ℕ) : ℤ) - (R : ℤ) * ((l + 1 : ℕ) : ℤ)) ≤
      ∑ l ∈ range (t - m1), g (m1 + l) := by
    refine sum_le_sum fun l hl => ?_
    have hlt : m1 + l < t := by have := mem_range.mp hl; omega
    dsimp only [g, rampBoost]
    apply le_trans _ (le_max_right _ _)
    rw [show k - (k - (m1 + l)) = m1 + l by omega]
    have hmin_ge : m1 - 1 ≤ min (m1 + l) tcap := Nat.le_min.mpr ⟨by omega, hm1_cap⟩
    have hmul1 : ((m1 - 1 : ℕ) : ℤ) * ((r : ℤ) - d) ≤ ((min (m1 + l) tcap : ℕ) : ℤ) * ((r : ℤ) - d) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmin_ge) (by omega)
    have hmul2 : (r : ℤ) * ((l + 1 : ℕ) : ℤ) ≤ (R : ℤ) * ((l + 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast rR) (by positivity)
    have hm1Z : ((m1 + l : ℕ) : ℤ) = ((m1 - 1 : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hm1]; ring
    rw [hm1Z]
    linarith
  have hsum1 : 2 * ∑ s ∈ range m1, (H - (d : ℤ) * s) =
      2 * (m1 : ℤ) * H - (d : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    have hS : 2 * ∑ s ∈ range m1, (s : ℤ) = (m1 : ℤ) * ((m1 : ℤ) - 1) := by
      have hnZ : ((2 * ∑ s ∈ range m1, s : ℕ) : ℤ) = ((m1 * (m1 - 1) : ℕ) : ℤ) :=
        by exact_mod_cast sum_range_nat_id m1
      push_cast [Nat.cast_sub hm1] at hnZ
      exact hnZ
    linarith [congrArg (fun x : ℤ => (d : ℤ) * x) hS]
  have hsum2 : 2 * ∑ l ∈ range (t - m1), (H - (d : ℤ) * ((m1 - 1 : ℕ) : ℤ) - (R : ℤ) * ((l + 1 : ℕ) : ℤ)) =
      2 * ((t - m1 : ℕ) : ℤ) * (H - (d : ℤ) * ((m1 - 1 : ℕ) : ℤ)) -
      (R : ℤ) * ((t - m1 : ℕ) : ℤ) * (((t - m1 : ℕ) : ℤ) + 1) := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum]
    have hSl : 2 * ∑ l ∈ range (t - m1), ((l + 1 : ℕ) : ℤ) =
        ((t - m1 : ℕ) : ℤ) * (((t - m1 : ℕ) : ℤ) + 1) := by
      have h1 : ∀ l : ℕ, ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 := fun l => by push_cast; ring
      simp_rw [h1]
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      have hnZ : ((2 * ∑ l ∈ range (t - m1), l : ℕ) : ℤ) = (((t - m1) * ((t - m1) - 1) : ℕ) : ℤ) :=
        by exact_mod_cast sum_range_nat_id (t - m1)
      rcases Nat.eq_zero_or_pos (t - m1) with hz | hpos
      · simp [hz]
      · push_cast [Nat.cast_sub hpos] at hnZ
        linarith
    linarith [congrArg (fun x : ℤ => (R : ℤ) * x) hSl]
  have hpen : (twoPiecePenalty d R t m1 : ℤ) =
      (d : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1) +
      2 * ((t - m1 : ℕ) : ℤ) * ((d : ℤ) * ((m1 - 1 : ℕ) : ℤ)) +
      (R : ℤ) * ((t - m1 : ℕ) : ℤ) * (((t - m1 : ℕ) : ℤ) + 1) := by
    unfold twoPiecePenalty
    push_cast [Nat.cast_sub hm1, Nat.cast_sub hm1t, Nat.cast_sub (show m1 ≤ 2 * t by omega)]
    ring
  have htm : ((t - m1 : ℕ) : ℤ) + (m1 : ℤ) = (t : ℤ) := by
    push_cast [Nat.cast_sub hm1t]; ring
  have hHsplit : 2 * (m1 : ℤ) * H + 2 * ((t - m1 : ℕ) : ℤ) * (H - (d : ℤ) * ((m1 - 1 : ℕ) : ℤ)) =
      2 * (t : ℤ) * H - 2 * ((t - m1 : ℕ) : ℤ) * ((d : ℤ) * ((m1 - 1 : ℕ) : ℤ)) := by
    rw [← htm]; ring
  linarith

private theorem bill_two_cases {q r R k d e nCard x : ℕ}
    (dr : d < r) (rq : r ≤ q) (rR : r ≤ R) (he : e < r)
    (hNx : nCard + x = r + e) (hn1 : 1 ≤ nCard) (da : d < q - k) (hC0 : d + R ≤ d * (q - k)) :
    let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - (billN q r e nCard d : ℤ) + ((nCard : ℤ) - r)
    ((d * (q - k - d) : ℕ) : ℤ) + (e : ℤ) ^ 2 ≤ H ∨ ((d * (q - k) - d - R : ℕ) : ℤ) ≤ H := by
  intro H
  have hshift := bill_shift_le (q := q) (r := r) (d := d) (eLo := e) (e := e) (allow := 0)
    (nCard := nCard) (x := x) dr rq le_rfl he hNx hn1
  simp only [Nat.add_zero] at hshift
  have hxe : (x : ℤ) - (e : ℤ) = (r : ℤ) - (nCard : ℤ) := by
    have : (nCard : ℤ) + (x : ℤ) = (r : ℤ) + (e : ℤ) := by exact_mod_cast hNx
    linarith
  have hHge : ((d * (q - k) : ℕ) : ℤ) - ((max (d * d - e * e) (d + r) : ℕ) : ℤ) ≤ H := by
    dsimp only [H]; linarith
  by_cases hmax : d + r ≤ d * d - e * e
  · left
    have hed : e < d := by
      by_contra hge
      have h0 : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
      omega
    have hmeq : max (d * d - e * e) (d + r) = d * d - e * e := max_eq_left hmax
    rw [hmeq] at hHge
    have hsq : e * e ≤ d * d := Nat.mul_le_mul hed.le hed.le
    have h1 : ((d * d - e * e : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e := by
      rw [Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_mul]
    have h2 : ((d * (q - k - d) : ℕ) : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) * d := by
      push_cast [Nat.cast_sub da.le]; ring
    nlinarith only [hHge, h1, h2]
  · right
    have hmeq : max (d * d - e * e) (d + r) = d + r := max_eq_right (by omega)
    rw [hmeq] at hHge
    have h1 : d ≤ d * (q - k) := by omega
    have h2 : R ≤ d * (q - k) - d := by omega
    have hCeq : ((d * (q - k) - d - R : ℕ) : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) - (R : ℤ) := by
      rw [Nat.cast_sub h2, Nat.cast_sub h1]
    have h3 : ((d + r : ℕ) : ℤ) ≤ (d : ℤ) + (R : ℤ) := by push_cast; omega
    linarith only [hHge, hCeq, h3]

theorem level_margin_twoPiece {q r k e nCard x R d t z tcap : ℕ}
    (rq : r ≤ q) (rR : r ≤ R) (dr : d < r) (da : d < q - k)
    (tk : t ≤ k) (zk : z ≤ k) (t1 : 1 ≤ t) (z1 : 1 ≤ z)
    (hn1 : 1 ≤ nCard) (er : e < r) (hNx : nCard + x = r + e)
    (hB2 : 2 * R ≤ d * (q - k - d))
    (hC0 : d + R ≤ d * (q - k))
    (hC2 : 2 * R ≤ d * (q - k) - d - R)
    (hp1 : t * twoPiecePenalty d R t (min t (tcap + 1)) + 2 * t * k * (R - 1) + 2 * k * k <
      2 * t * t * (d * (q - k - d)))
    (hp2 : twoPiecePenalty d R z (min z (tcap + 1)) + 2 * k * (3 * R - 3) <
      2 * z * (d * (q - k) - d - R)) :
    let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - (billN q r e nCard d : ℤ) + ((nCard : ℤ) - r)
    let f := rampBoost H r d tcap k
    (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - r) * x <
      (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k := by
  intro H f
  let a := q - k
  let B : ℤ := ((d * (a - d) : ℕ) : ℤ)
  let C : ℤ := ((d * a - d - R : ℕ) : ℤ)
  let S : ℤ := ∑ j ∈ Icc 1 k, f j
  have casesH : B + (e : ℤ) ^ 2 ≤ H ∨ C ≤ H :=
    bill_two_cases dr rq rR er hNx hn1 da hC0
  have hB_ge : 2 * (R : ℤ) ≤ B := by dsimp only [B, a]; exact_mod_cast hB2
  have hC_ge : 2 * (R : ℤ) ≤ C := by dsimp only [C, a]; exact_mod_cast hC2
  have high : 2 * (r : ℤ) ≤ H := by
    rcases casesH with h | h <;> nlinarith [sq_nonneg (e : ℤ)]
  have fk : f k = H := by
    dsimp only [f, rampBoost]
    simp [show 0 ≤ H by omega]
  have hxe : (x : ℤ) + ((nCard : ℤ) - r) = (e : ℤ) := by
    have : (nCard : ℤ) + (x : ℤ) = (r : ℤ) + (e : ℤ) := by exact_mod_cast hNx
    linarith
  have endCost : 0 ≤ (x : ℤ) * (f k - ((x : ℤ) - 1 + 2 * ((nCard : ℤ) - r))) :=
    mul_nonneg (Nat.cast_nonneg x) (by rw [fk]; omega)
  have bounds : (k : ℤ) * ((r : ℤ) - 1 + 2 * e) ≤ (k : ℤ) * ((R : ℤ) - 1 + 2 * e) :=
    mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg k)
  have strict : (k : ℤ) * ((r : ℤ) - 1 + 2 * e) < S := by
    by_contra! fail
    have fB := fail.trans bounds
    rcases casesH with low | big
    · let m1 := min t (tcap + 1)
      have hm1 : 1 ≤ m1 := Nat.le_min.mpr ⟨t1, by omega⟩
      have layers : 2 * (t : ℤ) * H - (twoPiecePenalty d R t m1 : ℤ) ≤ 2 * S :=
        last_layers_twoPiece (tcap := tcap) H dr.le rR hm1 (Nat.min_le_left _ _) tk (by dsimp only [m1]; omega)
      have hp1Z : (t : ℤ) * (twoPiecePenalty d R t m1 : ℤ) + 2 * (t : ℤ) * k * ((R : ℤ) - 1) + 2 * (k : ℤ) ^ 2 <
          2 * (t : ℤ) ^ 2 * B := by
        have hcast : ((t * twoPiecePenalty d R t m1 + 2 * t * k * (R - 1) + 2 * k * k : ℕ) : ℤ) <
            ((2 * t * t * (d * (a - d)) : ℕ) : ℤ) := Nat.cast_lt.mpr hp1
        push_cast [Nat.cast_sub (by omega : 1 ≤ R)] at hcast
        dsimp only [B]; push_cast; linarith
      have debt := mul_le_mul_of_nonneg_left fB (show 0 ≤ 2 * (t : ℤ) by omega)
      have area := mul_le_mul_of_nonneg_left layers (Nat.cast_nonneg t)
      have up := mul_le_mul_of_nonneg_left low (show 0 ≤ 2 * (t : ℤ) ^ 2 by positivity)
      linarith only [debt, area, up, hp1Z, sq_nonneg ((t : ℤ) * e - k)]
    · let m1 := min z (tcap + 1)
      have hm1 : 1 ≤ m1 := Nat.le_min.mpr ⟨z1, by omega⟩
      have layers : 2 * (z : ℤ) * H - (twoPiecePenalty d R z m1 : ℤ) ≤ 2 * S :=
        last_layers_twoPiece (tcap := tcap) H dr.le rR hm1 (Nat.min_le_left _ _) zk (by dsimp only [m1]; omega)
      have hp2Z : (twoPiecePenalty d R z m1 : ℤ) + 2 * (k : ℤ) * (3 * (R : ℤ) - 3) < 2 * (z : ℤ) * C := by
        have hcast : ((twoPiecePenalty d R z m1 + 2 * k * (3 * R - 3) : ℕ) : ℤ) <
            ((2 * z * (d * a - d - R) : ℕ) : ℤ) := Nat.cast_lt.mpr hp2
        push_cast [Nat.cast_sub (by omega : 3 ≤ 3 * R)] at hcast
        dsimp only [C]; linarith
      have up := mul_le_mul_of_nonneg_left big (show 0 ≤ 2 * (z : ℤ) by omega)
      have ecap := mul_le_mul_of_nonneg_left (show (R : ℤ) - 1 + 2 * e ≤ 3 * (R : ℤ) - 3 by omega)
        (Nat.cast_nonneg k)
      linarith only [fB, layers, up, ecap, hp2Z]
  have sr := mul_lt_mul_of_pos_left strict (show 0 < (r : ℤ) by omega)
  change _ < (r : ℤ) * S + (x : ℤ) * f k
  linarith only [sr, endCost,
    show (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - r) * x =
      (x : ℤ) * ((x : ℤ) - 1 + 2 * ((nCard : ℤ) - r)) by ring]

/-! ### 3. Direct Wrapper on `RelV.rampV3_close` (`tail_level_close`) -/

/-- Zero-duplication bridge: plugs `dpMonotoneT1_ge_twoPiece` directly into `RelV.rampV3_close`! -/
theorem tail_level_close {D : CH.Digraph} {V : Finset ℕ} {u q r k d tcap e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (d2 : 2 ≤ d) (dr : d < r) (rq : r ≤ q) (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (hta : tcap + 1 ≤ q - k) (hreach : tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hmargin : ∀ nCard x : ℕ, 1 ≤ nCard → e < r → nCard + x = r + e →
      let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - (billN q r e nCard d : ℤ) + ((nCard : ℤ) - r)
      let f := rampBoost H r d tcap k
      (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - r) * x <
        (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k) :
    r ≤ (bfs D V u (k + 2)).card + e := by
  by_contra! short
  have he : e < r := by omega
  have hNpos : 1 ≤ (bfs D V u (k + 1)).card :=
    layer_next_pos free hu reg (by omega) rq hk1 hkq hInd prev he
  have hPeq := puncture_next_card D V u k
  have hPge := low u hu k (by omega)
  let x := (puncture D V u k).card - r * k
  have hUcard : ((Icc 1 k).biUnion (bfs D V u)).card = r * k + x := by
    change (puncture D V u k).card = r * k + x; dsimp only [x]; omega
  have hNcard : (bfs D V u (k + 1)).card + x = r + e := by rw [Nat.mul_succ] at prev; omega
  have hnq : (bfs D V u (k + 1)).card ≤ 2 * q := by omega
  have hsafe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q := by
    by_cases h0 : e = 0
    · right; omega
    · left; omega
  have hds : ∀ d' ∈ [d], 2 ≤ d' ∧ d' < r ∧ max 1 ((bfs D V u (k + 1)).card + d' - r) ≤ (bfs D V u (k + 1)).card := by
    intro d' hd'; rw [List.mem_singleton.mp hd']; exact ⟨d2, dr, by omega⟩
  have hclose := rampV3_close (L := bfs D V u) (q := q) (r := r) (k := k) (b := k) (e := e)
    (x := x) (loss := e) (ds := [d]) free rq hk1 hk1 le_rfl (by omega)
    (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
    (fun v hv => (reg v hv).ge) (fun v hv s hs => low v hv s (by omega))
    (fun j hj1 hjk => low u hu j (by omega)) hUcard hNcard short hnq hsafe hds hInd
  set nCard := (bfs D V u (k + 1)).card
  let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - (billN q r e nCard d : ℤ) + ((nCard : ℤ) - r)
  have hramp_le : ∀ j ∈ Icc 1 k, rampBoost H r d tcap k j ≤ fRelVZ q r k k nCard e [d] j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    set t := k - j with ht
    have hdm_eq : deltaMaxList q r k k nCard e [d] j = dpMonotoneT1 q r d (q - k) d t - billN q r e nCard d := by
      simp [deltaMaxList, deltaAtD, ← ht]
    have hell_ge : ((r * (t + 1) : ℕ) : ℤ) - (nCard : ℤ) ≤ (ellRelV r k k nCard e j : ℤ) := by
      unfold ellRelV; rw [← ht]
      have h1 : ¬ k ≤ t := by omega
      simp only [h1, ↓reduceIte]
      split_ifs
      · by_cases hle : nCard ≤ r * (t + 1)
        · rw [Nat.cast_sub hle]
        · omega
      · by_cases hle : nCard ≤ r * (t + 1) + e + 1
        · rw [Nat.cast_sub hle]; push_cast; omega
        · omega
    have hf_expand : fRelVZ q r k k nCard e [d] j =
        (max (ellRelV r k k nCard e j) (deltaMaxList q r k k nCard e [d] j) : ℤ) +
          (ellRelV r k k nCard e j : ℤ) - 2 * (((r * (t + 1) : ℕ) : ℤ) - (nCard : ℤ)) := by
      unfold fRelVZ; dsimp only; rw [← ht, Nat.cast_add, Nat.cast_max]
    dsimp only [rampBoost]; rw [← ht, hf_expand]
    apply max_le
    · have h1 : (ellRelV r k k nCard e j : ℤ) ≤
          max (ellRelV r k k nCard e j : ℤ) (deltaMaxList q r k k nCard e [d] j : ℤ) := le_max_left _ _
      linarith
    · have h1 : (deltaMaxList q r k k nCard e [d] j : ℤ) ≤
          max (ellRelV r k k nCard e j : ℤ) (deltaMaxList q r k k nCard e [d] j : ℤ) := le_max_right _ _
      have hF_dm : (dpMonotoneT1 q r d (q - k) d t : ℤ) - (billN q r e nCard d : ℤ) ≤
          (deltaMaxList q r k k nCard e [d] j : ℤ) := by
        rw [hdm_eq]
        by_cases hle : billN q r e nCard d ≤ dpMonotoneT1 q r d (q - k) d t
        · rw [Nat.cast_sub hle]
        · omega
      have h2p := dpMonotoneT1_ge_twoPiece (t := t) d2 dr.le rq hta hreach
      have h2pZ : ((min t tcap : ℕ) : ℤ) * ((r : ℤ) - d) + ((d * (q - k) : ℕ) : ℤ) ≤
          (dpMonotoneT1 q r d (q - k) d t : ℤ) := by
        have hc : ((min t tcap * (r - d) + (q - k) * d : ℕ) : ℤ) ≤
            (dpMonotoneT1 q r d (q - k) d t : ℤ) := by exact_mod_cast h2p
        push_cast [Nat.cast_sub dr.le] at hc ⊢
        linarith
      have hmul : ((r * (t + 1) : ℕ) : ℤ) = (r : ℤ) * t + (r : ℤ) := by push_cast; ring
      dsimp only [H]
      linarith
  have hsum_le : ∑ j ∈ Icc 1 k, rampBoost H r d tcap k j ≤ ∑ j ∈ Icc 1 k, fRelVZ q r k k nCard e [d] j :=
    sum_le_sum fun j hj => hramp_le j hj
  have hfk_le : rampBoost H r d tcap k k ≤ fRelVZ q r k k nCard e [d] k :=
    hramp_le k (mem_Icc.mpr ⟨hk1, le_rfl⟩)
  have hr_mul := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg r)
  have hx_mul := mul_le_mul_of_nonneg_left hfk_le (Nat.cast_nonneg x)
  have hstrict := hmargin nCard x hNpos he hNcard
  dsimp only at hclose hstrict
  linarith only [hclose, hr_mul, hx_mul, hstrict]

/-! ### 4. Symbolic Tail (`232 ≤ q`) & Two-Piece Polynomial Certificates (`q < 232`) -/

def firstDepth (q R : ℕ) : ℕ := 1 + ((q + 1) / 2) * (q / 2) / R

private theorem firstDepth_le_K {q r R k : ℕ} (rq : r ≤ q) (rR : r ≤ R)
    (q16 : 16 ≤ q) (hstrip : q ≤ 2 * r - 3) (deep : K q r < k + 2) (half : k + 2 ≤ q - q / 2) :
    firstDepth q R ≤ k := by
  let m := (q + 1) / 2
  have mr : m < r := by dsimp only [m]; omega
  have hmin : min (r - 1) m = m := min_eq_right (by omega)
  have hm4 : 4 ≤ m := by dsimp only [m]; omega
  have hsq : 2 * r - 1 ≤ m * m := by
    have := Nat.mul_le_mul_right m hm4; dsimp only [m] at this ⊢; omega
  have hcert : 2 ≤ m ∧ m < r ∧ 2 * r - 1 ≤ m * m := ⟨by omega, mr, hsq⟩
  unfold K at deep
  change (let d := min (r - 1) m; if 2 ≤ d ∧ d < r ∧ 2 * r - 1 ≤ d * d then
    min (q - q / 2) (depth q r d) else 0) < k + 2 at deep
  dsimp only at deep
  rw [hmin, ite_eq_left hcert] at deep
  unfold depth at deep
  have hrest : q - m = q / 2 := by dsimp only [m]; omega
  rw [hrest] at deep
  have hdiv := Nat.div_le_div_left (a := m * (q / 2)) rR (by omega : 0 < r)
  change 1 + m * (q / 2) / R ≤ k
  omega

/-- Pure-`ℕ` symbolic closure of ALL `232 ≤ q, r ≤ q` via 1-piece (`tcap = 0`) moments (`d = q/4 + 1, t = 16, z = 29`)! -/
theorem ch_q_ge_232 {q r : ℕ} (rq : r ≤ q) (hq232 : 232 ≤ q)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m) : CHdegAt q r := by
  by_cases hstrip : 2 * r - 6 < q
  · by_cases hr0 : r = 0
    · subst hr0; exact ch_base_zero q
    · exact ch_above_top_strip (by omega) hstrip
  by_cases hr2 : 2 ≤ r
  swap
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · exact ch_base_zero q
    · exact ch_base_one
  apply ch_of_successors hr2 rq hInd
  intro k deep half D V u e free hu reg low prev
  have hfd : firstDepth q q ≤ k := firstDepth_le_K rq rq (by omega) (by omega) deep half
  have hfd_ge : q / 4 + 1 ≤ firstDepth q q := by
    let m := (q + 1) / 2
    let d0 := q / 4
    have l : 2 * d0 ≤ m := by dsimp only [d0, m]; omega
    have h : 2 * d0 ≤ q / 2 := by dsimp only [d0]; omega
    have sum : m + q / 2 = q := by dsimp only [m]; omega
    have prod : d0 * q ≤ m * (q / 2) := by
      calc d0 * q = d0 * (m + q / 2) := congrArg (d0 * ·) sum.symm
        _ ≤ m * (q / 2) := by nlinarith only [Nat.mul_le_mul_right (q / 2) l, Nat.mul_le_mul_left m h]
    have div := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr prod
    change d0 + 1 ≤ 1 + m * (q / 2) / q; omega
  set d := q / 4 + 1
  have hdk : d ≤ k := hfd_ge.trans hfd
  have hk_hi : k ≤ q - q / 2 - 2 := by omega
  have ha_lo : q / 2 + 2 ≤ q - k := by omega
  have hda : d < q - k := by dsimp only [d]; omega
  have hdr : d < r := by dsimp only [d]; omega
  have hmom : 2 * q ≤ d * (q / 2 + 2 - d) ∧ d + q ≤ d * (q / 2 + 2) ∧ 2 * q ≤ d * (q / 2 + 2) - d - q ∧
      16 * twoPiecePenalty d q 16 1 + 2 * 16 * (q - q / 2 - 2) * (q - 1) + 2 * (q - q / 2 - 2) * (q - q / 2 - 2) <
        2 * 16 * 16 * (d * (q / 2 + 2 - d)) ∧
      twoPiecePenalty d q 29 1 + 2 * (q - q / 2 - 2) * (3 * q - 3) <
        2 * 29 * (d * (q / 2 + 2) - d - q) := by
    let v := q / 4 - 58
    have hcases : q = 4 * v + 232 ∨ q = 4 * v + 233 ∨ q = 4 * v + 234 ∨ q = 4 * v + 235 := by
      dsimp only [v]; omega
    have hpen16 : twoPiecePenalty d q 16 1 = 240 * q := by unfold twoPiecePenalty; ring
    have hpen29 : twoPiecePenalty d q 29 1 = 812 * q := by unfold twoPiecePenalty; ring
    rw [hpen16, hpen29]
    rcases hcases with hq | hq | hq | hq
    all_goals
      have hd_eq : d = v + 59 := by dsimp only [d]; omega
      rw [hd_eq]
    · rw [show q / 2 + 2 = 2 * v + 118 by omega, show q - q / 2 - 2 = 2 * v + 114 by omega,
          show 2 * v + 118 - (v + 59) = v + 59 by omega, hq]
      have hsub1 : (v + 59) * (2 * v + 118) - (v + 59) - (4 * v + 232) = 2 * v * v + 231 * v + 6671 := by
        have : (v + 59) * (2 * v + 118) = (2 * v * v + 231 * v + 6671) + (v + 59) + (4 * v + 232) := by ring
        omega
      rw [hsub1, show 4 * v + 232 - 1 = 4 * v + 231 by omega, show 3 * (4 * v + 232) - 3 = 12 * v + 693 by omega]
      refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
        by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
    · rw [show q / 2 + 2 = 2 * v + 118 by omega, show q - q / 2 - 2 = 2 * v + 115 by omega,
          show 2 * v + 118 - (v + 59) = v + 59 by omega, hq]
      have hsub1 : (v + 59) * (2 * v + 118) - (v + 59) - (4 * v + 233) = 2 * v * v + 231 * v + 6670 := by
        have : (v + 59) * (2 * v + 118) = (2 * v * v + 231 * v + 6670) + (v + 59) + (4 * v + 233) := by ring
        omega
      rw [hsub1, show 4 * v + 233 - 1 = 4 * v + 232 by omega, show 3 * (4 * v + 233) - 3 = 12 * v + 696 by omega]
      refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
        by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
    · rw [show q / 2 + 2 = 2 * v + 119 by omega, show q - q / 2 - 2 = 2 * v + 115 by omega,
          show 2 * v + 119 - (v + 59) = v + 60 by omega, hq]
      have hsub1 : (v + 59) * (2 * v + 119) - (v + 59) - (4 * v + 234) = 2 * v * v + 232 * v + 6728 := by
        have : (v + 59) * (2 * v + 119) = (2 * v * v + 232 * v + 6728) + (v + 59) + (4 * v + 234) := by ring
        omega
      rw [hsub1, show 4 * v + 234 - 1 = 4 * v + 233 by omega, show 3 * (4 * v + 234) - 3 = 12 * v + 699 by omega]
      refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
        by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
    · rw [show q / 2 + 2 = 2 * v + 119 by omega, show q - q / 2 - 2 = 2 * v + 116 by omega,
          show 2 * v + 119 - (v + 59) = v + 60 by omega, hq]
      have hsub1 : (v + 59) * (2 * v + 119) - (v + 59) - (4 * v + 235) = 2 * v * v + 232 * v + 6727 := by
        have : (v + 59) * (2 * v + 119) = (2 * v * v + 232 * v + 6727) + (v + 59) + (4 * v + 235) := by ring
        omega
      rw [hsub1, show 4 * v + 235 - 1 = 4 * v + 234 by omega, show 3 * (4 * v + 235) - 3 = 12 * v + 702 by omega]
      refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
        by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  obtain ⟨hB2', hC0', hC2', hp1', hp2'⟩ := hmom
  have hB_mono : d * (q / 2 + 2 - d) ≤ d * (q - k - d) := Nat.mul_le_mul_left d (by omega)
  have hC_mono : d * (q / 2 + 2) ≤ d * (q - k) := Nat.mul_le_mul_left d ha_lo
  have hk_mono1 : 2 * 16 * k * (q - 1) ≤ 2 * 16 * (q - q / 2 - 2) * (q - 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk_hi)
  have hk_mono2 : 2 * k * k ≤ 2 * (q - q / 2 - 2) * (q - q / 2 - 2) := by
    rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk_hi hk_hi)
  have hk_mono3 : 2 * k * (3 * q - 3) ≤ 2 * (q - q / 2 - 2) * (3 * q - 3) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk_hi)
  have hreach : 0 * (r - d) + (q - k - 2) * d + d * d ≤ q * d := by
    rw [zero_mul, zero_add]
    have h1 : (q - k - 2) * d + d * d = (q - k - 2 + d) * d := by ring
    rw [h1]
    exact Nat.mul_le_mul_right d (by omega)
  have hstep := tail_level_close (d := d) (tcap := 0) free hu reg (by dsimp only [d]; omega) hdr rq
    (by omega) half (by omega) hreach low prev hInd (fun nCard x hn1 er hNx =>
      level_margin_twoPiece (R := q) (t := 16) (z := 29) (tcap := 0) rq rq hdr hda
        (by omega) (by omega) (by decide) (by decide) hn1 er hNx
        (hB2'.trans hB_mono) (hC0'.trans hC_mono) (by omega)
        (by rw [show min 16 (0 + 1) = 1 from rfl]
            have := Nat.mul_le_mul_left (2 * 16 * 16) hB_mono; omega)
        (by rw [show min 29 (0 + 1) = 1 from rfl]
            have : d * (q / 2 + 2) - d - q ≤ d * (q - k) - d - q := by omega
            have := Nat.mul_le_mul_left (2 * 29) this; omega))
  omega

/-- Pure-`ℕ` computable two-piece polynomial checker at `(q, R, k, d, t, z)`. -/
def checkDTZ (q R k d t z : ℕ) : Bool :=
  let a := q - k
  if 2 ≤ d ∧ d ≤ (q + 1) / 2 ∧ d ≤ k + 2 ∧ d < a ∧ 1 ≤ t ∧ t ≤ k ∧ 1 ≤ z ∧ z ≤ k then
    let B := d * (a - d)
    if 2 * R ≤ B ∧ d + R ≤ d * a ∧ 2 * R ≤ d * a - d - R then
      let head := d * (k + 2 - d)
      let tcap := if R ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (R - d)))
      let Pt := twoPiecePenalty d R t (min t (tcap + 1))
      let Pz := twoPiecePenalty d R z (min z (tcap + 1))
      decide (t * Pt + 2 * t * k * (R - 1) + 2 * k * k < 2 * t * t * B) &&
      decide (Pz + 2 * k * (3 * R - 3) < 2 * z * (d * a - d - R))
    else false
  else false

def checkLevelTail (q R k : ℕ) : Bool :=
  let a := q - k
  let dmax := min R (min ((q + 1) / 2) (min (k + 2) (a - 1)))
  let db := min dmax (max 2 ((a + 1) / 2))
  let dc := min dmax (max 2 ((q + 2) / 4))
  let ds := [db, db - 1, db + 1, db - 2, db + 2, dc, dc + 1, dc + 2, db - 3, db + 3]
  ds.any fun d =>
    if 2 ≤ d ∧ d ≤ dmax then
      let B := d * (a - d)
      let C := d * a - d - R
      if 2 * R ≤ B ∧ d + R ≤ d * a ∧ 2 * R ≤ C then
        let head := d * (k + 2 - d)
        let tcap := if R ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (R - d)))
        let z0 := if C ≤ d * tcap then C / d + 1 else (C + tcap * (R - d)) / R + 1
        let z := min k (max 1 z0)
        let t1 := min k (max 1 (tcap + 1))
        let t2 := min k (max 1 ((4 * B) / (3 * d)))
        let t3 := min k (max 1 ((4 * B + 2 * tcap * (R - d)) / (3 * R) + 1))
        let t4 := min k (max 1 (t3 - 1))
        let t5 := min k (max 1 (t3 + 1))
        [t1, t3, t2, t4, t5].any fun t => checkDTZ q R k d t z
      else false
    else false

def checkCutoffTail (q R : ℕ) : Bool :=
  if 2 * R - 2 ≤ q then true
  else if 16 ≤ q then
    let kLo := firstDepth q R
    let kHi := q - q / 2 - 2
    if kHi < kLo then true
    else (List.range (kHi + 1 - kLo)).all fun i => checkLevelTail q R (kLo + i)
  else false

def cubeDegree89 (q : ℕ) : ℕ := min q (((q ^ 3 - 1) / 89).sqrt)

def degreeCapTail (q : ℕ) : ℕ :=
  max (cubeDegree89 q) (max (q - 13) (if 90 ≤ q then q else 0))

private theorem tail_certs_232 :
    (List.range 232).all (fun q => checkCutoffTail q (degreeCapTail q)) = true := by
  decide +kernel

theorem checkDTZ_sound {D : CH.Digraph} {V : Finset ℕ} {u q r R k d t z e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (rq : r ≤ q) (rR : r ≤ R) (hstrip : q ≤ 2 * r - 3) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hok : checkDTZ q R k d t z = true) :
    r ≤ (bfs D V u (k + 2)).card + e := by
  unfold checkDTZ at hok
  dsimp only at hok
  by_cases hc1 : 2 ≤ d ∧ d ≤ (q + 1) / 2 ∧ d ≤ k + 2 ∧ d < q - k ∧ 1 ≤ t ∧ t ≤ k ∧ 1 ≤ z ∧ z ≤ k
  swap
  · rw [ite_eq_right hc1] at hok; exact Bool.noConfusion hok
  rw [ite_eq_left hc1] at hok
  by_cases hc2 : 2 * R ≤ d * (q - k - d) ∧ d + R ≤ d * (q - k) ∧ 2 * R ≤ d * (q - k) - d - R
  swap
  · rw [ite_eq_right hc2] at hok; exact Bool.noConfusion hok
  rw [ite_eq_left hc2] at hok
  obtain ⟨hd2, hdq, hdk, hda, ht1, htk, hz1, hzk⟩ := hc1
  obtain ⟨hB2, hC0, hC2⟩ := hc2
  obtain ⟨hp1b, hp2b⟩ := Bool.and_eq_true_iff.mp hok
  have hp1 := of_decide_eq_true hp1b
  have hp2 := of_decide_eq_true hp2b
  let a := q - k
  let head := d * (k + 2 - d)
  let tcap := if R ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (R - d)))
  have hdr : d < r := by omega
  have htcap_a : tcap + 1 ≤ q - k := by dsimp only [tcap, a]; split_ifs <;> omega
  have htcap_R : tcap * (R - d) ≤ d * (k + 2 - d) := by
    dsimp only [tcap, head]
    split_ifs with hRd
    · have : R - d = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
    · have hle : min (k - 1) (min (a - 1) (d * (k + 2 - d) / (R - d))) ≤ d * (k + 2 - d) / (R - d) :=
        (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
      exact (Nat.mul_le_mul_right (R - d) hle).trans (Nat.div_mul_le_self _ _)
  have htcap_reach : tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d := by
    have h1' : tcap * (r - d) ≤ tcap * (R - d) := Nat.mul_le_mul_left tcap (by omega)
    have h2' : d * (k + 2 - d) + (q - k - 2) * d + d * d = q * d := by
      have : (k + 2 - d) + (q - k - 2) + d = q := by omega
      calc d * (k + 2 - d) + (q - k - 2) * d + d * d
          = d * ((k + 2 - d) + (q - k - 2) + d) := by ring
        _ = d * q := by rw [this]
        _ = q * d := by ring
    omega
  exact tail_level_close free hu reg hd2 hdr rq (by omega) hkq htcap_a htcap_reach low prev hInd
    (fun nCard x hn1 er hNx =>
      level_margin_twoPiece rq rR hdr hda htk hzk ht1 hz1 hn1 er hNx hB2 hC0 hC2 hp1 hp2)

private theorem checkLevelTail_sound {D : CH.Digraph} {V : Finset ℕ} {u q r R k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (rq : r ≤ q) (rR : r ≤ R) (hstrip : q ≤ 2 * r - 3) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hok : checkLevelTail q R k = true) :
    r ≤ (bfs D V u (k + 2)).card + e := by
  unfold checkLevelTail at hok
  dsimp only at hok
  obtain ⟨d, _, hd_ok⟩ := List.any_eq_true.mp hok
  by_cases h1 : 2 ≤ d ∧ d ≤ min R (min ((q + 1) / 2) (min (k + 2) (q - k - 1)))
  swap
  · rw [ite_eq_right h1] at hd_ok; exact Bool.noConfusion hd_ok
  rw [ite_eq_left h1] at hd_ok
  by_cases h2 : 2 * R ≤ d * (q - k - d) ∧ d + R ≤ d * (q - k) ∧ 2 * R ≤ d * (q - k) - d - R
  swap
  · rw [ite_eq_right h2] at hd_ok; exact Bool.noConfusion hd_ok
  rw [ite_eq_left h2] at hd_ok
  obtain ⟨t, _, hdtz⟩ := List.any_eq_true.mp hd_ok
  exact checkDTZ_sound free hu reg rq rR hstrip hkq low prev hInd hdtz

/-- **Main Analytic Tail Theorem (`ch_analytic_tail`):**
Under strong induction on `r`, closes EVERY `(q, r)` with `r ≤ q` and
`90 ≤ r ∨ r + 13 ≤ q ∨ 89 * r² < q³`! -/
theorem ch_analytic_tail {q r : ℕ} (rq : r ≤ q)
    (htail : 90 ≤ r ∨ r + 13 ≤ q ∨ 89 * r ^ 2 < q ^ 3)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m) : CHdegAt q r := by
  by_cases h232 : 232 ≤ q
  · exact ch_q_ge_232 rq h232 hInd
  by_cases hstrip : 2 * r - 6 < q
  · by_cases hr0 : r = 0
    · subst hr0; exact ch_base_zero q
    · exact ch_above_top_strip (by omega) hstrip
  by_cases hr2 : 2 ≤ r
  swap
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · exact ch_base_zero q
    · exact ch_base_one
  have hrc : r ≤ degreeCapTail q := by
    unfold degreeCapTail
    rcases htail with hr90 | hgap | hcube
    · have hq90 : 90 ≤ q := by omega
      simp only [hq90, ↓reduceIte]; omega
    · omega
    · apply le_trans (b := cubeDegree89 q) _ (le_max_left _ _)
      unfold cubeDegree89
      apply le_min rq
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 89)).mpr
      rw [Nat.mul_comm, ← sq]; omega
  have hok : checkCutoffTail q (degreeCapTail q) = true :=
    List.all_eq_true.mp tail_certs_232 q (List.mem_range.mpr (by omega))
  apply ch_of_successors hr2 rq hInd
  intro k deep half D V u e free hu reg low prev
  unfold checkCutoffTail at hok
  dsimp only at hok
  by_cases hlow : 2 * degreeCapTail q - 2 ≤ q
  · omega
  rw [ite_eq_right hlow] at hok
  by_cases h16 : 16 ≤ q
  swap
  · rw [ite_eq_right h16] at hok; exact Bool.noConfusion hok
  rw [ite_eq_left h16] at hok
  have hfd := firstDepth_le_K rq hrc h16 (by omega) deep half
  by_cases hskip : q - q / 2 - 2 < firstDepth q (degreeCapTail q)
  · omega
  rw [ite_eq_right hskip] at hok
  have hk_ok := List.all_eq_true.mp hok (k - firstDepth q (degreeCapTail q))
    (List.mem_range.mpr (by omega))
  rw [show firstDepth q (degreeCapTail q) + (k - firstDepth q (degreeCapTail q)) = k by omega] at hk_ok
  have hstep := checkLevelTail_sound free hu reg rq hrc (by omega) half low prev hInd hk_ok
  omega

end LeanCH.AboveDiagonal
