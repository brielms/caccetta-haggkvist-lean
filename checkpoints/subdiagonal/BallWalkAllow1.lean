import checkpoints.subdiagonal.BallWalkAllQ

/-!
# Odd-`q` Free `allow = 1` Theorem D (`Weapon 3`) & Even-`q` `k = b - 1` Tight-Pair (`Weapon 2`)
(`checkpoints/subdiagonal/BallWalkAllow1.lean`)

1. **`ballWalk_fan_potential_odd_allow1` (Weapon 3, ALL odd `q = 2b + 1 ≥ 5`):**
   Weakens the `v ∉ fanN` top-layer requirement in Theorem D from `|P(v, b + 1)| ≥ M_hi - c`
   to **`|P(v, b + 1)| ≥ M_hi - c - 1`** (free `allow = 1` at `shift = 0`!). Every vertex with
   `v ∈ fanN` OR `c ≥ 1` still satisfies strictly `-1 < L(v)`; equality `L(v) = -1` holds only
   at `v ∉ fanN`, `c = 0`, `|P(v, b)| = M_b`, `|P(v, b + 1)| = M_hi - 1`. The stationary support
   `W = {v ∈ V | 0 < μ v}` is out-closed in `(D, V)`, so `TightPair.tight_pair_host` on `(D, W)`
   kills `|V| ≤ q * (q + 1)` unconditionally!
2. **`biregular_even_shift_tight_pair` (Weapon 2, ALL even `q = 2b ≥ 6`):**
   Instantiates `TightPair.tight_pair_host` at `k = b - 1` (`q - k = b + 1`, `q - 2k = 2`),
   closing `|V| ≤ q * (q + 1)` whenever `|P(v, 2)| ≥ 2(q + 1)`, `|P(v, b - 1)| ≥ (q + 1)(b - 1)`,
   and `|P(v, b + 1)| ≥ (q + 1)(b + 1) - 1`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Out-Closed Subhost Preserves `ball` and `puncture` -/

private theorem walk_in_outClosed {D : CH.Digraph} {V W : Finset ℕ}
    (hclosed : ∀ u ∈ W, outN D V u ⊆ W) :
    ∀ {u x m}, u ∈ W → Walk D V u x m → Walk D W u x m ∧ x ∈ W
  | u, _, 0, hu, .refl _ => ⟨.refl u, hu⟩
  | u, _x, _ + 1, hu, .step hv huv wk =>
      have hvW : _ ∈ W := hclosed u hu (mem_outN.mpr ⟨hv, huv⟩)
      have ⟨wkW, hxW⟩ := walk_in_outClosed hclosed hvW wk
      ⟨.step hvW huv wkW, hxW⟩

private theorem walk_mono_set {D : CH.Digraph} {W V : Finset ℕ} (hWV : W ⊆ V) :
    ∀ {u x m}, Walk D W u x m → Walk D V u x m
  | _, _, _, .refl u => .refl u
  | _, _, _, .step hv huv wk => .step (hWV hv) huv (walk_mono_set hWV wk)

private theorem ball_eq_of_outClosed {D : CH.Digraph} {V W : Finset ℕ}
    (hWV : W ⊆ V) (hclosed : ∀ u ∈ W, outN D V u ⊆ W)
    {v : ℕ} (hv : v ∈ W) (s : ℕ) :
    ball D W v s = ball D V v s := by
  ext x
  simp only [mem_ball]
  constructor
  · rintro ⟨hxW, m, hm, wk⟩
    exact ⟨hWV hxW, m, hm, walk_mono_set hWV wk⟩
  · rintro ⟨_, m, hm, wk⟩
    obtain ⟨wkW, hxW⟩ := walk_in_outClosed hclosed hv wk
    exact ⟨hxW, m, hm, wkW⟩

/-! ### 2. Weapon 3: Odd-`q` Free `allow = 1` in Theorem D (`ballWalk_fan_potential_odd_allow1`) -/

set_option maxHeartbeats 600000 in
/-- **Theorem D + Weapon 3 (ALL odd `q = 2b + 1 ≥ 5`, ZERO bi-regularity!):**
Even with `|P(v, b + 1)| ≥ (q + 1)(b + 1) - c - 1` (`allow = 1`!) for `v ∉ fanN`, every
nonempty `q`-free `(q + 1)`-out-regular digraph satisfies `q * (q + 1) < V.card`! -/
theorem ballWalk_fan_potential_odd_allow1 {D : CH.Digraph} {V fanN : Finset ℕ} {q : ℕ}
    (hq5 : 5 ≤ q) (hodd : q % 2 = 1) (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hnonfan : ∀ v ∈ V, v ∉ fanN → ∃ c : ℕ, c ≤ (q - q / 2) / 2 ∧
      (q + 1) * c ≤ (puncture D V v (q / 2) ∩ fanN).card ∧
      (q + 1) * (q / 2) - c ≤ (puncture D V v (q / 2)).card ∧
      (q + 1) * (q - q / 2) - c - 1 ≤ (puncture D V v (q - q / 2)).card)
    (hfan : ∀ w ∈ V, w ∈ fanN → ∃ c : ℕ, c ≤ (q - q / 2) / 2 ∧
      q / 2 + (q + 1) * c ≤ (puncture D V w (q / 2) ∩ fanN).card ∧
      (q + 1) * (q / 2) + (q / 2 - 1) - c ≤ (puncture D V w (q / 2)).card ∧
      (q + 1) * (q - q / 2) + (q - q / 2 - 1) - c ≤ (puncture D V w (q - q / 2)).card) :
    q * (q + 1) < V.card := by
  classical
  set b := q / 2
  set b_hi := q - b
  set r := q + 1
  set Mb : ℕ := r * b
  set Mhi : ℕ := r * b_hi
  have hb2 : 2 ≤ b := by dsimp only [b]; omega
  have hbhi_eq : b_hi = b + 1 := by dsimp only [b, b_hi]; omega
  have hq_eq : b + b_hi = q := by dsimp only [b, b_hi]; omega
  have hMsum : Mb + Mhi = q * r := by
    dsimp only [Mb, Mhi]; rw [← Nat.mul_add, hq_eq, Nat.mul_comm]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b).card := by
    intro v hv
    have h1 : q + 1 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v b).card := card_le_card (puncture_mono (by omega))
    omega
  have hMb_pos : (0 : ℝ) < (Mb : ℝ) := Nat.cast_pos.mpr (by dsimp only [Mb, r]; nlinarith)
  have hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ ballKernel D V b v w := by
    intro v _ w _; unfold ballKernel; split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hKsum : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V b v w = 1 := by
    intro v hv
    unfold ballKernel
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hflt : V.filter (fun w => w ∈ puncture D V v b) = puncture D V v b := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    have hpR : ((puncture D V v b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hppos v hv).ne'
    rw [hflt, mul_one_div_cancel hpR]
  obtain ⟨μ, hnn, hsum, hstat⟩ := exists_markov_stationary ne hKnn hKsum
  let aR : ℝ := ((q - 1 : ℕ) : ℝ)
  have haR_eq : aR = (q : ℝ) - 1 := by
    dsimp only [aR]; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have haR_nn : (0 : ℝ) ≤ aR := Nat.cast_nonneg _
  let φ : ℕ → ℝ := fun x => if x ∈ fanN then aR else 0
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => by dsimp only [φ]; split_ifs <;> [exact haR_nn; exact le_rfl]
  let L : ℕ → ℝ := fun v =>
    ((((puncture D V v b_hi).card : ℝ) - (Mhi : ℝ)) +
        (Mb : ℝ) * Real.log (((puncture D V v b).card : ℝ) / (Mb : ℝ))) +
      ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v)
  have hKφ_eq : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V b v w * φ w =
      (∑ x ∈ puncture D V v b, φ x) / ((puncture D V v b).card : ℝ) := by
    intro v hv
    have h1 : ∀ w ∈ V, ballKernel D V b v w * φ w =
        if w ∈ puncture D V v b then φ w / ((puncture D V v b).card : ℝ) else 0 := by
      intro w _; unfold ballKernel; split_ifs <;> ring
    rw [sum_congr rfl h1, ← sum_filter, ← sum_div]
    congr 2
    ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
  have hsum_φ_lb : ∀ v ∈ V,
      ((puncture D V v b ∩ fanN).card : ℝ) * aR ≤ ∑ x ∈ puncture D V v b, φ x := by
    intro v _
    calc ((puncture D V v b ∩ fanN).card : ℝ) * aR
        = ∑ _x ∈ puncture D V v b ∩ fanN, aR := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ puncture D V v b ∩ fanN, φ x :=
          sum_congr rfl fun x hx => by dsimp only [φ]; rw [ite_eq_left (mem_inter.mp hx).2]
      _ ≤ ∑ x ∈ puncture D V v b, φ x :=
          sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => hφ_nn x
  have hMbR : (Mb : ℝ) = (r : ℝ) * (b : ℝ) := by dsimp only [Mb]; push_cast; rfl
  have hMhiR : (Mhi : ℝ) = (r : ℝ) * (b_hi : ℝ) := by dsimp only [Mhi]; push_cast; rfl
  have hrR : (r : ℝ) = (q : ℝ) + 1 := by dsimp only [r]; push_cast; rfl
  have hqR : (q : ℝ) = (b : ℝ) + (b_hi : ℝ) := by exact_mod_cast hq_eq.symm
  have hbhiR : (b_hi : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hbhi_eq
  have h2Mb_eq : 2 * (Mb : ℝ) = (r : ℝ) * aR := by
    rw [hMbR, hrR, haR_eq, hqR, hbhiR]; ring
  have hbR2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
  -- Pointwise bound: `-1 ≤ L v` for ALL `v ∈ V`, AND `L v = -1` forces `m = Mb ∧ mhi = Mhi - 1`!
  have hlocal : ∀ v ∈ V, (-1 : ℝ) ≤ L v ∧
      (L v = -1 → (puncture D V v b).card = Mb ∧ (puncture D V v b_hi).card = Mhi - 1) := by
    intro v hv
    dsimp only [L]
    rw [hKφ_eq v hv]
    set m := (puncture D V v b).card
    set mhi := (puncture D V v b_hi).card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hppos v hv)
    have hm_le_mhi : m ≤ mhi := card_le_card (puncture_mono (by omega))
    have hlog_lb : 1 - (Mb : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (Mb : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hMb_pos hm_pos)
      have hinv : Real.log ((m : ℝ) / (Mb : ℝ)) = -Real.log ((Mb : ℝ) / (m : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      linarith only [h1, hinv]
    have hK_lb : ((puncture D V v b ∩ fanN).card : ℝ) * aR / (m : ℝ) ≤
        (∑ x ∈ puncture D V v b, φ x) / (m : ℝ) :=
      div_le_div_of_nonneg_right (hsum_φ_lb v hv) hm_pos.le
    by_cases hvf : v ∈ fanN
    · -- Case 2: `v ∈ fanN` ⇒ strictly `-1 < L v`!
      obtain ⟨c, hc_le, hcap, hm_lo, hmhi_lo⟩ := hfan v hv hvf
      have hφv : φ v = aR := by dsimp only [φ]; rw [ite_eq_left hvf]
      have hK_c : (((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR) / (m : ℝ) ≤
          (∑ x ∈ puncture D V v b, φ x) / (m : ℝ) := by
        have h1 : ((b : ℝ) + (r : ℝ) * (c : ℝ)) ≤ ((puncture D V v b ∩ fanN).card : ℝ) := by exact_mod_cast hcap
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 haR_nn) hm_pos.le).trans hK_lb
      have hc_le_bhi : c ≤ b_hi := by omega
      have hm_lbR : (Mb : ℝ) + ((b : ℝ) - 1) - (c : ℝ) ≤ (m : ℝ) := by
        have hsub : c ≤ Mb + (b - 1) := by dsimp only [Mb, r]; nlinarith only [hq5, hb2, hbhi_eq, hc_le_bhi]
        have hcast : ((Mb + (b - 1) - c : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
        rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
        linarith only [hcast]
      have hmhi_lbR : (Mhi : ℝ) + ((b_hi : ℝ) - 1) - (c : ℝ) ≤ (mhi : ℝ) := by
        have hsub : c ≤ Mhi + (b_hi - 1) := by dsimp only [Mhi, r]; nlinarith only [hq5, hb2, hbhi_eq, hc_le_bhi]
        have hcast : ((Mhi + (b_hi - 1) - c : ℕ) : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hmhi_lo
        rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b_hi), Nat.cast_one] at hcast
        linarith only [hcast]
      have hcR0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hc2R : 2 * (c : ℝ) ≤ (b_hi : ℝ) := by exact_mod_cast (by omega : 2 * c ≤ b_hi)
      have hnum_pos : (0 : ℝ) < (m : ℝ) * (((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1) -
          (Mb : ℝ) * (Mb : ℝ) + ((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR := by
        have hcoeff_pos : (0 : ℝ) < ((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1 := by
          nlinarith only [hMbR, hrR, hqR, haR_eq, hbR2, hc2R, hbhiR]
        have hstep1 := mul_le_mul_of_nonneg_right hm_lbR hcoeff_pos.le
        have hdiff : ((Mb : ℝ) + ((b : ℝ) - 1) - (c : ℝ)) *
              (((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1) -
            (Mb : ℝ) * (Mb : ℝ) + ((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR =
            (c : ℝ) * ((r : ℝ) * aR - 2 * (Mb : ℝ)) + (c : ℝ) * (c : ℝ) +
              (b : ℝ) * aR - ((b : ℝ) - 1) * ((b : ℝ) - 1) := by
          rw [haR_eq, hqR]; ring
        have hpos : (0 : ℝ) < (c : ℝ) * ((r : ℝ) * aR - 2 * (Mb : ℝ)) +
            (c : ℝ) * (c : ℝ) + (b : ℝ) * aR - ((b : ℝ) - 1) * ((b : ℝ) - 1) := by
          rw [hMbR, hrR, haR_eq, hqR, hbhiR]; nlinarith only [hbR2, hcR0]
        linarith only [hstep1, hdiff, hpos]
      have hdiv_pos : (0 : ℝ) < (((b_hi : ℝ) - 1 - (c : ℝ)) +
          (Mb : ℝ) * (1 - (Mb : ℝ) / (m : ℝ)) +
          (((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR) / (m : ℝ) - aR + 1) := by
        have heq : (((b_hi : ℝ) - 1 - (c : ℝ)) +
            (Mb : ℝ) * (1 - (Mb : ℝ) / (m : ℝ)) +
            (((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR) / (m : ℝ) - aR + 1) =
            ((m : ℝ) * (((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1) -
              (Mb : ℝ) * (Mb : ℝ) + ((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR) / (m : ℝ) := by
          field_simp [hm_pos.ne']; ring
        rw [heq]; exact div_pos hnum_pos hm_pos
      have hmul_log := mul_le_mul_of_nonneg_left hlog_lb hMb_pos.le
      have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (Mhi : ℝ)) + (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ))) +
          ((∑ x ∈ puncture D V v b, φ x) / (m : ℝ) - φ v) := by
        rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hmul_log, hK_c]
      exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
    · -- Case 1: `v ∉ fanN` (`φ v = 0`).
      obtain ⟨c, hc_le, hcap, hm_lo, hmhi_lo⟩ := hnonfan v hv hvf
      have hφv : φ v = 0 := by dsimp only [φ]; rw [ite_eq_right hvf]
      have hK_c : ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) ≤
          (∑ x ∈ puncture D V v b, φ x) / (m : ℝ) := by
        have h1 : (r : ℝ) * (c : ℝ) ≤ ((puncture D V v b ∩ fanN).card : ℝ) := by exact_mod_cast hcap
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 haR_nn) hm_pos.le).trans hK_lb
      have hK_nn : (0 : ℝ) ≤ (∑ x ∈ puncture D V v b, φ x) / (m : ℝ) :=
        div_nonneg (sum_nonneg fun x _ => hφ_nn x) hm_pos.le
      by_cases hgood : Mhi ≤ mhi ∧ Mb ≤ m
      · have hmhiR : (Mhi : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hgood.1
        have hmR : (Mb : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgood.2
        have hMlog_nn : 0 ≤ (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ)) :=
          mul_nonneg hMb_pos.le (Real.log_nonneg ((one_le_div hMb_pos).mpr hmR))
        have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (Mhi : ℝ)) + (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ))) +
            ((∑ x ∈ puncture D V v b, φ x) / (m : ℝ) - φ v) := by
          rw [hφv]; linarith only [hmhiR, hMlog_nn, hK_nn]
        exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
      · have hc_le_bhi : c ≤ b_hi := by omega
        have hm_lbR : (Mb : ℝ) - (c : ℝ) ≤ (m : ℝ) := by
          have hsub : c ≤ Mb := by dsimp only [Mb, r]; nlinarith only [hq5, hb2, hbhi_eq, hc_le_bhi]
          have hcast : ((Mb - c : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
          rw [Nat.cast_sub hsub] at hcast; exact hcast
        have hmhi_lbR : (Mhi : ℝ) - (c : ℝ) - 1 ≤ (mhi : ℝ) := by
          have hsub1 : c + 1 ≤ Mhi := by dsimp only [Mhi, r]; nlinarith only [hq5, hb2, hbhi_eq, hc_le_bhi]
          have hsub2 : 1 ≤ Mhi - c := by omega
          have hcast : ((Mhi - c - 1 : ℕ) : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hmhi_lo
          rw [Nat.cast_sub hsub2, Nat.cast_sub (by omega : c ≤ Mhi), Nat.cast_one] at hcast; exact hcast
        by_cases hmlt : m < Mb
        · -- Subcase 1b: `m < Mb` (`1 ≤ c`) ⇒ strictly `-1 < L v` (since `r * aR = 2 * Mb`)!
          have hc1 : 1 ≤ c := by omega
          have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
          have hm_lt_MbR : (m : ℝ) < (Mb : ℝ) := by exact_mod_cast hmlt
          have hnum_pos : (0 : ℝ) < (r : ℝ) * (c : ℝ) * aR - (Mb : ℝ) * (c : ℝ) - (c : ℝ) * (m : ℝ) := by
            have heq : (r : ℝ) * (c : ℝ) * aR - (Mb : ℝ) * (c : ℝ) - (c : ℝ) * (m : ℝ) =
                (c : ℝ) * ((Mb : ℝ) - (m : ℝ)) := by
              have := h2Mb_eq; nlinarith only [this]
            rw [heq]; exact mul_pos (by linarith only [hcR1]) (by linarith only [hm_lt_MbR])
          have hlog_c : -(Mb : ℝ) * (c : ℝ) / (m : ℝ) ≤ (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hlog_lb hMb_pos.le
            have h2 : -(Mb : ℝ) * (c : ℝ) / (m : ℝ) ≤ (Mb : ℝ) * (1 - (Mb : ℝ) / (m : ℝ)) := by
              rw [show (Mb : ℝ) * (1 - (Mb : ℝ) / (m : ℝ)) = (Mb : ℝ) * ((m : ℝ) - (Mb : ℝ)) / (m : ℝ)
                by field_simp [hm_pos.ne']]
              refine div_le_div_of_nonneg_right ?_ hm_pos.le
              nlinarith only [hm_lbR, hMb_pos]
            exact h2.trans h1
          have hdiv_pos : (0 : ℝ) < -((c : ℝ) + 1) + (-(Mb : ℝ) * (c : ℝ) / (m : ℝ)) +
              ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) + 1 := by
            have heq : -((c : ℝ) + 1) + (-(Mb : ℝ) * (c : ℝ) / (m : ℝ)) +
                ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) + 1 =
                ((r : ℝ) * (c : ℝ) * aR - (Mb : ℝ) * (c : ℝ) - (c : ℝ) * (m : ℝ)) / (m : ℝ) := by
              field_simp [hm_pos.ne']; ring
            rw [heq]; exact div_pos hnum_pos hm_pos
          have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (Mhi : ℝ)) + (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ))) +
              ((∑ x ∈ puncture D V v b, φ x) / (m : ℝ) - φ v) := by
            rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hlog_c, hK_c]
          exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
        · -- Subcase 1c: `Mb ≤ m` and `mhi < Mhi`!
          have hmge : Mb ≤ m := by omega
          have hmhilt : mhi < Mhi := by omega
          have hmR : (Mb : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmge
          have hmltR : (m : ℝ) < (Mhi : ℝ) := by exact_mod_cast (lt_of_le_of_lt hm_le_mhi hmhilt)
          have hlog_nn : 0 ≤ (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ)) :=
            mul_nonneg hMb_pos.le (Real.log_nonneg ((one_le_div hMb_pos).mpr hmR))
          by_cases hc0 : c = 0
          · -- `c = 0`: `mhi = Mhi - 1`, `Mb ≤ m`, so `-1 ≤ L v`, and `L v = -1 → m = Mb ∧ mhi = Mhi - 1`!
            have hmhi_eq : mhi = Mhi - 1 := by omega
            have hmhiR_eq : (mhi : ℝ) - (Mhi : ℝ) = -1 := by
              have h1 : 1 ≤ Mhi := by dsimp only [Mhi, r]; nlinarith
              rw [hmhi_eq, Nat.cast_sub h1, Nat.cast_one]; ring
            have hge : (-1 : ℝ) ≤ (((mhi : ℝ) - (Mhi : ℝ)) + (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ))) +
                ((∑ x ∈ puncture D V v b, φ x) / (m : ℝ) - φ v) := by
              rw [hφv, hmhiR_eq]; linarith only [hlog_nn, hK_nn]
            refine ⟨hge, fun heq => ⟨?_, hmhi_eq⟩⟩
            by_contra hne_m
            have hmg : Mb < m := by omega
            have hgt1 : (1 : ℝ) < (m : ℝ) / (Mb : ℝ) :=
              (one_lt_div hMb_pos).mpr (by exact_mod_cast hmg)
            have hlog_pos : (0 : ℝ) < (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ)) :=
              mul_pos hMb_pos (Real.log_pos hgt1)
            rw [hφv, hmhiR_eq] at heq
            linarith only [heq, hlog_pos, hK_nn]
          · -- `1 ≤ c`: strictly `-1 < L v` since `m < Mhi < r * aR`!
            have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
            have h1 : (Mhi : ℝ) < (r : ℝ) * aR := by
              rw [hMhiR, hrR, haR_eq, hqR, hbhiR]; nlinarith only [hbR2]
            have h2 : (m : ℝ) < (r : ℝ) * aR := lt_trans hmltR h1
            have hnum_pos : (0 : ℝ) < (c : ℝ) * ((r : ℝ) * aR - (m : ℝ)) :=
              mul_pos (by linarith only [hcR1]) (by linarith only [h2])
            have hdiv_pos : (0 : ℝ) < -((c : ℝ) + 1) + ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) + 1 := by
              have heq : -((c : ℝ) + 1) + ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) + 1 =
                  ((c : ℝ) * ((r : ℝ) * aR - (m : ℝ))) / (m : ℝ) := by
                field_simp [hm_pos.ne']; ring
              rw [heq]; exact div_pos hnum_pos hm_pos
            have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (Mhi : ℝ)) + (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ))) +
                ((∑ x ∈ puncture D V v b, φ x) / (m : ℝ) - φ v) := by
              rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hlog_nn, hK_c]
            exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
  -- Suppose for contradiction `V.card ≤ q * (q + 1)`!
  by_contra! hVle
  have hcancel : ∑ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v) = 0 := by
    have hpt : ∀ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v) =
        (∑ w ∈ V, μ v * ballKernel D V b v w * φ w) - μ v * φ v := by
      intro v _; rw [mul_sub, mul_sum]; congr 1
      refine sum_congr rfl fun w _ => by ring
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_comm]
    have hcol : ∀ w ∈ V, ∑ v ∈ V, μ v * ballKernel D V b v w * φ w = μ w * φ w := by
      intro w hw; rw [← sum_mul, ← hstat w hw]
    rw [sum_congr rfl hcol, sub_self]
  have hsplit : ∑ v ∈ V, μ v * L v =
      (∑ v ∈ V, μ v * ((((puncture D V v b_hi).card : ℝ) - (Mhi : ℝ)) +
          (Mb : ℝ) * Real.log (((puncture D V v b).card : ℝ) / (Mb : ℝ)))) +
      ∑ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => by dsimp only [L]; ring
  have hfree_ab : QFree D V (b + b_hi) := hq_eq.symm ▸ free
  have hbound := ballWalk_asymm_order_lower (a := b) (b := b_hi) (M₁ := (Mb : ℝ)) (M₂ := (Mhi : ℝ))
    (by omega) (by omega) hMb_pos hfree_ab hppos hnn hsum hstat
  have hMsumR : (Mb : ℝ) + (Mhi : ℝ) = ((q * r : ℕ) : ℝ) := by exact_mod_cast hMsum
  have hVleR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVle
  have havg_le : ∑ v ∈ V, μ v * L v ≤ -1 := by
    rw [hsplit, hcancel, add_zero]; linarith only [hbound, hMsumR, hVleR]
  -- Support `W = {v ∈ V | 0 < μ v}` achieves exact equality `L v = -1` everywhere!
  let W := V.filter (fun v => 0 < μ v)
  have hWV : W ⊆ V := filter_subset _ V
  have hWne : W.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    have h0 : ∑ v ∈ V, μ v = 0 := sum_eq_zero fun v hv => by
      have : v ∉ W := by rw [hE]; exact notMem_empty v
      have hle : μ v ≤ 0 := by
        by_contra! hpos; exact this (mem_filter.mpr ⟨hv, hpos⟩)
      exact le_antisymm hle (hnn v hv)
    linarith only [hsum, h0]
  have hW_eq : ∀ v ∈ W, L v = -1 := by
    intro v hv
    obtain ⟨hvV, hμpos⟩ := mem_filter.mp hv
    by_contra hne
    have hgt : (-1 : ℝ) < L v := lt_of_le_of_ne (hlocal v hvV).1 (Ne.symm hne)
    have hsum_gt : ∑ u ∈ V, μ u * (-1 : ℝ) < ∑ u ∈ V, μ u * L u :=
      sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hlocal u hu).1 (hnn u hu))
        ⟨v, hvV, mul_lt_mul_of_pos_left hgt hμpos⟩
    rw [← sum_mul, hsum, one_mul] at hsum_gt
    linarith only [hsum_gt, havg_le]
  have hW_closed : ∀ u ∈ W, outN D V u ⊆ W := by
    intro u hu w hw
    obtain ⟨huV, hμu⟩ := mem_filter.mp hu
    have hwV : w ∈ V := (mem_outN.mp hw).1
    have hw_punc : w ∈ puncture D V u b := by
      have h1 : w ∈ puncture D V u 1 := by
        rw [puncture, Icc_self, singleton_biUnion, bfs_one_eq_outN free (by omega) huV]; exact hw
      exact puncture_mono (by omega : 1 ≤ b) h1
    have hKpos : (0 : ℝ) < ballKernel D V b u w := by
      unfold ballKernel; rw [ite_eq_left hw_punc]
      exact div_pos zero_lt_one (Nat.cast_pos.mpr (hppos u huV))
    have hterm : 0 < μ u * ballKernel D V b u w := mul_pos hμu hKpos
    have hle_sum : μ u * ballKernel D V b u w ≤ ∑ x ∈ V, μ x * ballKernel D V b x w :=
      single_le_sum (fun x hx => mul_nonneg (hnn x hx) (hKnn x hx w hwV)) huV
    rw [← hstat w hwV] at hle_sum
    exact mem_filter.mpr ⟨hwV, lt_of_lt_of_le hterm hle_sum⟩
  -- Apply `TightPair.tight_pair_host` on `(D, W)` at `k = b`, `q - k = b + 1`, `q - 2k = 1`!
  have hWsize : W.card ≤ q * (q + 1) := (card_le_card hWV).trans hVle
  have hinner : ∀ v ∈ W, (q + 1) * b + 1 ≤ (ball D W v b).card := by
    intro v hv
    rw [ball_eq_of_outClosed hWV hW_closed hv b, ball_card_puncture (hWV hv) b]
    have := ((hlocal v (hWV hv)).2 (hW_eq v hv)).1
    dsimp only [Mb, r] at this; omega
  have houter : ∀ v ∈ W, (q + 1) * b_hi ≤ (ball D W v (q - b)).card := by
    intro v hv
    change (q + 1) * b_hi ≤ (ball D W v b_hi).card
    rw [ball_eq_of_outClosed hWV hW_closed hv b_hi, ball_card_puncture (hWV hv) b_hi]
    have := ((hlocal v (hWV hv)).2 (hW_eq v hv)).2
    have hMhi_pos : 1 ≤ Mhi := by dsimp only [Mhi, r]; nlinarith
    dsimp only [Mhi, r] at this hMhi_pos; omega
  have hsmall : ∀ v ∈ W, (q + 1) * (q - 2 * b) + 1 ≤ (ball D W v (q - 2 * b)).card := by
    intro v hv
    have h1 : q - 2 * b = 1 := by dsimp only [b]; omega
    rw [h1, ball_eq_of_outClosed hWV hW_closed hv 1, ball_card_puncture (hWV hv) 1,
        puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) (hWV hv), reg v (hWV hv)]
    omega
  apply LeanCH.BR.TightPair.tight_pair_host (free.mono_set hWV) (by dsimp only [b]; omega)
    hWne hWsize hinner houter hsmall
  have hmul : q * (q + 1) = (q + 1) * b + (q + 1) * b_hi := by
    rw [← Nat.mul_add, hq_eq, Nat.mul_comm]
  omega

/-! ### 3. Weapon 2: Even-`q` `k = b - 1` Tight-Pair Closure (`biregular_even_shift_tight_pair`) -/

/-- **Weapon 2 (ALL even `q = 2b ≥ 6`):**
In a `q`-free `(q + 1)`-out-regular host with no complete `C_{q+1}`-fan, if every vertex satisfies
`|P(v, b - 1)| ≥ (q + 1)(b - 1)` and `|P(v, b + 1)| ≥ (q + 1)(b + 1) - 1`, then `q(q + 1) < |V|`! -/
theorem even_shift_tight_pair {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq6 : 6 ≤ q) (heven : q % 2 = 0) (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N T, ¬ IsCompleteFan D V q N T)
    (hinner_p : ∀ v ∈ V, (q + 1) * (q / 2 - 1) ≤ (puncture D V v (q / 2 - 1)).card)
    (houter_p : ∀ v ∈ V, (q + 1) * (q / 2 + 1) - 1 ≤ (puncture D V v (q / 2 + 1)).card) :
    q * (q + 1) < V.card := by
  by_contra! hV
  set m := q / 2 - 1
  have h2m : 2 * m ≤ q := by dsimp only [m]; omega
  have hqm : q - m = q / 2 + 1 := by dsimp only [m]; omega
  have hq2m : q - 2 * m = 2 := by dsimp only [m]; omega
  have hinner : ∀ v ∈ V, (q + 1) * m + 1 ≤ (ball D V v m).card := by
    intro v hv; rw [ball_card_puncture hv m]; have := hinner_p v hv; omega
  have houter : ∀ v ∈ V, (q + 1) * (q / 2 + 1) ≤ (ball D V v (q - m)).card := by
    intro v hv; rw [hqm, ball_card_puncture hv (q / 2 + 1)]
    have := houter_p v hv
    have hpos : 1 ≤ (q + 1) * (q / 2 + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hsmall : ∀ v ∈ V, (q + 1) * (q - 2 * m) + 1 ≤ (ball D V v (q - 2 * m)).card := by
    intro v hv
    rw [hq2m, ball_card_puncture hv 2, puncture_card,
        show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2),
        bfs_one_eq_outN free (by omega) hv, reg v hv]
    have hL2 : q + 1 ≤ (bfs D V v 2).card := by
      by_contra! hlt
      exact noFan _ _ (bfs2_lt_implies_completeFan (by omega) free hv reg hlt).1
    omega
  apply LeanCH.BR.TightPair.tight_pair_host free h2m ne hV hinner houter hsmall
  have hmul : q * (q + 1) = (q + 1) * m + (q + 1) * (q / 2 + 1) := by
    have : m + (q / 2 + 1) = q := by dsimp only [m]; omega
    rw [← Nat.mul_add, this, Nat.mul_comm]
  omega

end LeanCH.Subdiagonal
