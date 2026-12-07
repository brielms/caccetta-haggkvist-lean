import checkpoints.subdiagonal.BallWalkAllow1

/-!
# Unified Shifted Ball-Walk Discharging (`Weapon 4` & `Weapon 5`)
(`checkpoints/subdiagonal/Weapon4And5.lean`)

Unifies **Weapon 4** (even `q = 2b ≥ 6`, radii `(b - 1, b + 1)`, height `α = q - 2`) and
**Weapon 5** (odd `q = 2b + 1 ≥ 9`, radii `(b - 1, b + 2)`, height `α = q - 3`) into ONE single
theorem `ballWalk_shifted_allow` at radii `(a_walk, b_walk) = (q / 2 - 1, q - (q / 2 - 1))`
with potential height `α = 2 * a_walk`:

- `2 * M₁ = (q + 1) * α` holds **identically** for both parities!
- `M₂ ≤ (q + 1) * α` holds whenever `q ≤ 3 * (q / 2 - 1)` (all even `q ≥ 6` and all odd `q ≥ 9`)!
- For **`v ∉ fanN`**: free `allow = 1` at `b_walk` for ALL `c ≥ 0` (`c = 0` equality set killed
  via out-closed stationary support `W = supp(μ_{a_walk})` + `TightPair.tight_pair_host` at
  `k = a_walk`, `q - 2 * a_walk ∈ {2, 3}`)!
- For **`w ∈ fanN`**: free `allow = 1` (even `q`) / `allow = 2` (odd `q`) at `b_walk` for ALL `c ≥ 0`,
  via the exact sum-of-squares identity `c² + a_walk² + 2 * a_walk - 1 > 0`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

private theorem walk_in_outClosed_w45 {D : CH.Digraph} {V W : Finset ℕ}
    (hclosed : ∀ u ∈ W, outN D V u ⊆ W) :
    ∀ {u x m}, u ∈ W → Walk D V u x m → Walk D W u x m ∧ x ∈ W
  | u, _, 0, hu, .refl _ => ⟨.refl u, hu⟩
  | u, _x, _ + 1, hu, .step hv huv wk =>
      have hvW : _ ∈ W := hclosed u hu (mem_outN.mpr ⟨hv, huv⟩)
      have ⟨wkW, hxW⟩ := walk_in_outClosed_w45 hclosed hvW wk
      ⟨.step hvW huv wkW, hxW⟩

private theorem walk_mono_set_w45 {D : CH.Digraph} {W V : Finset ℕ} (hWV : W ⊆ V) :
    ∀ {u x m}, Walk D W u x m → Walk D V u x m
  | _, _, _, .refl u => .refl u
  | _, _, _, .step hv huv wk => .step (hWV hv) huv (walk_mono_set_w45 hWV wk)

private theorem ball_eq_of_outClosed_w45 {D : CH.Digraph} {V W : Finset ℕ}
    (hWV : W ⊆ V) (hclosed : ∀ u ∈ W, outN D V u ⊆ W)
    {v : ℕ} (hv : v ∈ W) (s : ℕ) :
    ball D W v s = ball D V v s := by
  ext x
  simp only [mem_ball]
  constructor
  · rintro ⟨hxW, m, hm, wk⟩
    exact ⟨hWV hxW, m, hm, walk_mono_set_w45 hWV wk⟩
  · rintro ⟨_, m, hm, wk⟩
    obtain ⟨wkW, hxW⟩ := walk_in_outClosed_w45 hclosed hv wk
    exact ⟨hxW, m, hm, wkW⟩

set_option maxHeartbeats 600000 in
/-- **Unified Weapon 4 & Weapon 5 Shifted Ball-Walk Discharging Theorem:**
Valid for ALL even `q ≥ 6` (`(b - 1, b + 1)`, `α = q - 2`, `allow = 1` on both `v ∉ fanN` & `w ∈ fanN`)
and ALL odd `q ≥ 9` (`(b - 1, b + 2)`, `α = q - 3`, `allow = 1` on `v ∉ fanN` & `allow = 2` on `w ∈ fanN`)! -/
theorem ballWalk_shifted_allow {D : CH.Digraph} {V fanN : Finset ℕ} {q : ℕ}
    (hq6 : 6 ≤ q) (hq_fit : q ≤ 3 * (q / 2 - 1))
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hnonfan : ∀ v ∈ V, v ∉ fanN → ∃ c : ℕ, c ≤ q - (q / 2 - 1) ∧
      (q + 1) * c ≤ (puncture D V v (q / 2 - 1) ∩ fanN).card ∧
      (q + 1) * (q / 2 - 1) - c ≤ (puncture D V v (q / 2 - 1)).card ∧
      (q + 1) * (q - (q / 2 - 1)) - c - 1 ≤ (puncture D V v (q - (q / 2 - 1))).card)
    (hfan : ∀ w ∈ V, w ∈ fanN → ∃ c : ℕ, c ≤ q - (q / 2 - 1) ∧
      (q / 2 - 1) + (q + 1) * c ≤ (puncture D V w (q / 2 - 1) ∩ fanN).card ∧
      (q + 1) * (q / 2 - 1) + (q / 2 - 2) - c ≤ (puncture D V w (q / 2 - 1)).card ∧
      (q + 1) * (q - (q / 2 - 1)) + (q / 2 - 1) - c ≤ (puncture D V w (q - (q / 2 - 1))).card)
    (hsmall_eq : ∀ v ∈ V, puncture D V v (q / 2 - 1) ∩ fanN = ∅ →
      (q + 1) * (q - 2 * (q / 2 - 1)) ≤ (puncture D V v (q - 2 * (q / 2 - 1))).card) :
    q * (q + 1) < V.card := by
  classical
  set aw := q / 2 - 1
  set bw := q - aw
  set r := q + 1
  set M₁ : ℕ := r * aw
  set M₂ : ℕ := r * bw
  have haw2 : 2 ≤ aw := by dsimp only [aw]; omega
  have haw_le_bw : aw ≤ bw := by dsimp only [aw, bw]; omega
  have hq_eq : aw + bw = q := by dsimp only [aw, bw]; omega
  have hbw_le_2aw : bw ≤ 2 * aw := by dsimp only [aw, bw] at hq_fit ⊢; omega
  have hMsum : M₁ + M₂ = q * r := by
    dsimp only [M₁, M₂]; rw [← Nat.mul_add, hq_eq, Nat.mul_comm]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v aw).card := by
    intro v hv
    have h1 : q + 1 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v aw).card := card_le_card (puncture_mono (by omega))
    omega
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by dsimp only [M₁, r]; nlinarith only [hq6, haw2])
  have hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ ballKernel D V aw v w := by
    intro v _ w _; unfold ballKernel; split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hKsum : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V aw v w = 1 := by
    intro v hv
    unfold ballKernel
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hflt : V.filter (fun w => w ∈ puncture D V v aw) = puncture D V v aw := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    have hpR : ((puncture D V v aw).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hppos v hv).ne'
    rw [hflt, mul_one_div_cancel hpR]
  obtain ⟨μ, hnn, hsum, hstat⟩ := exists_markov_stationary ne hKnn hKsum
  let αN : ℕ := 2 * aw
  let αR : ℝ := (αN : ℝ)
  have hαR_eq : αR = 2 * (aw : ℝ) := by dsimp only [αR, αN]; push_cast; rfl
  have hαR_pos : (0 : ℝ) < αR := Nat.cast_pos.mpr (by dsimp only [αN]; omega)
  let φ : ℕ → ℝ := fun x => if x ∈ fanN then αR else 0
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => by dsimp only [φ]; split_ifs <;> [exact hαR_pos.le; exact le_rfl]
  let L : ℕ → ℝ := fun v =>
    ((((puncture D V v bw).card : ℝ) - (M₂ : ℝ)) +
        (M₁ : ℝ) * Real.log (((puncture D V v aw).card : ℝ) / (M₁ : ℝ))) +
      ((∑ w ∈ V, ballKernel D V aw v w * φ w) - φ v)
  have hKφ_eq : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V aw v w * φ w =
      (∑ x ∈ puncture D V v aw, φ x) / ((puncture D V v aw).card : ℝ) := by
    intro v hv
    have h1 : ∀ w ∈ V, ballKernel D V aw v w * φ w =
        if w ∈ puncture D V v aw then φ w / ((puncture D V v aw).card : ℝ) else 0 := by
      intro w _; unfold ballKernel; split_ifs <;> ring
    rw [sum_congr rfl h1, ← sum_filter, ← sum_div]
    congr 2
    ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
  have hsum_φ_lb : ∀ v ∈ V,
      ((puncture D V v aw ∩ fanN).card : ℝ) * αR ≤ ∑ x ∈ puncture D V v aw, φ x := by
    intro v _
    calc ((puncture D V v aw ∩ fanN).card : ℝ) * αR
        = ∑ _x ∈ puncture D V v aw ∩ fanN, αR := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ puncture D V v aw ∩ fanN, φ x :=
          sum_congr rfl fun x hx => by dsimp only [φ]; rw [ite_eq_left (mem_inter.mp hx).2]
      _ ≤ ∑ x ∈ puncture D V v aw, φ x :=
          sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => hφ_nn x
  have hM1R : (M₁ : ℝ) = (r : ℝ) * (aw : ℝ) := by dsimp only [M₁]; push_cast; rfl
  have hM2R : (M₂ : ℝ) = (r : ℝ) * (bw : ℝ) := by dsimp only [M₂]; push_cast; rfl
  have hrR : (r : ℝ) = (q : ℝ) + 1 := by dsimp only [r]; push_cast; rfl
  have h2M1_eq : 2 * (M₁ : ℝ) = (r : ℝ) * αR := by rw [hM1R, hαR_eq]; ring
  have hawR2 : (2 : ℝ) ≤ (aw : ℝ) := by exact_mod_cast haw2
  have hbw_le_α : (M₂ : ℝ) ≤ (r : ℝ) * αR := by
    rw [hM2R, hαR_eq]
    have h1 : (bw : ℝ) ≤ 2 * (aw : ℝ) := by exact_mod_cast hbw_le_2aw
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith only [h1, hr_nn]
  -- Pointwise bound: `-1 ≤ L v` for ALL `v ∈ V`, AND `L v = -1` forces `m₁ = M₁ ∧ m₂ = M₂ - 1 ∧ P(v, aw) ∩ fanN = ∅`!
  have hlocal : ∀ v ∈ V, (-1 : ℝ) ≤ L v ∧
      (L v = -1 → (puncture D V v aw).card = M₁ ∧ (puncture D V v bw).card = M₂ - 1 ∧
        puncture D V v aw ∩ fanN = ∅) := by
    intro v hv
    dsimp only [L]
    rw [hKφ_eq v hv]
    set m := (puncture D V v aw).card
    set mhi := (puncture D V v bw).card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hppos v hv)
    have hm_le_mhi : m ≤ mhi := card_le_card (puncture_mono haw_le_bw)
    have hlog_lb : 1 - (M₁ : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (M₁ : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hM1_pos hm_pos)
      have hinv : Real.log ((m : ℝ) / (M₁ : ℝ)) = -Real.log ((M₁ : ℝ) / (m : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      linarith only [h1, hinv]
    have hK_lb : ((puncture D V v aw ∩ fanN).card : ℝ) * αR / (m : ℝ) ≤
        (∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) :=
      div_le_div_of_nonneg_right (hsum_φ_lb v hv) hm_pos.le
    by_cases hvf : v ∈ fanN
    · -- Case 2: `v ∈ fanN` (`φ v = αR`) ⇒ strictly `-1 < L v` via `c² + aw² + 2 aw - 1 > 0`!
      obtain ⟨c, hc_le, hcap, hm_lo, hmhi_lo⟩ := hfan v hv hvf
      have hφv : φ v = αR := by dsimp only [φ]; rw [ite_eq_left hvf]
      have hK_c : (((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR) / (m : ℝ) ≤
          (∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) := by
        have h1 : ((aw : ℝ) + (r : ℝ) * (c : ℝ)) ≤ ((puncture D V v aw ∩ fanN).card : ℝ) := by exact_mod_cast hcap
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hαR_pos.le) hm_pos.le).trans hK_lb
      have hbw_le_q : bw ≤ q := by dsimp only [bw]; omega
      have hm_lbR : (M₁ : ℝ) + ((aw : ℝ) - 1) - (c : ℝ) ≤ (m : ℝ) := by
        have hsub : c ≤ M₁ + (aw - 1) := by dsimp only [M₁, r]; nlinarith only [hq6, haw2, hbw_le_q, hc_le]
        have hcast : ((M₁ + (aw - 1) - c : ℕ) : ℝ) ≤ (m : ℝ) := by
          have : q / 2 - 2 = aw - 1 := by dsimp only [aw]; omega
          rw [this] at hm_lo; exact_mod_cast hm_lo
        rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ aw), Nat.cast_one] at hcast
        linarith only [hcast]
      have hmhi_lbR : (M₂ : ℝ) + (aw : ℝ) - (c : ℝ) ≤ (mhi : ℝ) := by
        have hsub : c ≤ M₂ + aw := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw, hc_le]
        have hcast : ((M₂ + aw - c : ℕ) : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hmhi_lo
        rw [Nat.cast_sub hsub, Nat.cast_add] at hcast
        linarith only [hcast]
      have hcR0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hbwR_le : (c : ℝ) ≤ 2 * (aw : ℝ) := by exact_mod_cast (hc_le.trans hbw_le_2aw)
      have hcoeff_pos : (0 : ℝ) < (aw : ℝ) - (c : ℝ) + (M₁ : ℝ) - αR + 1 := by
        have hqR : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq6
        rw [hM1R, hrR, hαR_eq]; nlinarith only [hqR, hawR2, hbwR_le]
      have hnum_pos : (0 : ℝ) < (m : ℝ) * ((aw : ℝ) - (c : ℝ) + (M₁ : ℝ) - αR + 1) -
          (M₁ : ℝ) * (M₁ : ℝ) + ((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR := by
        have hstep1 := mul_le_mul_of_nonneg_right hm_lbR hcoeff_pos.le
        have hdiff : ((M₁ : ℝ) + ((aw : ℝ) - 1) - (c : ℝ)) *
              ((aw : ℝ) - (c : ℝ) + (M₁ : ℝ) - αR + 1) -
            (M₁ : ℝ) * (M₁ : ℝ) + ((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR =
            (c : ℝ) * ((r : ℝ) * αR - 2 * (M₁ : ℝ)) + (c : ℝ) * (c : ℝ) +
              (aw : ℝ) * (aw : ℝ) + 2 * (aw : ℝ) - 1 := by
          rw [hαR_eq]; ring
        have hpos : (0 : ℝ) < (c : ℝ) * ((r : ℝ) * αR - 2 * (M₁ : ℝ)) +
            (c : ℝ) * (c : ℝ) + (aw : ℝ) * (aw : ℝ) + 2 * (aw : ℝ) - 1 := by
          rw [← h2M1_eq]; nlinarith only [hawR2, hcR0]
        linarith only [hstep1, hdiff, hpos]
      have hdiv_pos : (0 : ℝ) < ((aw : ℝ) - (c : ℝ)) + (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m : ℝ)) +
          (((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR) / (m : ℝ) - αR + 1 := by
        have heq : ((aw : ℝ) - (c : ℝ)) + (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m : ℝ)) +
            (((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR) / (m : ℝ) - αR + 1 =
            ((m : ℝ) * ((aw : ℝ) - (c : ℝ) + (M₁ : ℝ) - αR + 1) -
              (M₁ : ℝ) * (M₁ : ℝ) + ((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR) / (m : ℝ) := by
          field_simp [hm_pos.ne']; ring
        rw [heq]; exact div_pos hnum_pos hm_pos
      have hmul_log := mul_le_mul_of_nonneg_left hlog_lb hM1_pos.le
      have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m : ℝ) / (M₁ : ℝ))) +
          ((∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) - φ v) := by
        rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hmul_log, hK_c]
      exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
    · -- Case 1: `v ∉ fanN` (`φ v = 0`).
      obtain ⟨c, hc_le, hcap, hm_lo, hmhi_lo⟩ := hnonfan v hv hvf
      have hφv : φ v = 0 := by dsimp only [φ]; rw [ite_eq_right hvf]
      have hK_c : ((r : ℝ) * (c : ℝ) * αR) / (m : ℝ) ≤
          (∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) := by
        have h1 : (r : ℝ) * (c : ℝ) ≤ ((puncture D V v aw ∩ fanN).card : ℝ) := by exact_mod_cast hcap
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hαR_pos.le) hm_pos.le).trans hK_lb
      have hK_nn : (0 : ℝ) ≤ (∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) :=
        div_nonneg (sum_nonneg fun x _ => hφ_nn x) hm_pos.le
      by_cases hgood : M₂ ≤ mhi ∧ M₁ ≤ m
      · have hmhiR : (M₂ : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hgood.1
        have hmR : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgood.2
        have hMlog_nn : 0 ≤ (M₁ : ℝ) * Real.log ((m : ℝ) / (M₁ : ℝ)) :=
          mul_nonneg hM1_pos.le (Real.log_nonneg ((one_le_div hM1_pos).mpr hmR))
        have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m : ℝ) / (M₁ : ℝ))) +
            ((∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) - φ v) := by
          rw [hφv]; linarith only [hmhiR, hMlog_nn, hK_nn]
        exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
      · have hbw_le_q : bw ≤ q := by dsimp only [bw]; omega
        have hm_lbR : (M₁ : ℝ) - (c : ℝ) ≤ (m : ℝ) := by
          have hsub : c ≤ M₁ := by dsimp only [M₁, r]; nlinarith only [hq6, haw2, hbw_le_q, hc_le]
          have hcast : ((M₁ - c : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
          rw [Nat.cast_sub hsub] at hcast; exact hcast
        have hmhi_lbR : (M₂ : ℝ) - (c : ℝ) - 1 ≤ (mhi : ℝ) := by
          have hsub1 : c + 1 ≤ M₂ := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw, hc_le]
          have hcast : ((M₂ - c - 1 : ℕ) : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hmhi_lo
          rw [Nat.cast_sub (by omega : 1 ≤ M₂ - c), Nat.cast_sub (by omega : c ≤ M₂), Nat.cast_one] at hcast
          exact hcast
        by_cases hmlt : m < M₁
        · -- Subcase 1b: `m < M₁` (`1 ≤ c`) ⇒ strictly `-1 < L v` (since `r * αR = 2 * M₁`)!
          have hc1 : 1 ≤ c := by omega
          have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
          have hm_lt_M1R : (m : ℝ) < (M₁ : ℝ) := by exact_mod_cast hmlt
          have hnum_pos : (0 : ℝ) < (r : ℝ) * (c : ℝ) * αR - (M₁ : ℝ) * (c : ℝ) - (c : ℝ) * (m : ℝ) := by
            have heq : (r : ℝ) * (c : ℝ) * αR - (M₁ : ℝ) * (c : ℝ) - (c : ℝ) * (m : ℝ) =
                (c : ℝ) * ((M₁ : ℝ) - (m : ℝ)) := by
              have := h2M1_eq; nlinarith only [this]
            rw [heq]; exact mul_pos (by linarith only [hcR1]) (by linarith only [hm_lt_M1R])
          have hlog_c : -(M₁ : ℝ) * (c : ℝ) / (m : ℝ) ≤ (M₁ : ℝ) * Real.log ((m : ℝ) / (M₁ : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hlog_lb hM1_pos.le
            have h2 : -(M₁ : ℝ) * (c : ℝ) / (m : ℝ) ≤ (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m : ℝ)) := by
              rw [show (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m : ℝ)) = (M₁ : ℝ) * ((m : ℝ) - (M₁ : ℝ)) / (m : ℝ)
                by field_simp [hm_pos.ne']]
              refine div_le_div_of_nonneg_right ?_ hm_pos.le
              nlinarith only [hm_lbR, hM1_pos]
            exact h2.trans h1
          have hdiv_pos : (0 : ℝ) < -((c : ℝ) + 1) + (-(M₁ : ℝ) * (c : ℝ) / (m : ℝ)) +
              ((r : ℝ) * (c : ℝ) * αR) / (m : ℝ) + 1 := by
            have heq : -((c : ℝ) + 1) + (-(M₁ : ℝ) * (c : ℝ) / (m : ℝ)) +
                ((r : ℝ) * (c : ℝ) * αR) / (m : ℝ) + 1 =
                ((r : ℝ) * (c : ℝ) * αR - (M₁ : ℝ) * (c : ℝ) - (c : ℝ) * (m : ℝ)) / (m : ℝ) := by
              field_simp [hm_pos.ne']; ring
            rw [heq]; exact div_pos hnum_pos hm_pos
          have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m : ℝ) / (M₁ : ℝ))) +
              ((∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) - φ v) := by
            rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hlog_c, hK_c]
          exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
        · -- Subcase 1c: `M₁ ≤ m` and `mhi < M₂`!
          have hmge : M₁ ≤ m := by omega
          have hmhilt : mhi < M₂ := by omega
          have hmR : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmge
          have hmltR : (m : ℝ) < (M₂ : ℝ) := by exact_mod_cast (lt_of_le_of_lt hm_le_mhi hmhilt)
          have hlog_nn : 0 ≤ (M₁ : ℝ) * Real.log ((m : ℝ) / (M₁ : ℝ)) :=
            mul_nonneg hM1_pos.le (Real.log_nonneg ((one_le_div hM1_pos).mpr hmR))
          by_cases hc0 : c = 0
          · have hmhi_eq : mhi = M₂ - 1 := by omega
            have hmhiR_eq : (mhi : ℝ) - (M₂ : ℝ) = -1 := by
              have h1 : 1 ≤ M₂ := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw]
              rw [hmhi_eq, Nat.cast_sub h1, Nat.cast_one]; ring
            have hge : (-1 : ℝ) ≤ (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m : ℝ) / (M₁ : ℝ))) +
                ((∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) - φ v) := by
              rw [hφv, hmhiR_eq]; linarith only [hlog_nn, hK_nn]
            refine ⟨hge, fun heq => ⟨?_, hmhi_eq, ?_⟩⟩
            · by_contra hne_m
              have hmg : M₁ < m := by omega
              have hgt1 : (1 : ℝ) < (m : ℝ) / (M₁ : ℝ) :=
                (one_lt_div hM1_pos).mpr (by exact_mod_cast hmg)
              have hlog_pos : (0 : ℝ) < (M₁ : ℝ) * Real.log ((m : ℝ) / (M₁ : ℝ)) :=
                mul_pos hM1_pos (Real.log_pos hgt1)
              rw [hφv, hmhiR_eq] at heq; linarith only [heq, hlog_pos, hK_nn]
            · by_contra hne_emp
              have hpos_card : (0 : ℝ) < ((puncture D V v aw ∩ fanN).card : ℝ) :=
                Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hne_emp))
              have hK_pos : (0 : ℝ) < (∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) :=
                lt_of_lt_of_le (div_pos (mul_pos hpos_card hαR_pos) hm_pos) hK_lb
              rw [hφv, hmhiR_eq] at heq; linarith only [heq, hlog_nn, hK_pos]
          · have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
            have h2 : (m : ℝ) < (r : ℝ) * αR := lt_of_lt_of_le hmltR hbw_le_α
            have hnum_pos : (0 : ℝ) < (c : ℝ) * ((r : ℝ) * αR - (m : ℝ)) :=
              mul_pos (by linarith only [hcR1]) (by linarith only [h2])
            have hdiv_pos : (0 : ℝ) < -((c : ℝ) + 1) + ((r : ℝ) * (c : ℝ) * αR) / (m : ℝ) + 1 := by
              have heq : -((c : ℝ) + 1) + ((r : ℝ) * (c : ℝ) * αR) / (m : ℝ) + 1 =
                  ((c : ℝ) * ((r : ℝ) * αR - (m : ℝ))) / (m : ℝ) := by
                field_simp [hm_pos.ne']; ring
              rw [heq]; exact div_pos hnum_pos hm_pos
            have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m : ℝ) / (M₁ : ℝ))) +
                ((∑ x ∈ puncture D V v aw, φ x) / (m : ℝ) - φ v) := by
              rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hlog_nn, hK_c]
            exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
  -- Suppose for contradiction `V.card ≤ q * (q + 1)`!
  by_contra! hVle
  have hcancel : ∑ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V aw v w * φ w) - φ v) = 0 := by
    have hpt : ∀ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V aw v w * φ w) - φ v) =
        (∑ w ∈ V, μ v * ballKernel D V aw v w * φ w) - μ v * φ v := by
      intro v _; rw [mul_sub, mul_sum]; congr 1
      refine sum_congr rfl fun w _ => by ring
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_comm]
    have hcol : ∀ w ∈ V, ∑ v ∈ V, μ v * ballKernel D V aw v w * φ w = μ w * φ w := by
      intro w hw; rw [← sum_mul, ← hstat w hw]
    rw [sum_congr rfl hcol, sub_self]
  have hsplit : ∑ v ∈ V, μ v * L v =
      (∑ v ∈ V, μ v * ((((puncture D V v bw).card : ℝ) - (M₂ : ℝ)) +
          (M₁ : ℝ) * Real.log (((puncture D V v aw).card : ℝ) / (M₁ : ℝ)))) +
      ∑ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V aw v w * φ w) - φ v) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => by dsimp only [L]; ring
  have hfree_ab : QFree D V (aw + bw) := hq_eq.symm ▸ free
  have hbound := ballWalk_asymm_order_lower (a := aw) (b := bw) (M₁ := (M₁ : ℝ)) (M₂ := (M₂ : ℝ))
    (by omega) (by omega) hM1_pos hfree_ab hppos hnn hsum hstat
  have hMsumR : (M₁ : ℝ) + (M₂ : ℝ) = ((q * r : ℕ) : ℝ) := by exact_mod_cast hMsum
  have hVleR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVle
  have havg_le : ∑ v ∈ V, μ v * L v ≤ -1 := by
    rw [hsplit, hcancel, add_zero]; linarith only [hbound, hMsumR, hVleR]
  let W := V.filter (fun v => 0 < μ v)
  have hWV : W ⊆ V := filter_subset _ V
  have hWne : W.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    have h0 : ∑ v ∈ V, μ v = 0 := sum_eq_zero fun v hv => by
      have : v ∉ W := by rw [hE]; exact notMem_empty v
      have hle : μ v ≤ 0 := by by_contra! hpos; exact this (mem_filter.mpr ⟨hv, hpos⟩)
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
    have hw_punc : w ∈ puncture D V u aw := by
      have h1 : w ∈ puncture D V u 1 := by
        rw [puncture, Icc_self, singleton_biUnion, bfs_one_eq_outN free (by omega) huV]; exact hw
      exact puncture_mono (by omega : 1 ≤ aw) h1
    have hKpos : (0 : ℝ) < ballKernel D V aw u w := by
      unfold ballKernel; rw [ite_eq_left hw_punc]
      exact div_pos zero_lt_one (Nat.cast_pos.mpr (hppos u huV))
    have hterm : 0 < μ u * ballKernel D V aw u w := mul_pos hμu hKpos
    have hle_sum : μ u * ballKernel D V aw u w ≤ ∑ x ∈ V, μ x * ballKernel D V aw x w :=
      single_le_sum (fun x hx => mul_nonneg (hnn x hx) (hKnn x hx w hwV)) huV
    rw [← hstat w hwV] at hle_sum
    exact mem_filter.mpr ⟨hwV, lt_of_lt_of_le hterm hle_sum⟩
  -- Kill `(D, W)` via `TightPair.tight_pair_host` at `k = aw`, `q - k = bw`, `q - 2k ∈ {2, 3}`!
  have hWsize : W.card ≤ q * (q + 1) := (card_le_card hWV).trans hVle
  have hinner : ∀ v ∈ W, (q + 1) * aw + 1 ≤ (ball D W v aw).card := by
    intro v hv
    rw [ball_eq_of_outClosed_w45 hWV hW_closed hv aw, ball_card_puncture (hWV hv) aw]
    have := ((hlocal v (hWV hv)).2 (hW_eq v hv)).1
    dsimp only [M₁, r] at this; omega
  have houter : ∀ v ∈ W, (q + 1) * bw ≤ (ball D W v (q - aw)).card := by
    intro v hv
    change (q + 1) * bw ≤ (ball D W v bw).card
    rw [ball_eq_of_outClosed_w45 hWV hW_closed hv bw, ball_card_puncture (hWV hv) bw]
    have := ((hlocal v (hWV hv)).2 (hW_eq v hv)).2.1
    have hM2_pos : 1 ≤ M₂ := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw]
    dsimp only [M₂, r] at this hM2_pos; omega
  have hsmall : ∀ v ∈ W, (q + 1) * (q - 2 * aw) + 1 ≤ (ball D W v (q - 2 * aw)).card := by
    intro v hv
    rw [ball_eq_of_outClosed_w45 hWV hW_closed hv (q - 2 * aw), ball_card_puncture (hWV hv) (q - 2 * aw)]
    have hemp := ((hlocal v (hWV hv)).2 (hW_eq v hv)).2.2
    have hsm : (q + 1) * (q - 2 * aw) ≤ (puncture D V v (q - 2 * aw)).card :=
      hsmall_eq v (hWV hv) hemp
    omega
  apply LeanCH.BR.TightPair.tight_pair_host (free.mono_set hWV) (by dsimp only [aw]; omega)
    hWne hWsize hinner houter hsmall
  have hmul : q * (q + 1) = (q + 1) * aw + (q + 1) * bw := by
    rw [← Nat.mul_add, hq_eq, Nat.mul_comm]
  omega

end LeanCH.Subdiagonal
