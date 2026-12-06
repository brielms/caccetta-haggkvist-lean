import checkpoints.above_diagonal.AboveDiagonalAll

/-!
# Subdiagonal `d ≤ q` DP Floor & `|N| ≤ q²` Generalized Peeling Budget
(`checkpoints/subdiagonal/RetainedJumpAll.lean`)

Extends the above-diagonal `DPFloor` + `Core` retained-segment budget below the diagonal
(`r > q`) with ZERO edits to `checkpoints/above_diagonal/`:

1. **`dpStep_sound_le_q` & `dpIter_sound_le_q`:** Relaxes `DPFloor.dpStep_sound` when
   `isT0 = false` so `d ≤ q` (instead of `d < q`) is directly sound from `above_diagonal_all`,
   independent of `r`!
2. **`dpRawSubdiag` / `dpMonoSubdiag` / `dpMonoSubdiag_sound`:** Uniform multi-step DP puncture
   floor accepting ANY prefix floor `P : ℕ → ℕ` and auxiliary degree `d ≤ q`, plus the 1-piece
   linear lower bound `dpMonoSubdiag_ge_linear`.
3. **`peelCap` / `cheap_segment_le_sq` / `closed_shell_retained_budget_le_sq`:** Generalizes
   `Core.cheap_segment` and `Core.closed_shell_retained_budget` from `|N| ≤ 2 * q` to
   **`|N| ≤ q * q`** via `above_diagonal_all`, with exact peel sum
   `peelCap q |N| - peelCap q (|N| - h)` and safety `(N.card - 1) / q ≤ loss`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. `d ≤ q` DP Step & Iteration (`isT0 = false`) -/

private theorem quad_s2_le' {M dM s e0 : ℕ} (hsdM : s ≤ dM) (he0 : e0 < s) :
    (M + e0) + (dM + e0) * (s - 1 - e0) ≤ M + dM * (s - 1) := by
  zify [show e0 ≤ s - 1 by omega, show 1 ≤ s by omega]
  have hsdM_Z : (s : ℤ) ≤ dM := by exact_mod_cast hsdM
  nlinarith

/-- Soundness of `dpStep q d M_prev M_curr false` for ANY `2 ≤ d ≤ q` (NO `r ≤ q` required!),
using `above_diagonal_all` for all `1 ≤ m ≤ d`. -/
theorem dpStep_sound_le_q {F : CH.Digraph} {U : Finset ℕ} {z0 q d j M_prev M_curr : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (d2 : 2 ≤ d) (dq : d ≤ q) (hjq : j + 1 ≤ q)
    (hprev : 1 ≤ j → M_prev ≤ (puncture F U z0 (j - 1)).card)
    (hcurr : M_curr ≤ (puncture F U z0 j).card)
    (hle : M_prev ≤ M_curr) :
    M_curr + dpStep q d M_prev M_curr false ≤ (puncture F U z0 (j + 1)).card := by
  classical
  have hInd : ∀ m, 1 ≤ m → m ≤ d → CHdegAt q m := fun m _ hmd =>
    above_diagonal_all (hmd.trans dq)
  have hnxt := puncture_next_card F U z0 j
  have hch_d : CHdegAt q d := hInd d (by omega) le_rfl
  by_cases hM0 : M_curr = 0
  · rw [hM0]; simp only [dpStep, ↓reduceIte, Nat.zero_add]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [puncture_next_card, puncture_zero, card_empty, Nat.zero_add,
        bfs_one_eq_outN free (by omega) hz0]
      exact degD z0 hz0
    · by_cases hP0 : (puncture F U z0 j).card = 0
      · have h1 : (puncture F U z0 1).card ≤ (puncture F U z0 j).card :=
          card_le_card (puncture_mono hjpos)
        have hb1 : d ≤ (puncture F U z0 1).card := by
          rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hz0]
          exact degD z0 hz0
        omega
      · have hPne : (puncture F U z0 j).Nonempty := card_pos.mp (by omega)
        by_cases hbig : d ≤ (puncture F U z0 j).card
        · omega
        · have hpd := puncture_deficit_local free hz0 hjq degD (hInd 1 le_rfl (by omega)) hPne (by omega)
          omega
  have hjpos : 1 ≤ j := by
    by_contra hj0
    have h0 : j = 0 := by omega
    subst h0; rw [puncture_zero, card_empty] at hcurr; omega
  have hPne : (puncture F U z0 j).Nonempty := card_pos.mp (by omega)
  let qd := q * d
  let s1 := min d (d + 1 - (M_curr + q - 1) / q)
  let dM := M_curr - M_prev
  let s2 := if M_curr ≤ qd ∧ 0 < dM then min d (min dM (1 + (qd - M_curr) / dM)) else 0
  have hstep_eq : dpStep q d M_prev M_curr false = max s1 s2 := by
    unfold dpStep
    simp only [hM0, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Nat.max_zero]
    rfl
  rw [hstep_eq]
  have hs1 : M_curr + s1 ≤ (puncture F U z0 (j + 1)).card := by
    by_contra! hlt
    have hs1_pos : 1 ≤ s1 := by omega
    set e0 := (puncture F U z0 j).card - M_curr
    have hPeq : (puncture F U z0 j).card = M_curr + e0 := by omega
    set m := d - (s1 - 1 - e0)
    have hlt' : (bfs F U z0 (j + 1)).card < s1 - e0 := by omega
    have hm_pos : 1 ≤ m := by dsimp only [m]; omega
    have hm_le : m ≤ d := by dsimp only [m]; omega
    have hch_m : CHdegAt q m := hInd m hm_pos hm_le
    have harea : (puncture F U z0 j).card ≤ q * m := by
      have hm_lb : (M_curr + q - 1) / q + e0 ≤ m := by dsimp only [m, s1]; omega
      have hmul1 : M_curr ≤ q * ((M_curr + q - 1) / q) := by
        have hlt_rem := Nat.lt_div_mul_add (a := M_curr + q - 1) (by omega : 0 < q)
        rw [Nat.mul_comm] at hlt_rem; omega
      have hmul2 : e0 ≤ q * e0 := Nat.le_mul_of_pos_left e0 (by omega)
      calc (puncture F U z0 j).card = M_curr + e0 := hPeq
        _ ≤ q * ((M_curr + q - 1) / q) + q * e0 := Nat.add_le_add hmul1 hmul2
        _ = q * ((M_curr + q - 1) / q + e0) := (Nat.mul_add _ _ _).symm
        _ ≤ q * m := Nat.mul_le_mul_left q hm_lb
    have hpd := puncture_deficit_local free hz0 hjq degD hch_m hPne harea
    have : d < (bfs F U z0 (j + 1)).card + m := hpd
    dsimp only [m] at this; omega
  have hs2 : M_curr + s2 ≤ (puncture F U z0 (j + 1)).card := by
    dsimp only [s2]
    split_ifs with hcond
    · obtain ⟨hMle, hdMpos⟩ := hcond
      by_contra! hlt
      set s := min d (min dM (1 + (qd - M_curr) / dM))
      set e0 := (puncture F U z0 j).card - M_curr
      have hPeq : (puncture F U z0 j).card = M_curr + e0 := by omega
      have he0_lt : e0 < s := by omega
      have hbfs_lt : (bfs F U z0 (j + 1)).card < s - e0 := by omega
      have hprev_j := hprev hjpos
      have hprev_card : (puncture F U z0 j).card =
          (puncture F U z0 (j - 1)).card + (bfs F U z0 j).card := by
        have := puncture_next_card F U z0 (j - 1)
        rwa [show j - 1 + 1 = j by omega] at this
      have hLj_le : (bfs F U z0 j).card ≤ dM + e0 := by omega
      let P := puncture F U z0 j
      let Pprev := puncture F U z0 (j - 1)
      let Lj := bfs F U z0 j
      have hPsub : P ⊆ U := puncture_sub hz0
      have hdisj : Disjoint Pprev Lj := by
        apply disjoint_left.mpr
        intro x hx1 hx2
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
        exact disjoint_left.mp (bfs_disj i j (by have := (mem_Icc.mp hi).2; omega)) hxi hx2
      have hPsplit : P = Pprev ∪ Lj := by
        have := puncture_succ F U z0 (j - 1)
        rwa [show j - 1 + 1 = j by omega] at this
      have hdeg_prev : ∀ x ∈ Pprev, d ≤ (outN F P x).card := by
        intro x hx
        have hsub : outN F U x ⊆ outN F P x := by
          intro y hy
          have hyp := puncture_step free hz0 (by omega : (j - 1) + 1 ≤ q) hx hy
          rw [show j - 1 + 1 = j by omega] at hyp
          exact mem_outN.mpr ⟨hyp, (mem_outN.mp hy).2⟩
        exact (degD x (puncture_sub hz0 hx)).trans (card_le_card hsub)
      have hdeg_Lj : ∀ x ∈ Lj, d - (s - 1 - e0) ≤ (outN F P x).card := by
        intro x hx
        have hsub : outN F U x ⊆ outN F P x ∪ bfs F U z0 (j + 1) := by
          intro y hy
          have hyp := puncture_step free hz0 hjq (by change x ∈ P; rw [hPsplit]; exact mem_union_right _ hx) hy
          rw [puncture_succ] at hyp
          rcases mem_union.mp hyp with h1 | h2
          · exact mem_union_left _ (mem_outN.mpr ⟨h1, (mem_outN.mp hy).2⟩)
          · exact mem_union_right _ h2
        have hc := (degD x (bfs_sub hz0 j hx)).trans ((card_le_card hsub).trans (card_union_le _ _))
        omega
      have hmin1 : ∀ x ∈ P, 1 ≤ (outN F P x).card := by
        intro x hx
        rw [hPsplit] at hx
        rcases mem_union.mp hx with h1 | h2
        · have := hdeg_prev x h1; omega
        · have := hdeg_Lj x h2; have : s ≤ d := min_le_left _ _; omega
      have hdef := deficiency_bound_of_size hch_d (free.mono_set hPsub) hmin1 hPne
      have hzero : ∑ x ∈ Pprev, (d - (outN F P x).card) = 0 :=
        sum_eq_zero fun x hx => Nat.sub_eq_zero_of_le (hdeg_prev x hx)
      have hcostLj : ∑ x ∈ Lj, (d - (outN F P x).card) ≤ Lj.card * (s - 1 - e0) := by
        calc _ ≤ ∑ _x ∈ Lj, (s - 1 - e0) := sum_le_sum fun x hx => by have := hdeg_Lj x hx; omega
          _ = Lj.card * (s - 1 - e0) := sum_const_nat fun _ _ => rfl
      have hsum_split : ∑ x ∈ P, (d - (outN F P x).card) = ∑ x ∈ Lj, (d - (outN F P x).card) := by
        rw [hPsplit, sum_union hdisj, ← hPsplit, hzero, zero_add]
      rw [hsum_split] at hdef
      have hsum_le : P.card + ∑ x ∈ Lj, (d - (outN F P x).card) ≤ M_curr + dM * (s - 1) := by
        calc P.card + ∑ x ∈ Lj, (d - (outN F P x).card)
            ≤ (M_curr + e0) + Lj.card * (s - 1 - e0) := by change (puncture F U z0 j).card + _ ≤ _; rw [hPeq]; omega
          _ ≤ (M_curr + e0) + (dM + e0) * (s - 1 - e0) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hLj_le) _
          _ ≤ M_curr + dM * (s - 1) :=
              quad_s2_le' (le_trans (min_le_right _ _) (min_le_left _ _)) he0_lt
      have hs_div : dM * (s - 1) ≤ qd - M_curr := by
        have hs_le : s - 1 ≤ (qd - M_curr) / dM := by dsimp only [s]; omega
        calc dM * (s - 1) ≤ dM * ((qd - M_curr) / dM) := Nat.mul_le_mul_left dM hs_le
          _ ≤ qd - M_curr := Nat.mul_div_le (qd - M_curr) dM
      dsimp only [qd] at hs_div; omega
    · omega
  omega

/-- Multi-step `dpIter` soundness for `isT0 = false` and ANY `2 ≤ d ≤ q`. -/
theorem dpIter_sound_le_q {F : CH.Digraph} {U : Finset ℕ} {z0 q d : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (d2 : 2 ≤ d) (dq : d ≤ q) :
    ∀ steps j0 M_prev M_curr,
      j0 + steps ≤ q →
      (1 ≤ j0 → M_prev ≤ (puncture F U z0 (j0 - 1)).card) →
      M_curr ≤ (puncture F U z0 j0).card →
      M_prev ≤ M_curr →
      dpIter q d steps M_prev M_curr false ≤ (puncture F U z0 (j0 + steps)).card
  | 0, _, _, _, _, _, hcurr, _ => hcurr
  | steps + 1, j0, M_prev, M_curr, hjq, hprev, hcurr, hle => by
    unfold dpIter
    split_ifs with hstop
    · exact hcurr.trans (card_le_card (puncture_mono (by omega)))
    · have hstep := dpStep_sound_le_q free hz0 degD d2 dq (by omega) hprev hcurr hle
      have ih := dpIter_sound_le_q free hz0 degD d2 dq steps (j0 + 1) M_curr
        (M_curr + dpStep q d M_prev M_curr false) (by omega)
        (fun _ => by simpa only [Nat.add_sub_cancel] using hcurr) hstep (Nat.le_add_right _ _)
      rwa [show j0 + 1 + steps = j0 + (steps + 1) by omega] at ih

/-! ### 2. Arbitrary-Prefix Subdiagonal DP Floor (`dpRawSubdiag`, `dpMonoSubdiag`) -/

/-- Raw subdiagonal DP puncture floor starting from prefix floor `P : ℕ → ℕ` and retained jump `d`
(exact match for `dpRawT1_pref` with `jumpVal = max (P t) (P (t + 1) + d - r)`!). -/
def dpRawSubdiag (q r d a : ℕ) (P : ℕ → ℕ) (t : ℕ) : ℕ :=
  if a ≤ t then P a
  else
    let Mp := if 1 ≤ t then P (t - 1) else 0
    let Mc := P t
    let Mc1 := max (Mc + dpStep q d Mp Mc false) (max Mc (P (t + 1) + d - r))
    dpIter q d (a - (t + 1)) Mc Mc1 false

/-- Monotone envelope of `dpRawSubdiag` over prefix depths `0..t`. -/
def dpMonoSubdiag (q r d a : ℕ) (P : ℕ → ℕ) : ℕ → ℕ
  | 0 => dpRawSubdiag q r d a P 0
  | t + 1 => max (dpMonoSubdiag q r d a P t) (dpRawSubdiag q r d a P (t + 1))

theorem dpMonoSubdiag_mono_t (q r d a : ℕ) (P : ℕ → ℕ) :
    ∀ {t1 t2 : ℕ}, t1 ≤ t2 → dpMonoSubdiag q r d a P t1 ≤ dpMonoSubdiag q r d a P t2 := by
  intro t1 t2 hle
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

theorem dpRawSubdiag_le_dpMonoSubdiag (q r d a : ℕ) (P : ℕ → ℕ) :
    ∀ t, dpRawSubdiag q r d a P t ≤ dpMonoSubdiag q r d a P t
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

/-- Soundness of `dpRawSubdiag` for ANY monotone prefix floor `P` and ANY `2 ≤ d ≤ q`. -/
theorem dpRawSubdiag_sound {F : CH.Digraph} {U : Finset ℕ} {z q r d a t : ℕ} {P : ℕ → ℕ}
    (free : QFree F U q) (hz : z ∈ U) (deg : ∀ x ∈ U, d ≤ (outN F U x).card)
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (pref : ∀ s ≤ min t a, P s ≤ (puncture F U z s).card)
    (jump : t + 1 ≤ a → P (t + 1) + d - r ≤ (puncture F U z (t + 1)).card)
    (d2 : 2 ≤ d) (dq : d ≤ q) (aq : a ≤ q) :
    dpRawSubdiag q r d a P t ≤ (puncture F U z a).card := by
  unfold dpRawSubdiag
  split
  next atPrefix => exact pref a (by omega)
  next after =>
    have prev : P t ≤ (puncture F U z t).card := pref t (by omega)
    have hprev_m1 : 1 ≤ t → (if 1 ≤ t then P (t - 1) else 0) ≤ (puncture F U z (t - 1)).card := by
      intro ht1; simp only [ht1, ↓reduceIte]; exact pref (t - 1) (by omega)
    have hle_m1 : (if 1 ≤ t then P (t - 1) else 0) ≤ P t := by
      split_ifs with ht1
      · have := hPmono (t - 1); rwa [show t - 1 + 1 = t by omega] at this
      · exact Nat.zero_le _
    have hstep := dpStep_sound_le_q free hz deg d2 dq (by omega) hprev_m1 prev hle_m1
    have hmono1 : P t ≤ (puncture F U z (t + 1)).card :=
      prev.trans (card_le_card (puncture_mono (Nat.le_succ t)))
    have hcurr1 : max (P t + dpStep q d (if 1 ≤ t then P (t - 1) else 0) (P t) false)
        (max (P t) (P (t + 1) + d - r)) ≤ (puncture F U z (t + 1)).card :=
      max_le hstep (max_le hmono1 (jump (by omega)))
    have iter := dpIter_sound_le_q free hz deg d2 dq (a - (t + 1)) (t + 1) (P t)
      (max (P t + dpStep q d (if 1 ≤ t then P (t - 1) else 0) (P t) false)
        (max (P t) (P (t + 1) + d - r)))
      (by omega) (fun _ => by simpa only [Nat.add_sub_cancel] using prev)
      hcurr1 (le_trans (le_max_left _ _) (le_max_right _ _))
    rwa [show t + 1 + (a - (t + 1)) = a by omega] at iter

/-- Soundness of `dpMonoSubdiag` for ANY monotone prefix floor `P` and ANY `2 ≤ d ≤ q` (NO `P(s+1) - P(s) ≥ d` needed!). -/
theorem dpMonoSubdiag_sound {F : CH.Digraph} {U : Finset ℕ} {z q r d a t : ℕ} {P : ℕ → ℕ}
    (free : QFree F U q) (hz : z ∈ U) (deg : ∀ x ∈ U, d ≤ (outN F U x).card)
    (hPmono : ∀ s, P s ≤ P (s + 1)) (dr : d ≤ r)
    (pref : ∀ s ≤ min t a, P s ≤ (puncture F U z s).card)
    (jump : t + 1 ≤ a → P (t + 1) + d - r ≤ (puncture F U z (t + 1)).card)
    (d2 : 2 ≤ d) (dq : d ≤ q) (aq : a ≤ q) :
    dpMonoSubdiag q r d a P t ≤ (puncture F U z a).card := by
  induction t with
  | zero => exact dpRawSubdiag_sound free hz deg hPmono pref jump d2 dq aq
  | succ t ih =>
    apply max_le
    · apply ih (fun s hs => pref s (by omega))
      intro fit
      exact (show P (t + 1) + d - r ≤ P (t + 1) by omega).trans (pref (t + 1) (by omega))
    · exact dpRawSubdiag_sound free hz deg hPmono pref jump d2 dq aq

/-- Exact linear `dpIter` step (independent of `r`!): if `M_curr - M_prev = d` and
`M_curr + (s - 1) * d + (d - 1) * d ≤ q * d`, then `dpIter` adds `d` on every step. -/
theorem dpIter_linear_subdiag {q d : ℕ} (d2 : 2 ≤ d) :
    ∀ s M_prev M_curr, M_curr = M_prev + d →
      (s = 0 ∨ M_curr + (s - 1) * d + (d - 1) * d ≤ q * d) →
      M_curr + s * d ≤ dpIter q d s M_prev M_curr false
  | 0, _, _, _, _ => by simp [dpIter]
  | s + 1, M_prev, M_curr, hdiff, hcap => by
    unfold dpIter
    have hMpos : M_curr ≠ 0 := by omega
    have hcap' : M_curr + s * d + (d - 1) * d ≤ q * d := by
      rcases hcap with h0 | h1
      · omega
      · simpa only [Nat.add_sub_cancel] using h1
    have hMle : M_curr ≤ q * d := by omega
    split_ifs with hstop
    · omega
    · have hs2_ge : d ≤ (if M_curr ≤ q * d ∧ 0 < M_curr - M_prev then
          min d (min (M_curr - M_prev) (1 + (q * d - M_curr) / (M_curr - M_prev))) else 0) := by
        split_ifs with hcond
        · have hdM : M_curr - M_prev = d := by omega
          rw [hdM]
          have hdiv : d - 1 ≤ (q * d - M_curr) / d := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
            omega
          omega
        · omega
      have hstep_ge : d ≤ dpStep q d M_prev M_curr false := by
        unfold dpStep
        simp only [hMpos, ↓reduceIte]
        exact hs2_ge.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      have hstep_le : dpStep q d M_prev M_curr false ≤ d := dpStep_le_d q d M_prev M_curr false
      have hstep_eq : dpStep q d M_prev M_curr false = d := le_antisymm hstep_le hstep_ge
      rw [hstep_eq]
      have ih := dpIter_linear_subdiag d2 s M_curr (M_curr + d) rfl (by
        rcases Nat.eq_zero_or_pos s with rfl | hspos
        · exact Or.inl rfl
        · right
          have hmul : d + (s - 1) * d = s * d := by
            conv_rhs => rw [show s = (s - 1) + 1 by omega]
            rw [Nat.add_mul, one_mul]; omega
          calc M_curr + d + (s - 1) * d + (d - 1) * d
              = M_curr + (d + (s - 1) * d) + (d - 1) * d := by omega
            _ = M_curr + s * d + (d - 1) * d := by rw [hmul]
            _ ≤ q * d := hcap')
      have hmul : d + s * d = (s + 1) * d := by rw [Nat.add_mul, one_mul]; omega
      omega

/-- Clean 1-piece linear lower bound: `a * d ≤ dpMonoSubdiag q r d a P t` for ANY `t` whenever
`2 ≤ d`, `1 ≤ a`, `a + d ≤ q + 2`, `P 0 = 0`, and `P 1 ≤ r`! -/
theorem dpMonoSubdiag_ge_linear {q r d a t : ℕ} {P : ℕ → ℕ}
    (d2 : 2 ≤ d) (ha : 1 ≤ a) (hreach : a + d ≤ q + 2) (hP0 : P 0 = 0) (hP1 : P 1 ≤ r) :
    a * d ≤ dpMonoSubdiag q r d a P t := by
  have h0 : a * d ≤ dpRawSubdiag q r d a P 0 := by
    unfold dpRawSubdiag
    have hnot : ¬ a ≤ 0 := by omega
    simp only [hnot, ↓reduceIte, hP0, Nat.zero_add, ite_self]
    have hstep0 : dpStep q d 0 0 false = d := by simp [dpStep]
    have hmax0 : max d (max 0 (P 1 + d - r)) = d := by omega
    rw [hstep0, hmax0]
    have hlin := dpIter_linear_subdiag (q := q) d2 (a - 1) 0 d (Nat.zero_add d).symm (by
      rcases Nat.eq_zero_or_pos (a - 1) with hz | hpos
      · exact Or.inl hz
      · right
        have ha2 : 2 ≤ a := by omega
        have hsub : a - 1 - 1 = a - 2 := by omega
        have h1 : d + (a - 1 - 1) * d + (d - 1) * d = (a - 2 + d) * d := by
          rw [hsub]; zify [show 1 ≤ d by omega, ha2]; ring
        have h2 : (a - 2 + d) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
        omega)
    have heq : d + (a - 1) * d = a * d := by
      conv_rhs => rw [show a = (a - 1) + 1 by omega]
      rw [Nat.add_mul, one_mul]; omega
    omega
  exact h0.trans ((dpRawSubdiag_le_dpMonoSubdiag q r d a P 0).trans
    (dpMonoSubdiag_mono_t q r d a P (Nat.zero_le t)))

/-! ### 3. Generalized `|N| ≤ q²` Peeling Budget (`peelCap`, `cheap_segment_le_sq`, `closed_shell_retained_budget_le_sq`) -/

/-- Exact cumulative peeling cost `∑_{i=0}^{M-1} (i / q)`. -/
def peelCap (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | M + 1 => peelCap q M + M / q

theorem peelCap_mono {q M1 M2 : ℕ} (h : M1 ≤ M2) : peelCap q M1 ≤ peelCap q M2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem peelCap_le_of_le_two_q {q M : ℕ} (hM : M ≤ 2 * q) :
    peelCap q M = M - q := by
  induction M with
  | zero => simp [peelCap]
  | succ k ih =>
    unfold peelCap
    rw [ih (by omega)]
    by_cases hkq : k < q
    · have : k / q = 0 := Nat.div_eq_of_lt hkq
      omega
    · have h1 : k / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      omega

theorem peelCap_le_of_le_four_q {q M : ℕ} (hM : M ≤ 4 * q) :
    peelCap q M ≤ (M - q) + (M - 2 * q) + (M - 3 * q) := by
  induction M with
  | zero => simp [peelCap]
  | succ k ih =>
    unfold peelCap
    have ih' := ih (by omega)
    by_cases h1 : k < q
    · have : k / q = 0 := Nat.div_eq_of_lt h1; omega
    · by_cases h2 : k < 2 * q
      · have : k / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega); omega
      · by_cases h3 : k < 3 * q
        · have : k / q = 2 := Nat.div_eq_of_lt_le (by omega) (by omega); omega
        · have : k / q = 3 := Nat.div_eq_of_lt_le (by omega) (by omega); omega

/-- **Generalized peeling (`cheap_segment_le_sq`):**
For ANY `q`-free subset `N` with `N.card ≤ q * q` and ANY `h ≤ N.card`, there exists `S ⊆ N`
with `S.card = h`, every `z ∈ S` sending at most `(N.card - 1) / q` arcs into `N \ S`, and total
cross-arcs `∑ z ∈ S, |outN(N \ S, z)| ≤ peelCap q N.card - peelCap q (N.card - h)`. -/
theorem cheap_segment_le_sq {D : CH.Digraph} {N : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D N q) (cap : N.card ≤ q * q) :
    ∀ h, h ≤ N.card → ∃ S ⊆ N, S.card = h ∧
      (∀ z ∈ S, (outN D (N \ S) z).card ≤ (N.card - 1) / q) ∧
      (∑ z ∈ S, (outN D (N \ S) z).card) ≤ peelCap q N.card - peelCap q (N.card - h) := by
  classical
  intro h
  induction h with
  | zero => intro _; exact ⟨∅, empty_subset _, card_empty, by simp, by simp⟩
  | succ h ih =>
    intro hn
    obtain ⟨S, sn, sc, pt, tot⟩ := ih (by omega)
    let R := N \ S
    have rc : R.card + S.card = N.card := card_sdiff_add_card_eq_card sn
    have hReq : R.card = N.card - h := by omega
    have ne : R.Nonempty := card_pos.mp (by omega)
    have rs : R ⊆ N := sdiff_subset
    set m := (R.card - 1) / q
    have hmq : m + 1 ≤ q := by
      have hRpos : 1 ≤ R.card := card_pos.mpr ne
      have hRlt : R.card - 1 < q * q := by omega
      have hlt : (R.card - 1) / q < q := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr hRlt
      omega
    have hRle : R.card ≤ q * (m + 1) := by
      have hdiv_mod : q * m + (R.card - 1) % q = R.card - 1 := Nat.div_add_mod (R.card - 1) q
      have hmod_lt : (R.card - 1) % q < q := Nat.mod_lt (R.card - 1) (by omega)
      have hq1 : q * (m + 1) = q * m + q := by rw [Nat.mul_add, Nat.mul_one]
      have hRpos : 1 ≤ R.card := card_pos.mpr ne
      omega
    obtain ⟨x, xr, lx⟩ : ∃ x ∈ R, (outN D R x).card ≤ m := by
      by_contra! no
      have hbig := above_diagonal_all hmq D R ne (fun v hv => no v hv) (free.mono_set rs)
      omega
    obtain ⟨xn, xs⟩ := mem_sdiff.mp xr
    let T := insert x S
    have mono (v : ℕ) : (outN D (N \ T) v).card ≤ (outN D R v).card := by
      apply card_le_card
      intro y hy
      obtain ⟨⟨yn, yt⟩, edge⟩ := And.intro (mem_sdiff.mp (mem_outN.mp hy).1) (mem_outN.mp hy).2
      exact mem_outN.mpr ⟨mem_sdiff.mpr ⟨yn, fun ys => yt (mem_insert_of_mem ys)⟩, edge⟩
    have prev : (∑ z ∈ S, (outN D (N \ T) z).card) ≤ ∑ z ∈ S, (outN D R z).card :=
      sum_le_sum fun z _ => mono z
    have hmlt : m ≤ (N.card - 1) / q := Nat.div_le_div_right (by omega)
    have hpeel_step : peelCap q (N.card - h) = peelCap q (N.card - (h + 1)) + m := by
      have hsub : N.card - h = (N.card - (h + 1)) + 1 := by omega
      have harg : N.card - (h + 1) = R.card - 1 := by omega
      rw [hsub]
      change peelCap q (N.card - (h + 1)) + (N.card - (h + 1)) / q = peelCap q (N.card - (h + 1)) + m
      rw [harg]
    have hpeel_le : peelCap q (N.card - h) ≤ peelCap q N.card := peelCap_mono (Nat.sub_le _ _)
    have hpeel_le2 : peelCap q (N.card - (h + 1)) ≤ peelCap q (N.card - h) := peelCap_mono (by omega)
    refine ⟨T, insert_subset xn sn, by simp [T, xs, sc], ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with hzx | zs
      · rw [hzx]; exact (mono x).trans (lx.trans hmlt)
      · exact (mono z).trans (pt z zs)
    · change (∑ z ∈ insert x S, (outN D (N \ T) z).card) ≤ _
      rw [sum_insert xs]
      have mx := mono x
      have htot' : (∑ z ∈ S, (outN D (N \ T) z).card) ≤ peelCap q N.card - peelCap q (N.card - h) :=
        prev.trans tot
      omega

/-- **Generalized retained-segment budget (`closed_shell_retained_budget_le_sq`):**
Extends `Core.closed_shell_retained_budget` from `|N| ≤ 2 * q` to **`|N| ≤ q * q`** with
exact safety `(N.card - 1) / q ≤ loss` and peel cost `peelCap q N.card - peelCap q (N.card - h)`. -/
theorem closed_shell_retained_budget_le_sq {D : CH.Digraph} {V U N T : Finset ℕ} {q r d h loss : ℕ}
    (free : QFree D V q) (hq : 1 ≤ q)
    (nv : N ⊆ V) (un : Disjoint U N)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, r ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, r ≤ (outN D V z).card)
    (nq : N.card ≤ q * q) (hsize : h ≤ N.card)
    (width : N.card + d ≤ r + h) (safe : (N.card - 1) / q ≤ loss) (d1 : 1 ≤ d)
    (short : T.card + loss < r) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) + (peelCap q N.card - peelCap q (N.card - h)) := by
  classical
  obtain ⟨S, sn, sc, pt, total⟩ := cheap_segment_le_sq hq (free.mono_set nv) nq h hsize
  have ds : Disjoint U S := un.mono_right sn
  have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
    intro v vu
    have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
      intro x hx
      obtain ⟨xa, xmiss⟩ := mem_sdiff.mp hx
      refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
      rcases mem_union.mp (closedU v vu xa) with a | a
      · exact mem_union_left _ a
      · by_cases xs : x ∈ S
        · exact mem_union_right _ xs
        · exact (xmiss (mem_sdiff.mpr ⟨a, xs⟩)).elim
    have hcap := card_le_card hsub
    have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
    have size := card_sdiff_add_card_eq_card sn
    have := degU v vu
    omega
  have keep : ∀ z ∈ S, loss + 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
    intro z zs
    have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      rcases mem_union.mp (closedN z (sn zs) hx) with a | xt
      · apply mem_union_left
        rcases mem_union.mp a with xu | xn
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xt
    have lc := (card_le_card splitHeads).trans (card_union_le _ _)
    have uc := card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)
    have := degN z (sn zs)
    omega
  have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
    intro v hv
    rcases mem_union.mp hv with a | a
    · exact d1.trans (core v a)
    · have := keep v a
      have := pt v a
      omega
  have zero : ∑ z ∈ U, (d - (outN D (U ∪ S) z).card) = 0 :=
    sum_eq_zero fun z hz => Nat.sub_eq_zero_of_le (core z hz)
  have costs : (∑ z ∈ S, (d - (outN D (U ∪ S) z).card)) ≤
      h * (d - (loss + 1)) + (peelCap q N.card - peelCap q (N.card - h)) := by
    calc _ ≤ ∑ z ∈ S, (d - (loss + 1) + (outN D (N \ S) z).card) :=
          sum_le_sum fun z hz => by have := keep z hz; omega
      _ = h * (d - (loss + 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := by
          rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), sc]
      _ ≤ _ := Nat.add_le_add_left total _
  refine ⟨S, sn, sc, pos, ?_⟩
  rw [card_union_of_disjoint ds, sum_union ds, zero, zero_add, sc]
  omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.dpStep_sound_le_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.dpStep_sound_le_q
/-- info: 'LeanCH.Subdiagonal.dpMonoSubdiag_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.dpMonoSubdiag_sound
/-- info: 'LeanCH.Subdiagonal.closed_shell_retained_budget_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_shell_retained_budget_le_sq
