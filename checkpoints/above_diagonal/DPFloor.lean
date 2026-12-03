import checkpoints.above_diagonal.Core

/-!
# Multi-Step DP Puncture Floor with `t + 1` Free Jump (`checkpoints/above_diagonal/DPFloor.lean`)

Computes a closed-form `O(1)`-per-layer lower bound `dpMonotoneT1 q r d a jumpGain t` on
`|puncture F U z0 a|` inside a `q`-free completion `(F, U)` of minimum out-degree `d < r`,
given:
- strong induction `hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m` (NO `2*d - 5 ≤ q` restriction!),
- exact all-root floors `r * s ≤ |puncture F U z0 s|` for `s ≤ min t a`,
- full `r`-degree inside `puncture F U z0 (min t a - 1)`,
- and the `t + 1` free jump `t * r + jumpGain ≤ |puncture F U z0 (t + 1)|` (`jumpGain ≤ r`,
  arising from `puncture_D(z, t + 1) \ (N \ S) ⊆ puncture_F(z, t + 1)` with `jumpGain = r + h - N ≥ d`).
-/

set_option linter.style.longLine false

namespace LeanCH.AboveDiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-- Closed-form one-layer puncture growth step inside `(F, U)` of min out-degree `d`.
Combines `puncture_deficit_local` (`s1`), full-puncture `deficiency_bound_of_size` (`s2`),
and `mixed_failure_cost` at the transition shell `j = t0 ≥ 1` (`s3`). -/
def dpStep (q d M_prev M_curr : ℕ) (isT0 : Bool) : ℕ :=
  if M_curr = 0 then d
  else
    let qd := q * d
    let s1 := min d (d + 1 - (M_curr + q - 1) / q)
    let dM := M_curr - M_prev
    let s2 := if M_curr ≤ qd ∧ 0 < dM then min d (min dM (1 + (qd - M_curr) / dM)) else 0
    let s3 := if isT0 && decide (M_curr ≤ qd ∧ M_prev ≤ qd) then
      min d (min (qd - M_curr) ((qd - M_prev) / d)) else 0
    max s1 (max s2 s3)

theorem dpStep_le_d (q d M_prev M_curr : ℕ) (isT0 : Bool) :
    dpStep q d M_prev M_curr isT0 ≤ d := by
  unfold dpStep; dsimp only; split_ifs <;> omega

private theorem quad_s2_le {M dM s e0 : ℕ} (hsdM : s ≤ dM) (he0 : e0 < s) :
    (M + e0) + (dM + e0) * (s - 1 - e0) ≤ M + dM * (s - 1) := by
  zify [show e0 ≤ s - 1 by omega, show 1 ≤ s by omega]
  have hsdM_Z : (s : ℤ) ≤ dM := by exact_mod_cast hsdM
  nlinarith

private theorem quad_s3_le {d s e0 : ℕ} (hsd : s ≤ d) (he0 : e0 < s) :
    (d + e0) + (d + e0) * (s - 1 - e0) + e0 ≤ d * s := by
  rcases Nat.eq_zero_or_pos e0 with rfl | he0pos
  · simp only [Nat.sub_zero, Nat.add_zero]
    zify [show 1 ≤ s by omega]; nlinarith
  · zify [show e0 ≤ s - 1 by omega, show 1 ≤ s by omega]
    have hsdZ : (s : ℤ) ≤ d := by exact_mod_cast hsd
    have he1Z : (1 : ℤ) ≤ e0 := by exact_mod_cast he0pos
    nlinarith

theorem dpStep_sound {F : CH.Digraph} {U : Finset ℕ} {z0 q r d j M_prev M_curr : ℕ} {isT0 : Bool}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (d2 : 2 ≤ d) (dr : d < r) (rq : r ≤ q)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hjq : j + 1 ≤ q)
    (hprev : 1 ≤ j → M_prev ≤ (puncture F U z0 (j - 1)).card)
    (hcurr : M_curr ≤ (puncture F U z0 j).card)
    (hle : M_prev ≤ M_curr)
    (ht0 : isT0 = true → 1 ≤ j ∧ M_curr - M_prev = r ∧
      ∀ x ∈ puncture F U z0 (j - 1), r ≤ (outN F U x).card) :
    M_curr + dpStep q d M_prev M_curr isT0 ≤ (puncture F U z0 (j + 1)).card := by
  classical
  have hnxt := puncture_next_card F U z0 j
  have hch_d : CHdegAt q d := hInd d (by omega) dr
  by_cases hM0 : M_curr = 0
  · rw [hM0]; simp only [dpStep, ↓reduceIte, Nat.zero_add]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [puncture_next_card, puncture_zero, card_empty, Nat.zero_add, bfs_one_eq_outN free (by omega) hz0]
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
  -- `M_curr > 0`, so `j ≥ 1` and `puncture F U z0 j` is nonempty
  have hjpos : 1 ≤ j := by
    by_contra hj0
    have h0 : j = 0 := by omega
    subst h0; rw [puncture_zero, card_empty] at hcurr; omega
  have hPne : (puncture F U z0 j).Nonempty := card_pos.mp (by omega)
  let qd := q * d
  let s1 := min d (d + 1 - (M_curr + q - 1) / q)
  let dM := M_curr - M_prev
  let s2 := if M_curr ≤ qd ∧ 0 < dM then min d (min dM (1 + (qd - M_curr) / dM)) else 0
  let s3 := if isT0 && decide (M_curr ≤ qd ∧ M_prev ≤ qd) then
    min d (min (qd - M_curr) ((qd - M_prev) / d)) else 0
  have hstep_eq : dpStep q d M_prev M_curr isT0 = max s1 (max s2 s3) := by
    unfold dpStep; simp only [hM0, ↓reduceIte]; rfl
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
    have hch_m : CHdegAt q m := hInd m hm_pos (by omega)
    have harea : (puncture F U z0 j).card ≤ q * m := by
      have hm_lb : (M_curr + q - 1) / q + e0 ≤ m := by
        dsimp only [m, s1]; omega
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
              quad_s2_le (le_trans (min_le_right _ _) (min_le_left _ _)) he0_lt
      have hs_div : dM * (s - 1) ≤ qd - M_curr := by
        have hs_le : s - 1 ≤ (qd - M_curr) / dM := by dsimp only [s]; omega
        calc dM * (s - 1) ≤ dM * ((qd - M_curr) / dM) := Nat.mul_le_mul_left dM hs_le
          _ ≤ qd - M_curr := Nat.mul_div_le (qd - M_curr) dM
      dsimp only [qd] at hs_div; omega
    · omega
  have hs3 : M_curr + s3 ≤ (puncture F U z0 (j + 1)).card := by
    dsimp only [s3]
    split_ifs with hcond
    · obtain ⟨ht0b, hMb⟩ := Bool.and_eq_true_iff.mp hcond
      obtain ⟨hMle, hMple⟩ := of_decide_eq_true hMb
      obtain ⟨_, hdM_eq, hdegR⟩ := ht0 ht0b
      by_contra! hlt
      set s := min d (min (qd - M_curr) ((qd - M_prev) / d))
      set e0 := (puncture F U z0 j).card - M_curr
      have hPeq : (puncture F U z0 j).card = M_curr + e0 := by omega
      have he0_lt : e0 < s := by omega
      have hbfs_lt : (bfs F U z0 (j + 1)).card < s - e0 := by omega
      have hprev_j := hprev hjpos
      have hprev_card : (puncture F U z0 j).card =
          (puncture F U z0 (j - 1)).card + (bfs F U z0 j).card := by
        have := puncture_next_card F U z0 (j - 1)
        rwa [show j - 1 + 1 = j by omega] at this
      have hLj_le : (bfs F U z0 j).card ≤ r + e0 := by omega
      set Lj := bfs F U z0 j with hLj_def
      set h := max 1 (Lj.card + d - r)
      have h_le : h ≤ d + e0 := by dsimp only [h]; omega
      have hs_le_d : s ≤ d := min_le_left _ _
      by_cases hLj_small : Lj.card < h
      · have hLj0 : (bfs F U z0 j).card = 0 := by rw [← hLj_def]; dsimp only [h] at hLj_small; omega
        have hPprev_ne : (puncture F U z0 (j - 1)).Nonempty := card_pos.mp (by omega)
        have hdeg_in : ∀ v ∈ puncture F U z0 (j - 1), d ≤ (outN F (puncture F U z0 (j - 1)) v).card := by
          intro v hv
          have hsub : outN F U v ⊆ outN F (puncture F U z0 (j - 1)) v := by
            intro x hx
            have hx1 := puncture_step free hz0 (by omega) hv hx
            rw [puncture_succ, show j - 1 + 1 = j by omega] at hx1
            rcases mem_union.mp hx1 with h1 | h2
            · exact mem_outN.mpr ⟨h1, (mem_outN.mp hx).2⟩
            · exact absurd h2 (card_eq_zero.mp hLj0 ▸ notMem_empty x)
          exact (degD v (puncture_sub hz0 hv)).trans (card_le_card hsub)
        have hbig := hch_d F (puncture F U z0 (j - 1)) hPprev_ne hdeg_in
          (free.mono_set (puncture_sub hz0))
        have : (puncture F U z0 (j - 1)).card = M_curr + e0 := by rw [← hLj_def] at hLj0; omega
        have : e0 < qd - M_curr := lt_of_lt_of_le he0_lt (le_trans (min_le_right _ _) (min_le_left _ _))
        dsimp only [qd] at *; omega
      have hhn : h ≤ Lj.card := by omega
      have hnq : Lj.card ≤ 2 * q := by omega
      have hsafe : 1 ≤ d - (s - e0) ∨ Lj.card ≤ q := by
        by_cases h1 : 1 ≤ d - (s - e0)
        · exact Or.inl h1
        · right; omega
      have hmfc := mixed_failure_cost (k := j - 1) (r := r) (d := d) (h := h) (e := d - (s - e0))
        free hz0 hdegR (fun v hv => degD v (bfs_sub hz0 _ hv))
        (by omega) (by rw [show j - 1 + 1 = j by omega, ← hLj_def]; exact hnq)
        (le_max_left 1 _) (by rw [show j - 1 + 1 = j by omega, ← hLj_def]; exact hhn)
        (by rw [show j - 1 + 1 = j by omega, ← hLj_def]; dsimp only [h]; omega)
        (by rw [show j - 1 + 1 = j by omega, ← hLj_def]; exact hsafe)
        (by omega) (by rw [show j - 1 + 2 = j + 1 by omega]; omega) hch_d
      rw [show j - 1 + 1 = j by omega, ← hLj_def] at hmfc
      have hLj_q : Lj.card - q ≤ e0 := by omega
      have hterm_le : (puncture F U z0 (j - 1)).card + h + h * (d - (d - (s - e0) + 1)) + (Lj.card - q) ≤ qd := by
        have hdiff_eq : d - (d - (s - e0) + 1) = s - 1 - e0 := by omega
        rw [hdiff_eq]
        by_cases hh1 : Lj.card + d ≤ r
        · have hheq : h = 1 := by dsimp only [h]; omega
          have hLq0 : Lj.card - q = 0 := by omega
          have hs_q : s ≤ qd - M_curr := le_trans (min_le_right _ _) (min_le_left _ _)
          rw [hheq, hLq0]
          have : (puncture F U z0 (j - 1)).card ≤ M_curr + e0 := by omega
          omega
        · have hheq : h = Lj.card + d - r := by dsimp only [h]; omega
          have hPh : (puncture F U z0 (j - 1)).card + h = M_prev + (d + e0) := by omega
          have h1 : (puncture F U z0 (j - 1)).card + h + h * (s - 1 - e0) + (Lj.card - q) ≤
              M_prev + ((d + e0) + (d + e0) * (s - 1 - e0) + e0) := by
            have := Nat.mul_le_mul_right (s - 1 - e0) h_le
            omega
          have h2 := quad_s3_le hs_le_d he0_lt
          have h3 : d * s ≤ qd - M_prev := by
            have hs_div : s ≤ (qd - M_prev) / d := le_trans (min_le_right _ _) (min_le_right _ _)
            calc d * s ≤ d * ((qd - M_prev) / d) := Nat.mul_le_mul_left d hs_div
              _ ≤ qd - M_prev := Nat.mul_div_le (qd - M_prev) d
          omega
      dsimp only [qd] at hterm_le; omega
    · omega
  omega

/-- Iterated DP puncture lower bound with early exit once `q * d < M_curr`. -/
def dpIter (q d : ℕ) : ℕ → ℕ → ℕ → Bool → ℕ
  | 0, _, Mc, _ => Mc
  | s + 1, Mp, Mc, t0 =>
    if 0 < q ∧ q * d < Mc then Mc
    else dpIter q d s Mc (Mc + dpStep q d Mp Mc t0) false

theorem dpIter_sound {F : CH.Digraph} {U : Finset ℕ} {z0 q r d : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (d2 : 2 ≤ d) (dr : d < r) (rq : r ≤ q)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m) :
    ∀ (steps j M_prev M_curr : ℕ) (isT0 : Bool),
      j + steps ≤ q →
      (1 ≤ j → M_prev ≤ (puncture F U z0 (j - 1)).card) →
      M_curr ≤ (puncture F U z0 j).card →
      M_prev ≤ M_curr →
      (isT0 = true → 1 ≤ j ∧ M_curr - M_prev = r ∧
        ∀ x ∈ puncture F U z0 (j - 1), r ≤ (outN F U x).card) →
      dpIter q d steps M_prev M_curr isT0 ≤ (puncture F U z0 (j + steps)).card := by
  intro steps
  induction steps with
  | zero =>
    intro j _ M_curr _ _ _ hcurr _ _; simpa [dpIter] using hcurr
  | succ s ih =>
    intro j M_prev M_curr isT0 hq hprev hcurr hle ht0
    unfold dpIter
    split_ifs with hexit
    · exact hcurr.trans (card_le_card (puncture_mono (by omega)))
    · have hstep := dpStep_sound free hz0 degD d2 dr rq hInd (by omega) hprev hcurr hle ht0
      have hrec := ih (j + 1) M_curr (M_curr + dpStep q d M_prev M_curr isT0) false
        (by omega) (fun _ => by simpa using hcurr) hstep (by omega) (fun h => absurd h Bool.noConfusion)
      rwa [show j + 1 + s = j + (s + 1) by omega] at hrec

/-- Raw DP puncture lower bound with the `t + 1` free jump `M_{t+1} ≥ t * r + jumpGain`! -/
def dpRawT1 (q r d a jumpGain t : ℕ) : ℕ :=
  if a ≤ t then a * r
  else
    let Mp := if 1 ≤ t then (t - 1) * r else 0
    let Mc := t * r
    let Mc1 := max (Mc + dpStep q d Mp Mc (decide (1 ≤ t))) (Mc + jumpGain)
    dpIter q d (a - (t + 1)) Mc Mc1 false

/-- Monotone envelope `max_{s ≤ t} dpRawT1 q r d a jumpGain s`. -/
def dpMonotoneT1 (q r d a jumpGain : ℕ) : ℕ → ℕ
  | 0 => dpRawT1 q r d a jumpGain 0
  | t + 1 => max (dpMonotoneT1 q r d a jumpGain t) (dpRawT1 q r d a jumpGain (t + 1))

theorem dpRawT1_sound {F : CH.Digraph} {U : Finset ℕ} {z0 q r d a jumpGain t : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (degR : ∀ x ∈ puncture F U z0 (min t a - 1), r ≤ (outN F U x).card)
    (pref : ∀ s ≤ min t a, r * s ≤ (puncture F U z0 s).card)
    (hjump : t + 1 ≤ a → t * r + jumpGain ≤ (puncture F U z0 (t + 1)).card)
    (d2 : 2 ≤ d) (dr : d < r) (rq : r ≤ q)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (aq : a ≤ q) :
    dpRawT1 q r d a jumpGain t ≤ (puncture F U z0 a).card := by
  unfold dpRawT1
  by_cases hat : a ≤ t
  · simp only [hat, ↓reduceIte]
    have h := pref a (by omega); rwa [Nat.mul_comm] at h
  · simp only [hat, ↓reduceIte]
    have hta : t + 1 ≤ a := by omega
    have hmin : min t a = t := Nat.min_eq_left (by omega)
    let Mp := if 1 ≤ t then (t - 1) * r else 0
    let Mc := t * r
    have hprev : 1 ≤ t → Mp ≤ (puncture F U z0 (t - 1)).card := fun ht1 => by
      simp only [Mp, ht1, ↓reduceIte]
      have := pref (t - 1) (by omega); rwa [Nat.mul_comm] at this
    have hcurr : Mc ≤ (puncture F U z0 t).card := by
      have := pref t (by omega); rwa [Nat.mul_comm] at this
    have hle : Mp ≤ Mc := by
      dsimp only [Mp, Mc]; split_ifs
      · exact Nat.mul_le_mul_right r (by omega)
      · exact Nat.zero_le _
    have ht0 : decide (1 ≤ t) = true → 1 ≤ t ∧ Mc - Mp = r ∧
        ∀ x ∈ puncture F U z0 (t - 1), r ≤ (outN F U x).card := fun h1 => by
      have ht1 : 1 ≤ t := of_decide_eq_true h1
      refine ⟨ht1, ?_, by rwa [hmin] at degR⟩
      have hMp : Mp = (t - 1) * r := by simp only [Mp, ht1, ↓reduceIte]
      rw [hMp]
      have : t * r = (t - 1) * r + r := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]; rw [Nat.add_mul, one_mul]
      dsimp only [Mc]; omega
    have hstep := dpStep_sound free hz0 degD d2 dr rq hInd (by omega) hprev hcurr hle ht0
    have hMc1 : max (Mc + dpStep q d Mp Mc (decide (1 ≤ t))) (Mc + jumpGain) ≤
        (puncture F U z0 (t + 1)).card := max_le hstep (hjump hta)
    have hrec := dpIter_sound free hz0 degD d2 dr rq hInd (a - (t + 1)) (t + 1) Mc
      (max (Mc + dpStep q d Mp Mc (decide (1 ≤ t))) (Mc + jumpGain)) false (by omega)
      (fun _ => by simpa using hcurr) hMc1 (le_trans (Nat.le_add_right _ _) (le_max_left _ _))
      (fun h => absurd h Bool.noConfusion)
    rwa [show t + 1 + (a - (t + 1)) = a by omega] at hrec

theorem dpMonotoneT1_sound {F : CH.Digraph} {U : Finset ℕ} {z0 q r d a jumpGain t : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (degR : ∀ x ∈ puncture F U z0 (min t a - 1), r ≤ (outN F U x).card)
    (pref : ∀ s ≤ min t a, r * s ≤ (puncture F U z0 s).card)
    (hjump : t + 1 ≤ a → t * r + jumpGain ≤ (puncture F U z0 (t + 1)).card)
    (hjr : jumpGain ≤ r)
    (d2 : 2 ≤ d) (dr : d < r) (rq : r ≤ q)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (aq : a ≤ q) :
    dpMonotoneT1 q r d a jumpGain t ≤ (puncture F U z0 a).card := by
  induction t with
  | zero => exact dpRawT1_sound free hz0 degD degR pref hjump d2 dr rq hInd aq
  | succ t ih =>
    unfold dpMonotoneT1
    apply max_le
    · apply ih (fun x hx => degR x (puncture_mono (by omega) hx))
        (fun s hs => pref s (by omega))
      intro hta
      have hp := pref (t + 1) (by omega)
      have : (t + 1) * r = t * r + r := by rw [Nat.add_mul, one_mul]
      rw [Nat.mul_comm] at hp; omega
    · exact dpRawT1_sound free hz0 degD degR pref hjump d2 dr rq hInd aq

end LeanCH.AboveDiagonal
