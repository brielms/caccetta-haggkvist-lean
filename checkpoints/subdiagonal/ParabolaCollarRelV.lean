import checkpoints.subdiagonal.LinearCollarRelV
import checkpoints.subdiagonal.SuperRelV

/-!
# Closed-Form `Φ`-Potential DP Bounds & Uniform Subdiagonal Collar Wedge (`70 r² < q³`)
(`checkpoints/subdiagonal/ParabolaCollarRelV.lean`)

Proves the **uniform, zero-table** closed-form DP and symmetric `SuperRelV` subdiagonal collar engine:

1. **General-`d` DP Soundness (`dpStep_sound_of_ch`, `dpIter_sound_of_ch`):**
   Extends `RetainedJumpAll.dpStep_sound_le_q` to arbitrary `2 ≤ d` under inductive
   `hInd : ∀ m, 1 ≤ m → m ≤ d → CHdegAt q m` (including `d > q`).
2. **Pure-`ℕ` Closed-Form `dpIter` Lower Bounds & Universal `peelCap` Bound:**
   - `dpIter_ge_s1_bernoulli`: `(q + m) * (q * d - dpIter ...) ≤ q * (q * d - M_curr)` for ALL `2 ≤ d`.
   - `dpIter_ge_s1_pade2`: `(2 * q + m) * (2 * q + m - 1) * (q * d - dpIter ...) ≤ 2 * q * (2 * q - 1) * (q * d - M_curr)`.
   - `dpIter_ge_stage1_linear`: exact linear growth `M₀ + m * s ≤ dpIter ...` before the cap.
   - `dpIter_ge_phi_potential` & `dpIter_ge_parabola`: 15-line pure-`ℕ` potential
     `Φ(dM, G) = dM + G / dM` dropping by `≥ 1` per step ⇒
     `4 * s² * (q * d - dpIter ...) ≤ (s * (s + 1 - m) + G_base)²` with ZERO case splits!
   - `peelCap_le_sq_sub`: `2 * q * peelCap q M ≤ M * M - q * q` for ALL `1 ≤ q ≤ M`.
3. **Generalized Collar Floor `pLinC`, Safety & Symmetric `SuperRelV` (`closed_layer_super_relV_sum_subdiag`):**
   Handles ALL `q + 2 ≤ r` (`c = (r - 1) / q`, `pLinC r c s = (r - c) * s + c`, specializing to
   `pLin r` when `r ≤ 2 * q`) with unconditional safety `(N.card - 1) / q ≤ e + c`.
4. **Parallelogram-Law Remainder-Free Pair-Reach Summation (`dpRawSubdiag_pair_stage1_lower`,
   `dpRawSubdiag_pair_phi_lower`):**
   Shared with `UniformSubdiagDelta.lean`.
5. **Headline Uniform Unconditional Theorems (ZERO `q`-by-`q` Tables!):**
   - `subdiag_parabola_collar_floor_70`: ALL `q + 2 ≤ r` with **`70 * r ^ 2 < q ^ 3`**
     (breaking `r = 2 * q` unconditionally at `q ≥ 281` and extending to `r > 2 * q, 3 * q, ...`!).
   - `subdiag_pLin_collar_floor_70`: `pLin r` specialization for `q + 2 ≤ r ≤ 2 * q ∧ 70 * r ^ 2 < q ^ 3`.
   - `subdiag_lin_collar_floor_q2_ge_65`: uniform global `pLin (q + 2)` for ALL **`65 ≤ q`**!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. General-`d` DP Step & Iteration Soundness (`dpStep_sound_of_ch`, `dpIter_sound_of_ch`) -/

private theorem quad_s2_le_gen {M dM s e0 : ℕ} (hsdM : s ≤ dM) (he0 : e0 < s) :
    (M + e0) + (dM + e0) * (s - 1 - e0) ≤ M + dM * (s - 1) := by
  zify [show e0 ≤ s - 1 by omega, show 1 ≤ s by omega]
  have hsdM_Z : (s : ℤ) ≤ dM := by exact_mod_cast hsdM
  nlinarith

/-- Soundness of `dpStep q d M_prev M_curr false` for ANY `2 ≤ d` under inductive
`hInd : ∀ m, 1 ≤ m → m ≤ d → CHdegAt q m` (generalizing `dpStep_sound_le_q` beyond `d ≤ q`). -/
theorem dpStep_sound_of_ch {F : CH.Digraph} {U : Finset ℕ} {z0 q d j M_prev M_curr : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (hq1 : 1 ≤ q) (d2 : 2 ≤ d)
    (hInd : ∀ m, 1 ≤ m → m ≤ d → CHdegAt q m) (hjq : j + 1 ≤ q)
    (hprev : 1 ≤ j → M_prev ≤ (puncture F U z0 (j - 1)).card)
    (hcurr : M_curr ≤ (puncture F U z0 j).card)
    (hle : M_prev ≤ M_curr) :
    M_curr + dpStep q d M_prev M_curr false ≤ (puncture F U z0 (j + 1)).card := by
  classical
  have hnxt := puncture_next_card F U z0 j
  have hch_d : CHdegAt q d := hInd d (by omega) le_rfl
  by_cases hM0 : M_curr = 0
  · rw [hM0]; simp only [dpStep, ↓reduceIte, Nat.zero_add]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [puncture_next_card, puncture_zero, card_empty, Nat.zero_add,
        bfs_one_eq_outN free hq1 hz0]
      exact degD z0 hz0
    · have h1 : (puncture F U z0 1).card ≤ (puncture F U z0 j).card :=
        card_le_card (puncture_mono hjpos)
      have hb1 : d ≤ (puncture F U z0 1).card := by
        rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free hq1 hz0]
        exact degD z0 hz0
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
              quad_s2_le_gen (le_trans (min_le_right _ _) (min_le_left _ _)) he0_lt
      have hs_div : dM * (s - 1) ≤ qd - M_curr := by
        have hs_le : s - 1 ≤ (qd - M_curr) / dM := by dsimp only [s]; omega
        calc dM * (s - 1) ≤ dM * ((qd - M_curr) / dM) := Nat.mul_le_mul_left dM hs_le
          _ ≤ qd - M_curr := Nat.mul_div_le (qd - M_curr) dM
      dsimp only [qd] at hs_div; omega
    · omega
  omega

/-- Multi-step `dpIter` soundness for arbitrary `2 ≤ d` under inductive `hInd`. -/
theorem dpIter_sound_of_ch {F : CH.Digraph} {U : Finset ℕ} {z0 q d : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (hq1 : 1 ≤ q) (d2 : 2 ≤ d)
    (hInd : ∀ m, 1 ≤ m → m ≤ d → CHdegAt q m) :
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
    · have hstep := dpStep_sound_of_ch free hz0 degD hq1 d2 hInd (by omega) hprev hcurr hle
      have ih := dpIter_sound_of_ch free hz0 degD hq1 d2 hInd steps (j0 + 1) M_curr
        (M_curr + dpStep q d M_prev M_curr false) (by omega)
        (fun _ => by simpa only [Nat.add_sub_cancel] using hcurr) hstep (Nat.le_add_right _ _)
      rwa [show j0 + 1 + steps = j0 + (steps + 1) by omega] at ih

/-! ### 2. Pure-`ℕ` Closed-Form `dpIter` Lower Bounds & Universal `peelCap` Bound -/

/-- Monotonicity of `dpIter`: output is always at least `M_curr`. -/
theorem dpIter_ge_curr (q d : ℕ) :
    ∀ steps M_prev M_curr, M_curr ≤ dpIter q d steps M_prev M_curr false
  | 0, _, _ => le_rfl
  | steps + 1, M_prev, M_curr => by
    unfold dpIter
    split_ifs
    · exact le_rfl
    · exact (Nat.le_add_right M_curr _).trans (dpIter_ge_curr q d steps M_curr _)

/-- One-step `s1` shrinkage: `q * dpStep q d M_prev M_curr false ≥ q * d - M_curr` whenever `M_curr < q * d`! -/
theorem q_mul_dpStep_ge_gap {q d M_prev M_curr : ℕ} (hq1 : 1 ≤ q) (hMlt : M_curr < q * d) :
    q * d - M_curr ≤ q * dpStep q d M_prev M_curr false := by
  by_cases hM0 : M_curr = 0
  · subst hM0; simp [dpStep]
  · have hs1_le : min d (d + 1 - (M_curr + q - 1) / q) ≤ dpStep q d M_prev M_curr false := by
      unfold dpStep; simp only [hM0, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Nat.max_zero]
      exact le_max_left _ _
    have hdiv_le : (M_curr + q - 1) / q ≤ d := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < q)]
      omega
    have hmul_div : q * ((M_curr + q - 1) / q) < M_curr + q := by
      have := Nat.mul_div_le (M_curr + q - 1) q
      omega
    have hgap_le : q * d - M_curr ≤ q * (d + 1 - (M_curr + q - 1) / q) := by
      zify [show M_curr ≤ q * d by omega, show (M_curr + q - 1) / q ≤ d + 1 by omega]
      have hmul_divZ : (q : ℤ) * (((M_curr + q - 1) / q : ℕ) : ℤ) < (M_curr : ℤ) + (q : ℤ) := by
        exact_mod_cast hmul_div
      linarith
    have hmin_ge : q * d - M_curr ≤ q * min d (d + 1 - (M_curr + q - 1) / q) := by
      by_cases hle : d ≤ d + 1 - (M_curr + q - 1) / q
      · rw [min_eq_left hle]; omega
      · rw [min_eq_right (by omega)]; exact hgap_le
    exact hmin_ge.trans (Nat.mul_le_mul_left q hs1_le)

/-- **Bernoulli `s1` Lower Bound (ALL `2 ≤ d`, even `d > q`!):**
`(q + m) * (q * d - dpIter q d m M_prev M_curr false) ≤ q * (q * d - M_curr)`. -/
theorem dpIter_ge_s1_bernoulli {q d : ℕ} (hq1 : 1 ≤ q) :
    ∀ m M_prev M_curr,
      (q + m) * (q * d - dpIter q d m M_prev M_curr false) ≤ q * (q * d - M_curr) := by
  intro m
  induction m with
  | zero => intro _ _; simp [dpIter]
  | succ m ih =>
    intro M_prev M_curr
    unfold dpIter
    split_ifs with hstop
    · have h0 : q * d - M_curr = 0 := by omega
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    · by_cases hMlt : M_curr < q * d
      · set st := dpStep q d M_prev M_curr false
        have hgap := q_mul_dpStep_ge_gap (M_prev := M_prev) hq1 hMlt
        have hstep_gap : (q + 1) * (q * d - (M_curr + st)) ≤ q * (q * d - M_curr) := by
          by_cases hbig : q * d ≤ M_curr + st
          · rw [Nat.sub_eq_zero_of_le hbig, Nat.mul_zero]; exact Nat.zero_le _
          · zify [show M_curr ≤ q * d by omega, show M_curr + st ≤ q * d by omega] at hgap ⊢
            nlinarith
        have hih := ih M_curr (M_curr + st)
        set G' := q * d - dpIter q d m M_curr (M_curr + st) false
        have hmul1 : (q + 1) * ((q + m) * G') ≤ (q + 1) * (q * (q * d - (M_curr + st))) :=
          Nat.mul_le_mul_left (q + 1) hih
        have hmul2 : q * ((q + 1) * (q * d - (M_curr + st))) ≤ q * (q * (q * d - M_curr)) :=
          Nat.mul_le_mul_left q hstep_gap
        have hcomb : (q + 1) * (q + m) * G' ≤ q * (q * (q * d - M_curr)) := by
          have e1 : (q + 1) * (q + m) * G' = (q + 1) * ((q + m) * G') := by ring
          have e2 : (q + 1) * (q * (q * d - (M_curr + st))) = q * ((q + 1) * (q * d - (M_curr + st))) := by ring
          omega
        have hge : q * (q + (m + 1)) ≤ (q + 1) * (q + m) := by nlinarith
        have h1 : q * ((q + (m + 1)) * G') ≤ q * (q * (q * d - M_curr)) := by
          calc q * ((q + (m + 1)) * G') = q * (q + (m + 1)) * G' := by ring
            _ ≤ (q + 1) * (q + m) * G' := Nat.mul_le_mul_right G' hge
            _ ≤ q * (q * (q * d - M_curr)) := hcomb
        exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < q)
      · have hle : q * d ≤ dpIter q d m M_curr (M_curr + dpStep q d M_prev M_curr false) false :=
          (by omega : q * d ≤ M_curr).trans ((Nat.le_add_right _ _).trans (dpIter_ge_curr _ _ _ _ _))
        rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero]; exact Nat.zero_le _

/-- **`c = 2` Padé `s1` Lower Bound (ALL `2 ≤ d`, even `d > q`!):**
`(2 * q + m) * (2 * q + m + 1) * (q * d - dpIter ...) ≤ 2 * q * (2 * q + 1) * (q * d - M_curr)`. -/
theorem dpIter_ge_s1_pade2 {q d : ℕ} (hq1 : 1 ≤ q) :
    ∀ m M_prev M_curr,
      (2 * q + m) * (2 * q + m + 1) * (q * d - dpIter q d m M_prev M_curr false) ≤
        2 * q * (2 * q + 1) * (q * d - M_curr) := by
  intro m
  induction m with
  | zero => intro _ _; simp [dpIter]
  | succ m ih =>
    intro M_prev M_curr
    unfold dpIter
    split_ifs with hstop
    · have h0 : q * d - M_curr = 0 := by omega
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    · by_cases hMlt : M_curr < q * d
      · set st := dpStep q d M_prev M_curr false
        have hgap := q_mul_dpStep_ge_gap (M_prev := M_prev) hq1 hMlt
        have hstep_gap : (q + 1) * (q * d - (M_curr + st)) ≤ q * (q * d - M_curr) := by
          by_cases hbig : q * d ≤ M_curr + st
          · rw [Nat.sub_eq_zero_of_le hbig, Nat.mul_zero]; exact Nat.zero_le _
          · zify [show M_curr ≤ q * d by omega, show M_curr + st ≤ q * d by omega] at hgap ⊢
            nlinarith
        have hih := ih M_curr (M_curr + st)
        set G' := q * d - dpIter q d m M_curr (M_curr + st) false
        have hmul1 : (q + 1) * ((2 * q + m) * (2 * q + m + 1) * G') ≤
            (q + 1) * (2 * q * (2 * q + 1) * (q * d - (M_curr + st))) :=
          Nat.mul_le_mul_left (q + 1) hih
        have hmul2 : (2 * q * (2 * q + 1)) * ((q + 1) * (q * d - (M_curr + st))) ≤
            (2 * q * (2 * q + 1)) * (q * (q * d - M_curr)) :=
          Nat.mul_le_mul_left _ hstep_gap
        have hcomb : (q + 1) * (2 * q + m) * (2 * q + m + 1) * G' ≤
            q * (2 * q * (2 * q + 1) * (q * d - M_curr)) := by
          have e1 : (q + 1) * (2 * q + m) * (2 * q + m + 1) * G' =
              (q + 1) * ((2 * q + m) * (2 * q + m + 1) * G') := by ring
          have e2 : (q + 1) * (2 * q * (2 * q + 1) * (q * d - (M_curr + st))) =
              (2 * q * (2 * q + 1)) * ((q + 1) * (q * d - (M_curr + st))) := by ring
          have e3 : (2 * q * (2 * q + 1)) * (q * (q * d - M_curr)) =
              q * (2 * q * (2 * q + 1) * (q * d - M_curr)) := by ring
          omega
        have hge : q * ((2 * q + (m + 1)) * (2 * q + (m + 1) + 1)) ≤
            (q + 1) * (2 * q + m) * (2 * q + m + 1) := by
          nlinarith
        have h1 : q * ((2 * q + (m + 1)) * (2 * q + (m + 1) + 1) * G') ≤
            q * (2 * q * (2 * q + 1) * (q * d - M_curr)) := by
          calc q * ((2 * q + (m + 1)) * (2 * q + (m + 1) + 1) * G')
              = q * ((2 * q + (m + 1)) * (2 * q + (m + 1) + 1)) * G' := by ring
            _ ≤ (q + 1) * (2 * q + m) * (2 * q + m + 1) * G' := Nat.mul_le_mul_right G' hge
            _ ≤ q * (2 * q * (2 * q + 1) * (q * d - M_curr)) := hcomb
        exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < q)
      · have hle : q * d ≤ dpIter q d m M_curr (M_curr + dpStep q d M_prev M_curr false) false :=
          (by omega : q * d ≤ M_curr).trans ((Nat.le_add_right _ _).trans (dpIter_ge_curr _ _ _ _ _))
        rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero]; exact Nat.zero_le _

/-- **Stage-1 Linear Lower Bound (`dpIter_ge_stage1_linear`):**
Handles ANY `M_curr ≥ M₀` with `1 ≤ s ≤ M_curr - M_prev ≤ d` and `M₀ + m * s + (s - 1) * d ≤ q * d`! -/
theorem dpIter_ge_stage1_linear {q d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    ∀ m M_prev M_curr M₀,
      M_prev ≤ M_curr → s ≤ M_curr - M_prev → M_curr - M_prev ≤ d →
      M₀ ≤ M_curr → M₀ + m * s + (s - 1) * d ≤ q * d →
      M₀ + m * s ≤ dpIter q d m M_prev M_curr false := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ hM0 _; simpa [dpIter] using hM0
  | succ m ih =>
    intro M_prev M_curr M₀ hle hdM_lo hdM_hi hM0 hcap
    by_cases hnear : q * d ≤ M_curr + (s - 1) * d
    · have h1 : M₀ + (m + 1) * s ≤ M_curr := by omega
      exact h1.trans (dpIter_ge_curr q d (m + 1) M_prev M_curr)
    · have hMlt : M_curr < q * d := by omega
      unfold dpIter
      rw [ite_eq_right (by omega : ¬ (0 < q ∧ q * d < M_curr))]
      set st := dpStep q d M_prev M_curr false
      have hMpos : M_curr ≠ 0 := by omega
      have hst_ge : s ≤ st := by
        dsimp only [st]; unfold dpStep
        simp only [hMpos, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Nat.max_zero]
        have hcond : M_curr ≤ q * d ∧ 0 < M_curr - M_prev := ⟨by omega, by omega⟩
        rw [ite_eq_left hcond]
        have hdiv : s - 1 ≤ (q * d - M_curr) / (M_curr - M_prev) := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < M_curr - M_prev)]
          have h1 : (s - 1) * (M_curr - M_prev) ≤ (s - 1) * d := Nat.mul_le_mul_left _ hdM_hi
          omega
        have hs2 : s ≤ min d (min (M_curr - M_prev) (1 + (q * d - M_curr) / (M_curr - M_prev))) := by omega
        exact hs2.trans (le_max_right _ _)
      have hst_le : st ≤ d := dpStep_le_d q d M_prev M_curr false
      have hih := ih M_curr (M_curr + st) (M₀ + s) (Nat.le_add_right _ _)
        (by omega) (by omega) (by omega) (by
          have hmul : (m + 1) * s = s + m * s := by ring
          omega)
      have hmul : M₀ + (m + 1) * s = M₀ + s + m * s := by ring
      rwa [hmul]

/-- **One-Step `Φ`-Potential Contraction (`phi_step_drop`):**
For `1 ≤ dM ≤ d ≤ q` and `M_curr + st < q * d`, the integer potential
`Φ(dM, G) = dM + G / dM` (`G = q * d - M_curr`) drops by at least `1`! -/
private theorem phi_step_drop {q d M_prev M_curr : ℕ} (dq : d ≤ q)
    (hle : M_prev ≤ M_curr) (hdM1 : 1 ≤ M_curr - M_prev) (hdMd : M_curr - M_prev ≤ d)
    (hnext_lt : M_curr + dpStep q d M_prev M_curr false < q * d) :
    let st := dpStep q d M_prev M_curr false
    1 ≤ st ∧ st ≤ d ∧
      st + (q * d - (M_curr + st)) / st + 1 ≤ (M_curr - M_prev) + (q * d - M_curr) / (M_curr - M_prev) := by
  set st := dpStep q d M_prev M_curr false
  set dM := M_curr - M_prev
  set G := q * d - M_curr
  have hMpos : M_curr ≠ 0 := by omega
  have hMlt : M_curr < q * d := by omega
  set s1 := min d (d + 1 - (M_curr + q - 1) / q)
  set B := 1 + G / dM
  set s2 := min d (min dM B)
  have hst_eq : st = max s1 s2 := by
    dsimp only [st]; unfold dpStep
    simp only [hMpos, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Nat.max_zero]
    have hcond : M_curr ≤ q * d ∧ 0 < dM := ⟨by omega, by omega⟩
    rw [ite_eq_left hcond]
  have hs2_eq : s2 = min dM B := min_eq_right (le_trans (min_le_left _ _) hdMd)
  have hs1_le_B : s1 ≤ B := by
    have hq_pos : 0 < q := by omega
    have hmul_div : M_curr ≤ q * ((M_curr + q - 1) / q) := by
      have := Nat.lt_div_mul_add (a := M_curr + q - 1) hq_pos
      rw [Nat.mul_comm] at this; omega
    have hsub_le : d - (M_curr + q - 1) / q ≤ G / q := by
      rw [Nat.le_div_iff_mul_le hq_pos]
      by_cases hbig : d ≤ (M_curr + q - 1) / q
      · rw [Nat.sub_eq_zero_of_le hbig, Nat.zero_mul]; exact Nat.zero_le _
      · dsimp only [G]
        zify [show (M_curr + q - 1) / q ≤ d by omega, show M_curr ≤ q * d by omega] at hmul_div ⊢
        nlinarith
    have hdiv_mono : G / q ≤ G / dM := Nat.div_le_div_left (hdMd.trans dq) (by omega)
    dsimp only [s1, B]; omega
  have hst_lo : min dM B ≤ st := by rw [hst_eq, ← hs2_eq]; exact le_max_right _ _
  have hst_hi : st ≤ max dM B := by
    rw [hst_eq, hs2_eq]; exact max_le (hs1_le_B.trans (le_max_right _ _)) (min_le_left _ _ |>.trans (le_max_left _ _))
  have hst1 : 1 ≤ st := le_trans (le_min hdM1 (by dsimp only [B]; exact Nat.le_add_right 1 _)) hst_lo
  have hstd : st ≤ d := dpStep_le_d q d M_prev M_curr false
  -- Key 3-line pure-`ℕ` inequality: `G < st * (dM + B - st)`!
  have hprod_ge : dM * B ≤ st * (dM + B - st) := by
    have hle_sum : st ≤ dM + B := by omega
    zify [hle_sum]
    have h1 : (min dM B : ℤ) ≤ (st : ℤ) := by exact_mod_cast hst_lo
    have h2 : (st : ℤ) ≤ (max dM B : ℤ) := by exact_mod_cast hst_hi
    have hmid : (0 : ℤ) ≤ ((st : ℤ) - (dM : ℤ)) * ((B : ℤ) - (st : ℤ)) := by
      rcases le_total dM B with h | h
      · rw [min_eq_left h] at hst_lo; rw [max_eq_right h] at hst_hi
        exact mul_nonneg (by omega) (by omega)
      · rw [min_eq_right h] at hst_lo; rw [max_eq_left h] at hst_hi
        have : (0 : ℤ) ≤ ((dM : ℤ) - (st : ℤ)) * ((st : ℤ) - (B : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        linarith
    linarith
  have hG_lt : G < dM * B := by
    dsimp only [B]
    have := Nat.lt_mul_div_succ G (by omega : 0 < dM)
    rw [Nat.mul_add, Nat.mul_one] at this ⊢; omega
  have hdiv_lt : G / st < dM + B - st :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < st)).mpr (by rw [Nat.mul_comm]; exact hG_lt.trans_le hprod_ge)
  have hsub_div : (G - st) / st + 1 = G / st := by
    have hG_ge : st ≤ G := by omega
    have hrew : G = (G - st) + st := by omega
    conv_rhs => rw [hrew]
    rw [Nat.add_div_right _ (by omega : 0 < st)]
  have hG'_eq : q * d - (M_curr + st) = G - st := by dsimp only [G]; omega
  refine ⟨hst1, hstd, ?_⟩
  rw [hG'_eq]
  dsimp only [B] at hdiv_lt
  omega

/-- Core `Φ`-potential disjunction: after `m` steps of `dpIter`, either `q * d` is already reached
or the remaining gap `G_m = q * d - dpIter ...` satisfies `dM_m + G_m / dM_m + m ≤ Φ₀`! -/
theorem dpIter_phi_or_done {q d : ℕ} (dq : d ≤ q) :
    ∀ m M_prev M_curr,
      M_prev ≤ M_curr → 1 ≤ M_curr - M_prev → M_curr - M_prev ≤ d →
      q * d ≤ dpIter q d m M_prev M_curr false ∨
        ∃ dM_m, 1 ≤ dM_m ∧
          dM_m + (q * d - dpIter q d m M_prev M_curr false) / dM_m + m ≤
            (M_curr - M_prev) + (q * d - M_curr) / (M_curr - M_prev) := by
  intro m
  induction m with
  | zero =>
    intro M_prev M_curr _ hdM1 _
    right; exact ⟨M_curr - M_prev, hdM1, by simp [dpIter]⟩
  | succ m ih =>
    intro M_prev M_curr hle hdM1 hdMd
    unfold dpIter
    split_ifs with hstop
    · exact Or.inl hstop.2.le
    · set st := dpStep q d M_prev M_curr false
      by_cases hnext : q * d ≤ M_curr + st
      · exact Or.inl (hnext.trans (dpIter_ge_curr q d m M_curr (M_curr + st)))
      · obtain ⟨hst1, hstd, hdrop⟩ := phi_step_drop dq hle hdM1 hdMd (by omega)
        rcases ih M_curr (M_curr + st) (Nat.le_add_right _ _) (by omega) (by omega) with hdone | ⟨dM_m, hdM_pos, hphi⟩
        · exact Or.inl hdone
        · right
          refine ⟨dM_m, hdM_pos, ?_⟩
          have hsub : M_curr + st - M_curr = st := Nat.add_sub_cancel_left M_curr st
          rw [hsub] at hphi
          change st + (q * d - (M_curr + st)) / st + 1 ≤ _ at hdrop
          omega

/-- **Pure-`ℕ` `Φ`-Potential Theorem (`dpIter_ge_phi_potential`):**
For ANY `d ≤ q`, `1 ≤ M_curr - M_prev ≤ d`, and ANY `m` steps:
`4 * (q * d - dpIter q d m M_prev M_curr false) ≤ ((M_curr - M_prev) + (q * d - M_curr) / (M_curr - M_prev) + 1 - m) ^ 2`! -/
theorem dpIter_ge_phi_potential {q d : ℕ} (dq : d ≤ q) :
    ∀ m M_prev M_curr,
      M_prev ≤ M_curr → 1 ≤ M_curr - M_prev → M_curr - M_prev ≤ d →
      (4 : ℤ) * ((q * d - dpIter q d m M_prev M_curr false : ℕ) : ℤ) ≤
        ((((M_curr - M_prev) + (q * d - M_curr) / (M_curr - M_prev) : ℕ) : ℤ) + 1 - (m : ℤ)) ^ 2 := by
  intro m M_prev M_curr hle hdM1 hdMd
  rcases dpIter_phi_or_done dq m M_prev M_curr hle hdM1 hdMd with hdone | ⟨dM_m, hdM_pos, hphi⟩
  · rw [Nat.sub_eq_zero_of_le hdone, Nat.cast_zero, mul_zero]
    exact sq_nonneg _
  · set Gm := q * d - dpIter q d m M_prev M_curr false
    have hGm_lt : Gm < dM_m * (Gm / dM_m + 1) := by
      have := Nat.lt_mul_div_succ Gm (by omega : 0 < dM_m)
      rw [Nat.mul_add, Nat.mul_one] at this ⊢; omega
    have hGmZ : (Gm : ℤ) ≤ (dM_m : ℤ) * ((Gm / dM_m : ℕ) + 1 : ℤ) := by exact_mod_cast hGm_lt.le
    have hSZ : (dM_m : ℤ) + ((Gm / dM_m : ℕ) + 1 : ℤ) ≤
        ((((M_curr - M_prev) + (q * d - M_curr) / (M_curr - M_prev) : ℕ) : ℤ) + 1 - (m : ℤ)) := by
      omega
    have hamgm : (4 : ℤ) * ((dM_m : ℤ) * ((Gm / dM_m : ℕ) + 1 : ℤ)) ≤
        ((dM_m : ℤ) + ((Gm / dM_m : ℕ) + 1 : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((dM_m : ℤ) - ((Gm / dM_m : ℕ) + 1 : ℤ))]
    have hsq_mono : ((dM_m : ℤ) + ((Gm / dM_m : ℕ) + 1 : ℤ)) ^ 2 ≤
        ((((M_curr - M_prev) + (q * d - M_curr) / (M_curr - M_prev) : ℕ) : ℤ) + 1 - (m : ℤ)) ^ 2 := by
      have hnn : (0 : ℤ) ≤ (dM_m : ℤ) + ((Gm / dM_m : ℕ) + 1 : ℤ) := by positivity
      nlinarith
    linarith

/-- **Scaled `Φ`-Potential Parabola Bound (`dpIter_ge_parabola`):**
For ANY `s` with `1 ≤ s ≤ M_curr - M_prev ≤ d`, `M₀ ≤ M_curr`, and `s * (M_curr - M_prev) ≤ q * d - M₀`:
if `0 ≤ s * (s + 1 - m) + (q * d - M₀)`, then
`4 * s² * (q * d - dpIter q d m M_prev M_curr false) ≤ (s * (s + 1 - m) + (q * d - M₀))²`! -/
theorem dpIter_ge_parabola {q d m s M_prev M_curr M₀ : ℕ} (dq : d ≤ q)
    (hs1 : 1 ≤ s) (hle : M_prev ≤ M_curr) (hdMs : s ≤ M_curr - M_prev) (hdMd : M_curr - M_prev ≤ d)
    (hM0 : M₀ ≤ M_curr) (hcap_s : s * (M_curr - M_prev) ≤ q * d - M₀)
    (hlin_nn : (0 : ℤ) ≤ (s : ℤ) * ((s : ℤ) + 1 - (m : ℤ)) + ((q * d - M₀ : ℕ) : ℤ)) :
    (4 : ℤ) * (s : ℤ) ^ 2 * ((q * d - dpIter q d m M_prev M_curr false : ℕ) : ℤ) ≤
      ((s : ℤ) * ((s : ℤ) + 1 - (m : ℤ)) + ((q * d - M₀ : ℕ) : ℤ)) ^ 2 := by
  rcases dpIter_phi_or_done dq m M_prev M_curr hle (by omega) hdMd with hdone | ⟨_, _, hphi_inv⟩
  · rw [Nat.sub_eq_zero_of_le hdone, Nat.cast_zero, mul_zero]
    exact sq_nonneg _
  · have hphi := dpIter_ge_phi_potential dq m M_prev M_curr hle (by omega) hdMd
    set dM := M_curr - M_prev
    set G₀ := q * d - M_curr
    set Gbase := q * d - M₀
    have hG_le : G₀ ≤ Gbase := by dsimp only [G₀, Gbase]; omega
    -- Core 3-line bound: `s * (dM + G₀ / dM) ≤ s * s + Gbase` (works for ALL `s ≤ dM` with `s * dM ≤ Gbase`!)
    have hsPhi : s * (dM + G₀ / dM) ≤ s * s + Gbase := by
      have hdiv_le : dM * (G₀ / dM) ≤ G₀ := Nat.mul_div_le G₀ dM
      have hmul1 : s * (dM * (G₀ / dM)) ≤ s * Gbase :=
        (Nat.mul_le_mul_left s hdiv_le).trans (Nat.mul_le_mul_left s hG_le)
      have hmul2 : dM * (s * (dM + G₀ / dM)) ≤ s * (dM * dM) + s * Gbase := by
        have e1 : dM * (s * (dM + G₀ / dM)) = s * (dM * dM) + s * (dM * (G₀ / dM)) := by ring
        omega
      have hmul3 : s * (dM * dM) + s * Gbase ≤ dM * (s * s + Gbase) := by
        zify at hcap_s ⊢
        have hdMs_nn : (0 : ℤ) ≤ (dM : ℤ) - (s : ℤ) := by omega
        have hrem : (0 : ℤ) ≤ ((dM : ℤ) - (s : ℤ)) * ((Gbase : ℤ) - (s : ℤ) * (dM : ℤ)) :=
          mul_nonneg hdMs_nn (by linarith)
        nlinarith
      exact Nat.le_of_mul_le_mul_left (hmul2.trans hmul3) (by omega : 0 < dM)
    have hPhi_mul : (s : ℤ) * ((((dM + G₀ / dM : ℕ) : ℤ) + 1 - (m : ℤ))) ≤
        (s : ℤ) * ((s : ℤ) + 1 - (m : ℤ)) + (Gbase : ℤ) := by
      have hsPhiZ : (s : ℤ) * ((dM + G₀ / dM : ℕ) : ℤ) ≤ (s : ℤ) * (s : ℤ) + (Gbase : ℤ) := by
        exact_mod_cast hsPhi
      linarith
    have hPhi_nn : (0 : ℤ) ≤ (((dM + G₀ / dM : ℕ) : ℤ) + 1 - (m : ℤ)) := by
      have hm_le : m ≤ dM + G₀ / dM := (Nat.le_add_left m _).trans hphi_inv
      have hZ : (m : ℤ) ≤ ((dM + G₀ / dM : ℕ) : ℤ) := by exact_mod_cast hm_le
      linarith only [hZ]
    have hsq_le : ((s : ℤ) * ((((dM + G₀ / dM : ℕ) : ℤ) + 1 - (m : ℤ)))) ^ 2 ≤
        ((s : ℤ) * ((s : ℤ) + 1 - (m : ℤ)) + (Gbase : ℤ)) ^ 2 := by
      have hnn : (0 : ℤ) ≤ (s : ℤ) * ((((dM + G₀ / dM : ℕ) : ℤ) + 1 - (m : ℤ))) :=
        mul_nonneg (Nat.cast_nonneg s) hPhi_nn
      nlinarith
    have hmul_s2 := mul_le_mul_of_nonneg_left hphi (sq_nonneg (s : ℤ))
    have eL : (s : ℤ) ^ 2 * ((4 : ℤ) * ((q * d - dpIter q d m M_prev M_curr false : ℕ) : ℤ)) =
        (4 : ℤ) * (s : ℤ) ^ 2 * ((q * d - dpIter q d m M_prev M_curr false : ℕ) : ℤ) := by ring
    have eR : (s : ℤ) ^ 2 * ((((dM + G₀ / dM : ℕ) : ℤ) + 1 - (m : ℤ)) ^ 2) =
        ((s : ℤ) * ((((dM + G₀ / dM : ℕ) : ℤ) + 1 - (m : ℤ)))) ^ 2 := by ring
    linarith

/-- **Universal Quadratic `peelCap` Bound (`peelCap_le_sq_sub`):**
`2 * q * peelCap q M ≤ M * M - q * q` for ALL `1 ≤ q ≤ M`! -/
theorem peelCap_le_sq_sub {q M : ℕ} (hq1 : 1 ≤ q) (hqM : q ≤ M) :
    2 * q * peelCap q M ≤ M * M - q * q := by
  induction M, hqM using Nat.le_induction with
  | base =>
    have h0 : peelCap q q = 0 := by
      have := peelCap_le_of_le_two_q (q := q) (M := q) (by omega); omega
    simp [h0]
  | succ M hqM ih =>
    unfold peelCap
    have hstep : 2 * q * (M / q) ≤ 2 * M := by
      calc 2 * q * (M / q) = 2 * (q * (M / q)) := by ring
        _ ≤ 2 * M := Nat.mul_le_mul_left 2 (Nat.mul_div_le M q)
    have hsq : (M + 1) * (M + 1) - q * q = (M * M - q * q) + (2 * M + 1) := by
      have hqM2 : q * q ≤ M * M := Nat.mul_le_mul hqM hqM
      zify [hqM2, show q * q ≤ (M + 1) * (M + 1) by nlinarith]; ring
    rw [Nat.mul_add, hsq]
    omega

/-! ### 3. Generalized Collar Floor `pLinC`, Safety & Symmetric `SuperRelV` for ALL `q + 2 ≤ r` -/

/-- Generalized subdiagonal collar floor `pLinC r c s = (r - c) * s + c` for `s ≥ 1` (`0` at `s = 0`).
Specializes to `pLin r` when `c = 1`. -/
def pLinC (r c s : ℕ) : ℕ := if s = 0 then 0 else (r - c) * s + c

theorem pLinC_zero (r c : ℕ) : pLinC r c 0 = 0 := rfl

theorem pLinC_one {r c : ℕ} (hcr : c ≤ r) : pLinC r c 1 = r := by
  unfold pLinC; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one]; omega

theorem pLinC_two {r c : ℕ} (hcr : c ≤ r) : pLinC r c 2 = 2 * r - c := by
  unfold pLinC; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]; omega

theorem pLinC_succ {r c s : ℕ} (hs : 1 ≤ s) : pLinC r c (s + 1) = pLinC r c s + (r - c) := by
  unfold pLinC
  have h1 : s ≠ 0 := by omega
  have h2 : s + 1 ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [Nat.mul_succ]; omega

theorem pLinC_mono (r c : ℕ) : ∀ s, pLinC r c s ≤ pLinC r c (s + 1) := by
  intro s
  cases s with
  | zero => simp [pLinC]
  | succ s => rw [pLinC_succ (s := s + 1) (by omega)]; exact Nat.le_add_right _ _

theorem pLinC_eq_pLin (r s : ℕ) : pLinC r 1 s = pLin r s := rfl

theorem pLinC_diff_ge {r c j : ℕ} (hcr : c ≤ r) (hj : 1 ≤ j) :
    ((r - c : ℕ) : ℤ) ≤ (pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ) := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, pLinC_zero, pLinC_one hcr, Nat.cast_zero, sub_zero]
      exact_mod_cast (show r - c ≤ r by omega)
    | succ j =>
      simp only [Nat.add_sub_cancel]
      rw [pLinC_succ (by omega : 1 ≤ j + 1)]
      push_cast; linarith

private theorem sum_Icc_diff_pLinC (P : ℕ → ℕ) (hP0 : P 0 = 0) :
    ∀ m, ∑ i ∈ Icc 1 m, ((P i : ℤ) - (P (i - 1) : ℤ)) = (P m : ℤ) := by
  intro m
  induction m with
  | zero => simp [hP0]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    simp only [Nat.add_sub_cancel]; ring

private theorem pLinC_conv_closed {r c : ℕ} (hcr : c ≤ r) :
    ∀ k, 1 ≤ k →
      2 * (∑ j ∈ Icc 1 k,
        ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * (pLinC r c (k - j + 1) : ℤ)) =
        ((r - c : ℕ) : ℤ) ^ 2 * (k : ℤ) * ((k : ℤ) + 1) +
          4 * (c : ℤ) * ((r - c : ℕ) : ℤ) * (k : ℤ) + 2 * (c : ℤ) ^ 2 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.zero_add, Icc_self, sum_singleton, Nat.sub_self, pLinC_zero, pLinC_one hcr]
    have hrZ : ((r - c : ℕ) : ℤ) = (r : ℤ) - (c : ℤ) := Nat.cast_sub hcr
    rw [hrZ]; push_cast; ring
  | succ m ih =>
    have ih' := ih (by omega)
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
    have hshift : ∑ j ∈ Icc 1 (m + 1),
        ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * (pLinC r c (m + 1 + 1 - j + 1) : ℤ) =
        (∑ j ∈ Icc 1 (m + 1),
          ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * (pLinC r c (m + 1 - j + 1) : ℤ)) +
        ((r - c : ℕ) : ℤ) * (pLinC r c (m + 1) : ℤ) := by
      rw [← sum_Icc_diff_pLinC (pLinC r c) (pLinC_zero r c) (m + 1), mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hjk := (mem_Icc.mp hj).2
      have heq : m + 1 + 1 - j + 1 = (m + 1 - j + 1) + 1 := by omega
      rw [heq, pLinC_succ (by omega : 1 ≤ m + 1 - j + 1)]; push_cast; ring
    rw [hshift]
    have h1 : m + 1 + 1 - (m + 1 + 1) + 1 = 1 := by omega
    have h2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h1, h2, pLinC_one hcr, pLinC_succ (by omega : 1 ≤ m + 1)]
    have hp : (pLinC r c (m + 1) : ℤ) = ((r - c : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) + (c : ℤ) := by
      unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring
    have hrZ : ((r - c : ℕ) : ℤ) = (r : ℤ) - (c : ℤ) := Nat.cast_sub hcr
    push_cast [hp, hrZ] at ih' ⊢
    linarith only [ih']

/-- Exact `pLinC` Abel residual identity for arbitrary `1 ≤ c ≤ r`. -/
theorem pLinC_abel_rhs {r c k e x nCard : ℕ} (hcr : c ≤ r) (hk1 : 1 ≤ k)
    (hNx : nCard + x = (r - c) + e) :
    let rp : ℤ := ((r - c : ℕ) : ℤ)
    let U : ℤ := (pLinC r c k : ℤ) + (x : ℤ)
    let S0 : ℤ :=
      (∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) *
        (2 * ((pLinC r c (k - j + 1) : ℤ) - (nCard : ℤ)))) +
      (x : ℤ) * (2 * ((pLinC r c 1 : ℤ) - (nCard : ℤ)))
    U * (U - 1) - S0 =
      rp * (k : ℤ) * (rp - 3 + 2 * (e : ℤ)) + 2 * rp + 2 * (e : ℤ) - 2 -
        ((c : ℤ) - 1) * (2 * rp * ((k : ℤ) - 1) - 2 * (e : ℤ) + (c : ℤ) + 2) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - (r : ℤ)) * (x : ℤ) := by
  intro rp U S0
  have hS0_split : S0 =
      2 * (∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * (pLinC r c (k - j + 1) : ℤ)) -
      2 * (pLinC r c k : ℤ) * (nCard : ℤ) + 2 * (x : ℤ) * ((r : ℤ) - (nCard : ℤ)) := by
    dsimp only [S0]
    have h1 : ∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) *
        (2 * ((pLinC r c (k - j + 1) : ℤ) - (nCard : ℤ))) =
        2 * (∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * (pLinC r c (k - j + 1) : ℤ)) -
        2 * (nCard : ℤ) * (∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ))) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [h1, sum_Icc_diff_pLinC (pLinC r c) (pLinC_zero r c) k, pLinC_one hcr]; ring
  have hconv := pLinC_conv_closed hcr k hk1
  have hp : (pLinC r c k : ℤ) = rp * (k : ℤ) + (c : ℤ) := by
    unfold pLinC; have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]; dsimp only [rp]; push_cast; ring
  have hrZ : (r : ℤ) = rp + (c : ℤ) := by
    dsimp only [rp]; rw [Nat.cast_sub hcr]; ring
  have hNxZ : (nCard : ℤ) = rp + (e : ℤ) - (x : ℤ) := by
    have : (nCard : ℤ) + (x : ℤ) = ((r - c : ℕ) : ℤ) + (e : ℤ) := by exact_mod_cast hNx
    dsimp only [rp]; linarith only [this]
  dsimp only [U]
  rw [hS0_split, hconv, hp, hrZ, hNxZ]
  dsimp only [rp]; ring

/-- Unconditional safety `(nCard - 1) / q ≤ e + c` for ALL `q + 2 ≤ r` with `c = (r - 1) / q`! -/
theorem pLinC_safe {q r e nCard x : ℕ} (hq1 : 1 ≤ q) (hqr : q + 2 ≤ r)
    (hNx : nCard + x = (r - (r - 1) / q) + e) :
    (nCard - 1) / q ≤ e + (r - 1) / q := by
  set c := (r - 1) / q
  have hlt_r : r - 1 < (c + 1) * q := by
    have := Nat.lt_mul_div_succ (r - 1) (by omega : 0 < q)
    rw [Nat.mul_comm] at this; exact this
  have he_le : e ≤ e * q := Nat.le_mul_of_pos_right e hq1
  have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by omega)
  have hlt : nCard - 1 < (e + c + 1) * q := by
    have hmul : (e + c + 1) * q = e * q + (c + 1) * q := by ring
    omega
  have := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr hlt
  omega

/-- Case-B `billSubdiag` shift bound for `pLinC`: when `e + c + 2 ≤ d` and either `r < nCard + d`
or (`r < nCard + d_hi` and `d_hi ≤ 2 * (d - c) - 1`),
`(billSubdiag q r (e + c) nCard d : ℤ) + x - e ≤ (d - c)^2 - e^2 + peelCap q (r - c + d)`! -/
theorem billSubdiag_pLinC_B_le {q r c d d_hi e nCard x : ℕ}
    (hc_eq : c = (r - 1) / q) (hc1 : 1 ≤ c) (hcr : c < r)
    (hed : e + c + 2 ≤ d) (hNx : nCard + x = (r - c) + e) (hn1 : 1 ≤ nCard)
    (hNd_hi : r < nCard + d_hi) (hd_hi_le : d_hi ≤ 2 * (d - c) - 1) :
    (billSubdiag q r (e + c) nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤
      (((d - c : ℕ) : ℤ) ^ 2 - (e : ℤ) ^ 2 + (peelCap q (r - c + d) : ℤ)) := by
  unfold billSubdiag; dsimp only
  set rp := r - c
  set h := max 1 (nCard + d - r)
  by_cases hsmall : nCard + d ≤ r
  · have hh : h = 1 := by dsimp only [h]; omega
    rw [hh, one_mul]
    have hpeel1 : peelCap q nCard - peelCap q (nCard - 1) = (nCard - 1) / q := by
      obtain ⟨m, hm⟩ : ∃ m, nCard = m + 1 := ⟨nCard - 1, by omega⟩
      rw [hm]; simp only [Nat.add_sub_cancel, peelCap, Nat.add_sub_cancel_left]
    have hdiv_le : (nCard - 1) / q ≤ c := by
      rw [hc_eq]; exact Nat.div_le_div_right (by omega)
    have hpeel_nn : (0 : ℤ) ≤ (peelCap q (rp + d) : ℤ) := Nat.cast_nonneg _
    have hlhs : ((1 + (d - (e + c + 1)) + (peelCap q nCard - peelCap q (nCard - 1)) : ℕ) : ℤ) +
        (x : ℤ) - (e : ℤ) ≤ ((d - c : ℕ) : ℤ) + (d_hi : ℤ) - (e : ℤ) - 1 := by
      rw [hpeel1]; omega
    have hquad : ((d - c : ℕ) : ℤ) + (d_hi : ℤ) - (e : ℤ) - 1 ≤ ((d - c : ℕ) : ℤ) ^ 2 - (e : ℤ) ^ 2 := by
      have h1 : (2 : ℤ) ≤ ((d - c : ℕ) : ℤ) - (e : ℤ) := by omega
      have h2 : ((d - c : ℕ) : ℤ) - 1 ≤ ((d - c : ℕ) : ℤ) + (e : ℤ) - 1 := by omega
      have h3 : (d_hi : ℤ) ≤ 2 * ((d - c : ℕ) : ℤ) - 1 := by omega
      have hprod : 2 * (((d - c : ℕ) : ℤ) - 1) ≤ (((d - c : ℕ) : ℤ) - (e : ℤ)) * (((d - c : ℕ) : ℤ) + (e : ℤ) - 1) :=
        mul_le_mul h1 h2 (by omega) (by omega)
      nlinarith
    linarith
  · have hh : h = nCard + d - r := by dsimp only [h]; omega
    have hmul : h + h * (d - (e + c + 1)) = h * (d - (e + c)) := by
      have : 1 + (d - (e + c + 1)) = d - (e + c) := by omega
      calc h + h * (d - (e + c + 1)) = h * (1 + (d - (e + c + 1))) := by ring
        _ = h * (d - (e + c)) := by rw [this]
    have hhZ : (h : ℤ) = ((d - c : ℕ) : ℤ) + (e : ℤ) - (x : ℤ) := by
      have : h + x = (d - c) + e := by omega
      omega
    have hdeZ : ((d - (e + c) : ℕ) : ℤ) = ((d - c : ℕ) : ℤ) - (e : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hprod : ((h * (d - (e + c)) : ℕ) : ℤ) =
        (((d - c : ℕ) : ℤ) + (e : ℤ) - (x : ℤ)) * (((d - c : ℕ) : ℤ) - (e : ℤ)) := by
      rw [Nat.cast_mul, hhZ, hdeZ]
    have hpeel_le : peelCap q nCard - peelCap q (nCard - h) ≤ peelCap q (rp + d) := by
      have hN_le : nCard ≤ rp + d := by dsimp only [rp]; omega
      exact (Nat.sub_le _ _).trans (peelCap_mono hN_le)
    have hpeelZ : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) ≤ (peelCap q (rp + d) : ℤ) := by
      exact_mod_cast hpeel_le
    have hx_nonneg : (0 : ℤ) ≤ (x : ℤ) * (((d - c : ℕ) : ℤ) - (e : ℤ) - 1) :=
      mul_nonneg (Nat.cast_nonneg x) (by omega)
    have he_nn : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
    have hident : (((d - c : ℕ) : ℤ) + (e : ℤ) - (x : ℤ)) * (((d - c : ℕ) : ℤ) - (e : ℤ)) + (x : ℤ) - (e : ℤ) =
        ((d - c : ℕ) : ℤ) ^ 2 - (e : ℤ) ^ 2 - (e : ℤ) - (x : ℤ) * (((d - c : ℕ) : ℤ) - (e : ℤ) - 1) := by
      ring
    rw [hmul, Nat.cast_add]
    linarith

/-- Case-C `billSubdiag` shift bound for `pLinC`: holds WHENEVER `d ≤ e + c + 1` OR `nCard + d ≤ r`
(assuming `2 * c ≤ d` and `c ≤ peelCap q (2 * (r - c) - 1)` when `nCard + d ≤ r`)! -/
theorem billSubdiag_pLinC_C_le {q r c d e nCard x : ℕ}
    (hc_eq : c = (r - 1) / q) (hc1 : 1 ≤ c) (hcr : c < r)
    (h2cd : 2 * c ≤ d) (hC_or : d ≤ e + c + 1 ∨ nCard + d ≤ r) (he : e < r - c)
    (hNx : nCard + x = (r - c) + e) (hn1 : 1 ≤ nCard) :
    (c : ℤ) + (billSubdiag q r (e + c) nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤
      ((r - c : ℕ) : ℤ) + (d : ℤ) + (peelCap q (2 * (r - c) - 1) : ℤ) := by
  unfold billSubdiag; dsimp only
  set rp := r - c
  set h := max 1 (nCard + d - r)
  have hN_le : nCard ≤ 2 * rp - 1 := by dsimp only [rp]; omega
  by_cases hsmall : nCard + d ≤ r
  · have hh : h = 1 := by dsimp only [h]; omega
    rw [hh, one_mul]
    have hpeel_le : peelCap q nCard - peelCap q (nCard - 1) ≤ peelCap q (2 * rp - 1) :=
      (Nat.sub_le _ _).trans (peelCap_mono hN_le)
    have hpeelZ : ((peelCap q nCard - peelCap q (nCard - 1) : ℕ) : ℤ) ≤ (peelCap q (2 * rp - 1) : ℤ) := by
      exact_mod_cast hpeel_le
    omega
  · have hhigh : d ≤ e + c + 1 := by rcases hC_or with h1 | h2; exact h1; exact absurd h2 hsmall
    have h0 : d - (e + c + 1) = 0 := by omega
    rw [h0, Nat.mul_zero, Nat.add_zero]
    have hh : h = nCard + d - r := by dsimp only [h]; omega
    have hpeel_le : peelCap q nCard - peelCap q (nCard - h) ≤ peelCap q (2 * rp - 1) :=
      (Nat.sub_le _ _).trans (peelCap_mono hN_le)
    have hpeelZ : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) ≤ (peelCap q (2 * rp - 1) : ℤ) := by
      exact_mod_cast hpeel_le
    omega

/-- Net `dpMonoSubdiag - billSubdiag` reach gain at radius `R` for arbitrary `r` and layer `j`. -/
def deltaSubdiagR (q r k R nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  dpMonoSubdiag q r d R P (k - j) - billSubdiag q r loss nCard d

/-- Maximum of `deltaSubdiagR` over a list `ds` of degrees `d`. -/
def deltaMaxSubdiagR (q r k R nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaSubdiagR q r k R nCard loss d P j)) 0

/-- Symmetric delta-boosted pair-reach lower bound `gSuperSubdiag` on BOTH radii `q - b` and `b`
for arbitrary `q + 2 ≤ r`! -/
def gSuperSubdiag (q r k b nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  max (ellTrue r k (q - b) nCard loss P j) (deltaMaxSubdiagR q r k (q - b) nCard loss P ds j) +
    max (ellTrue r k b nCard loss P j) (deltaMaxSubdiagR q r k b nCard loss P ds j)

theorem deltaMaxSubdiagR_le_of_all {q r k R nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ} {j m : ℕ}
    (h : ∀ d ∈ ds, deltaSubdiagR q r k R nCard loss d P j ≤ m) :
    deltaMaxSubdiagR q r k R nCard loss P ds j ≤ m := by
  unfold deltaMaxSubdiagR
  suffices ∀ (acc : ℕ), acc ≤ m →
      ds.foldl (fun a d => max a (deltaSubdiagR q r k R nCard loss d P j)) acc ≤ m from
    this 0 (Nat.zero_le m)
  induction ds with
  | nil => intro acc ha; exact ha
  | cons d rest ih =>
    intro acc ha
    exact ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd')) _ (max_le ha (h d List.mem_cons_self))

theorem deltaMaxSubdiagR_ge_mem {q r k R nCard loss d : ℕ} {P : ℕ → ℕ} {ds : List ℕ} {j : ℕ}
    (hd : d ∈ ds) :
    deltaSubdiagR q r k R nCard loss d P j ≤ deltaMaxSubdiagR q r k R nCard loss P ds j := by
  unfold deltaMaxSubdiagR
  suffices ∀ (l : List ℕ) (acc : ℕ), (d ∈ l ∨ deltaSubdiagR q r k R nCard loss d P j ≤ acc) →
      deltaSubdiagR q r k R nCard loss d P j ≤
        l.foldl (fun a d' => max a (deltaSubdiagR q r k R nCard loss d' P j)) acc from
    this ds 0 (Or.inl hd)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · exact absurd h List.not_mem_nil
    · simp only [List.foldl_nil]; exact h
  | cons d0 rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with hm | hle
    · rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inr (le_max_right _ _)
      · exact Or.inl hrest
    · exact Or.inr (hle.trans (le_max_left _ _))

theorem deltaMaxSubdiagR_antitone_j {q r k R nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    deltaMaxSubdiagR q r k R nCard loss P ds j₂ ≤ deltaMaxSubdiagR q r k R nCard loss P ds j₁ := by
  unfold deltaMaxSubdiagR
  suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
      ds.foldl (fun acc d => max acc (deltaSubdiagR q r k R nCard loss d P j₂)) a₂ ≤
      ds.foldl (fun acc d => max acc (deltaSubdiagR q r k R nCard loss d P j₁)) a₁ from
    this 0 0 le_rfl
  induction ds with
  | nil => intro _ _ ha; exact ha
  | cons d rest ih =>
    intro a₁ a₂ ha
    apply ih
    apply max_le_max ha
    unfold deltaSubdiagR
    exact Nat.sub_le_sub_right (dpMonoSubdiag_mono_t _ _ _ _ _ (by omega)) _

theorem gSuperSubdiag_antitone_j {q r k b nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ r)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gSuperSubdiag q r k b nCard loss P ds j₂ ≤ gSuperSubdiag q r k b nCard loss P ds j₁ := by
  unfold gSuperSubdiag
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxSubdiagR_antitone_j hle))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxSubdiagR_antitone_j hle))

private theorem walk_in_layers_p {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j y x, 1 ≤ j → j + m ≤ k + 2 →
      y ∈ (Icc 1 j).biUnion L → Walk D V y x m →
      x ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) y x m)
  | 0, j, y, _, _, _, hy, .refl _ => ⟨by simpa using hy, fun _ => .refl y⟩
  | m + 1, j, y, x, hj1, hjm, hy, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have ⟨hx, hw⟩ := walk_in_layers_p stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_p {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j y x}, 1 ≤ j → j + m ≤ k + 1 →
      y ∈ (Icc 1 j).biUnion L → x ∈ (Icc 1 k).biUnion L ∪ S →
      Walk D V y x m → Walk D ((Icc 1 k).biUnion L ∪ S) y x m
  | 0, _, y, _, _, _, _, _, .refl _ => .refl y
  | 1, _, _, _, _, _, _, hx, .step _ hvy (.refl _) => .step hx hvy (.refl _)
  | m + 2, j, y, x, hj1, hjm, hy, hx, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hvU : v ∈ (Icc 1 k).biUnion L ∪ S := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩)
      exact .step hvU hvy (walk_into_US_p stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_p {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_p he harc w)

private theorem proj_walk_p {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_p hp harc w)

/-- **Master Symmetric `SuperRelV` Double-Counting Theorem for ALL `q + 2 ≤ r`:**
Applies `dpMonoSubdiag` on BOTH radii `q - b` and `b` via projected deficiency completion,
with ZERO `noPairFan` requirement (under safety `(N.card - 1) / q ≤ loss`)! -/
theorem closed_layer_super_relV_sum_subdiag {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k b loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hqr : q + 1 ≤ r) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < r)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe : ((L (k + 1)).card - 1) / q ≤ loss)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    ∑ j ∈ Icc 1 k, (L j).card * gSuperSubdiag q r k b (L (k + 1)).card loss P ds j ≤
      ((Icc 1 k).biUnion L).card * (((Icc 1 k).biUnion L).card - 1) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv y hy => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show y ∈ L (k + 1) from haeq ▸ hya)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show y ∈ L (k + 1) from hak1 ▸ hya))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show y ∈ L (k + 2) from haeq ▸ hya)
  have houtR_ell : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellTrue r k R N.card loss P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV : z ∈ V := sub j hj1 (by omega) hz
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ U.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_p stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
    unfold ellTrue; dsimp only
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]
      exact (low z hzV R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P t ≤ (U.filter (fun x => RelV D V R z x)).card :=
        (low z hzV t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - N.card ≤ (U.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ N ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxN⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_p stepL m j z x hj1 (by omega) hz_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              exact (hxN (show x ∈ L (k + 1) from haeq ▸ hxa)).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low z hzV (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N)
        have hc3 := card_le_card hsub
        omega
      have hv2 : t + 2 ≤ R → P (t + 2) + loss + 1 - r - N.card ≤ (U.filter (fun x => RelV D V R z x)).card := by
        intro h2
        have hsub : puncture D V z (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_p stepL m j z x hj1 (by omega) hz_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · by_cases hak1 : a = k + 1
              · exact (hxNT (mem_union_left _ (show x ∈ L (k + 1) from hak1 ▸ hxa))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low z hzV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := N ∪ T)
        have hc3 := card_union_le N T
        have hc4 := card_le_card hsub
        dsimp only [N, T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  have houtR_delta : ∀ R, 1 ≤ R → R < q → ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      deltaSubdiagR q r k R N.card loss d P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    let h := max 1 (N.card + d - r)
    have hdh : h ≤ N.card := by dsimp only [h, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ :=
      closed_shell_retained_budget_le_sq (U := U) (N := N) (T := T)
        (d := d) (h := h) (loss := loss) free (by omega) hNV hUN hclosedU hclosedN
        (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
        nq hdh (by dsimp only [h]; omega) hsafe (by omega) short
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billSubdiag q r loss N.card d := by
      dsimp only [billSubdiag, h] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card ≤ r - d := by
      have := card_sdiff_add_card_eq_card sn
      dsimp only [h] at sc; omega
    intro j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hez : eMap z ∈ Uc := heMem z (mem_union_left _ hzU)
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hpref : ∀ s ≤ min t R, P s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨hw_in, hwkU⟩ := walk_in_layers_p stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono fun u hu => by
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_p heMem hFarc_e hwkUS
        have hwne : z ≠ w := fun heq => root_not_mem_puncture (heq ▸ hw)
        have hene : eMap w ≠ eMap z := fun heq => hwne (heInj heq).symm
        have hwU : w ∈ U := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), m, hms, hlift⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hene
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hcard
      exact (low z (hUV hzU) s (by omega)).trans hcard
    have hjump : t + 1 ≤ R → P (t + 1) + d - r ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hfit
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hmem := (walk_in_layers_p stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hmem
          by_cases hak : a ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hwa⟩)
          · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from haeq ▸ hwa
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS : Walk D (U ∪ S) z w m := walk_into_US_p stepL hj1 (by omega) hz_in hwUS hwk
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_p heMem hFarc_e hwkUS
        have hwne : z ≠ w := fun heq => root_not_mem_puncture (heq ▸ hwp)
        have hene : eMap w ≠ eMap z := fun heq => hwne (heInj heq).symm
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) :=
          mem_ball.mpr ⟨heMem w hwUS, m, hms, hlift⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hene
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hcard
      have hc1 := low z (hUV hzU) (t + 1) (by omega)
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      omega
    have hdp := dpMonoSubdiag_sound hFfree hez hFdeg hPmono (by omega : d ≤ r) hpref hjump hd2 hdq (by omega)
    have hproj_sub : (puncture F Uc (eMap z) R ∩ U.image eMap) ⊆
        (U.filter (fun x => RelV D V R z x)).image eMap := by
      intro x hx
      obtain ⟨hxp, hxu⟩ := mem_inter.mp hx
      obtain ⟨y, hyU, rfl⟩ := mem_image.mp hxu
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hyU, ?_⟩, rfl⟩
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
      obtain ⟨_, hmR⟩ := mem_Icc.mp hm
      have hwkF := bfs_depth m (eMap y) hxm
      have hwkD : Walk D V z y m := by
        have h := proj_walk_p hpV hFarc hwkF
        rwa [hpe z, hpe y] at h
      have hne : z ≠ y := fun heq => root_not_mem_puncture (heq ▸ hxp)
      exact ⟨hne, m, hmR, hwkD⟩
    have hcap := card_le_card hproj_sub
    rw [card_image_of_injective _ heInj] at hcap
    have hcov : (puncture F Uc (eMap z) R).card ≤
        (puncture F Uc (eMap z) R ∩ U.image eMap).card + (Uc \ U.image eMap).card := by
      have hsub : puncture F Uc (eMap z) R ⊆ (puncture F Uc (eMap z) R ∩ U.image eMap) ∪ (Uc \ U.image eMap) := by
        intro x hx
        by_cases hxu : x ∈ U.image eMap
        · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxu⟩)
        · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨puncture_sub hez hx, hxu⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hUimg_sub : U.image eMap ⊆ Uc := fun x hx => by
      obtain ⟨y, hyU, rfl⟩ := mem_image.mp hx; exact heMem y (mem_union_left _ hyU)
    have hUimg_card : (U.image eMap).card = U.card := card_image_of_injective _ heInj
    have hsdiff_card : (Uc \ U.image eMap).card = Uc.card - U.card := by
      have := card_sdiff_add_card_eq_card hUimg_sub; omega
    unfold deltaSubdiagR
    change dpMonoSubdiag q r d R P t - billSubdiag q r loss N.card d ≤ _
    unfold billSubdiag
    change dpMonoSubdiag q r d R P t - (h + h * (d - (loss + 1)) + (peelCap q N.card - peelCap q (N.card - h))) ≤ _
    omega
  -- Symmetric double counting on `(q - b, b)`!
  have houtR_best : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      max (ellTrue r k R N.card loss P j) (deltaMaxSubdiagR q r k R N.card loss P ds j) ≤
        (U.filter (fun x => RelV D V R z x)).card := fun R hR1 hRq j hj z hz =>
    max_le (houtR_ell R hR1 hRq j hj z hz)
      (deltaMaxSubdiagR_le_of_all fun d hd => houtR_delta R hR1 hRq d hd j hj z hz)
  have hdisj_in_out : ∀ z ∈ U,
      (U.filter (fun x => RelV D V b x z)).card + (U.filter (fun x => RelV D V (q - b) z x)).card ≤
        U.card - 1 := by
    intro z hz
    have hdisj : Disjoint (U.filter (fun x => RelV D V b x z))
        (U.filter (fun x => RelV D V (q - b) z x)) := by
      apply disjoint_left.mpr
      intro x hx1 hx2
      obtain ⟨_, hxz_ne, m1, hm1_hi, wk1⟩ := mem_filter.mp hx1
      obtain ⟨_, _, m2, hm2_hi, wk2⟩ := mem_filter.mp hx2
      have hm1_pos : 1 ≤ m1 := by cases wk1 with | refl => exact (hxz_ne rfl).elim | step _ _ _ => omega
      exact free x (m1 + m2) (by omega) (by omega) (wk1.append wk2)
    have hsub : (U.filter (fun x => RelV D V b x z)) ∪ (U.filter (fun x => RelV D V (q - b) z x)) ⊆
        U.erase z := by
      intro x hx
      rcases mem_union.mp hx with h1 | h2
      · obtain ⟨hxU, hne, _⟩ := mem_filter.mp h1
        exact mem_erase.mpr ⟨hne, hxU⟩
      · obtain ⟨hxU, hne, _⟩ := mem_filter.mp h2
        exact mem_erase.mpr ⟨hne.symm, hxU⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hz] at hc
    exact hc
  have hsum_ub : (∑ z ∈ U, (U.filter (fun x => RelV D V b x z)).card) +
      (∑ z ∈ U, (U.filter (fun x => RelV D V (q - b) z x)).card) ≤ U.card * (U.card - 1) := by
    rw [← sum_add_distrib]
    calc ∑ z ∈ U, ((U.filter (fun x => RelV D V b x z)).card +
            (U.filter (fun x => RelV D V (q - b) z x)).card)
        ≤ ∑ _z ∈ U, (U.card - 1) := sum_le_sum hdisj_in_out
      _ = U.card * (U.card - 1) := sum_const_nat fun _ _ => rfl
  have hbal : (∑ z ∈ U, (U.filter (fun x => RelV D V b x z)).card) =
      ∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card :=
    (sum_outR_eq_sum_inR (U := U) (fun y x => RelV D V b y x)).symm
  rw [hbal, ← sum_add_distrib] at hsum_ub
  have hUdisj : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hUsum : ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card +
        (U.filter (fun x => RelV D V (q - b) z x)).card) =
      ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun x => RelV D V b z x)).card +
        (U.filter (fun x => RelV D V (q - b) z x)).card) :=
    sum_biUnion hUdisj
  rw [hUsum] at hsum_ub
  refine le_trans ?_ hsum_ub
  refine sum_le_sum fun j hj => ?_
  calc (L j).card * gSuperSubdiag q r k b N.card loss P ds j
      = ∑ _z ∈ L j, gSuperSubdiag q r k b N.card loss P ds j := (sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ z ∈ L j, ((U.filter (fun x => RelV D V b z x)).card +
          (U.filter (fun x => RelV D V (q - b) z x)).card) := by
        refine sum_le_sum fun z hz => ?_
        unfold gSuperSubdiag
        have hqb := houtR_best (q - b) (by omega) (by omega) j hj z hz
        have hb  := houtR_best b hb1 hbq j hj z hz
        omega

/-- Low-depth closed-layer kill for general `q + 2 ≤ r` via `CHdegAt q dL` (`above_diagonal_all`). -/
theorem low_depth_subdiag_layer_step {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k loss dL : ℕ}
    (free : QFree D V q) (hq1 : 1 ≤ q) (hk1 : 1 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hdL1 : 1 ≤ dL) (hdLq : dL ≤ q) (hdLr : dL ≤ r)
    (hNpos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe : ((L (k + 1)).card - 1) / q ≤ loss)
    (hbud : ((Icc 1 k).biUnion L).card + billSubdiag q r loss (L (k + 1)).card dL ≤ q * dL) :
    r ≤ (L (k + 2)).card + loss := by
  classical
  by_contra! hshort
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hxi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hUN : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv x hx => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hx)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show x ∈ L (k + 1) from haeq ▸ hxa)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hx)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show x ∈ L (k + 1) from hak1 ▸ hxa))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa)
  let h := max 1 (N.card + dL - r)
  have hdh : h ≤ N.card := by dsimp only [h, N]; omega
  obtain ⟨S, sn, sc, hpos, hcost⟩ := closed_shell_retained_budget_le_sq
    (U := U) (N := N) (T := T) (d := dL) (h := h) (loss := loss)
    free hq1 hNV hUN hclosedU hclosedN
    (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
    nq hdh (by dsimp only [h]; omega) hsafe hdL1 hshort
  have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
  obtain ⟨F, Uc, eMap, _, hFfree, hFdeg, hUcsz, _, heMem, _, _, _⟩ :=
    exists_deficiency_completion_proj (d := dL) (free.mono_set hUSV) hpos
  obtain ⟨s0, hs0⟩ := card_pos.mp (by dsimp only [h] at sc; omega : 0 < S.card)
  have hbig := above_diagonal_all (q := q) (r := dL) hdLq F Uc ⟨eMap s0, heMem s0 (mem_union_right _ hs0)⟩
    hFdeg hFfree
  dsimp only [billSubdiag, h, U, N] at hbud hcost hUcsz
  omega

/-! ### 4. Reusable Summation & Parallelogram-Law Pair-Reach Lemmas (Shared with `UniformSubdiagDelta`) -/

/-- Exact integer sum `2 * ∑ t ∈ range m, (t : ℤ) = m * (m - 1)`. -/
theorem sum_range_linear_Z (m : ℕ) :
    (2 : ℤ) * (∑ t ∈ range m, (t : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- Exact integer sum `6 * ∑ t ∈ range m, (t : ℤ)^2 = m * (m - 1) * (2 * m - 1)`. -/
theorem sum_range_sq_Z (m : ℕ) :
    (6 : ℤ) * (∑ t ∈ range m, (t : ℤ) ^ 2) = (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- Exact integer sum on `Ico m1 m2`: `2 * ∑ t ∈ Ico m1 m2, t = m2*(m2-1) - m1*(m1-1)`. -/
theorem sum_Ico_linear_Z {m1 m2 : ℕ} (hle : m1 ≤ m2) :
    (2 : ℤ) * (∑ t ∈ Ico m1 m2, (t : ℤ)) =
      (m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1) := by
  have hsplit := sum_range_add_sum_Ico (fun t => (t : ℤ)) hle
  have h1 := sum_range_linear_Z m1
  have h2 := sum_range_linear_Z m2
  linarith

/-- Exact integer sum on `Ico m1 m2`: `6 * ∑ t ∈ Ico m1 m2, t^2 = m2*(m2-1)*(2*m2-1) - m1*(m1-1)*(2*m1-1)`. -/
theorem sum_Ico_sq_Z {m1 m2 : ℕ} (hle : m1 ≤ m2) :
    (6 : ℤ) * (∑ t ∈ Ico m1 m2, (t : ℤ) ^ 2) =
      (m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
        (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1) := by
  have hsplit := sum_range_add_sum_Ico (fun t => (t : ℤ) ^ 2) hle
  have h1 := sum_range_sq_Z m1
  have h2 := sum_range_sq_Z m2
  linarith

/-- Exact Stage-1 linear lower bound for `dpRawSubdiag q r d R (pLinC r c) t`! -/
theorem dpRawSubdiag_pLinC_stage1_lower {q r c d R t : ℕ}
    (hcr : c ≤ r) (hcd : c < d) (hdr : d ≤ r) (hRt : t + 1 ≤ R)
    (hcap : (r - c) * t + d + (R - (t + 1)) * (d - c) + (d - c - 1) * d ≤ q * d) :
    R * (d - c) + c + ((r - c) - (d - c)) * t ≤ dpRawSubdiag q r d R (pLinC r c) t := by
  unfold dpRawSubdiag
  rw [ite_eq_right (by omega : ¬ R ≤ t)]
  set Mp := if 1 ≤ t then pLinC r c (t - 1) else 0
  set Mc := pLinC r c t
  set Mc1 := max (Mc + dpStep q d Mp Mc false) (max Mc (pLinC r c (t + 1) + d - r))
  have hM0_eq : pLinC r c (t + 1) + d - r = (r - c) * t + d := by
    unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [Nat.mul_succ]; omega
  have hM0_le : (r - c) * t + d ≤ Mc1 := by
    rw [← hM0_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hMc_le : Mc ≤ Mc1 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdM_lo : d - c ≤ Mc1 - Mc := by
    cases t with
    | zero => dsimp only [Mc]; rw [pLinC_zero]; omega
    | succ t' =>
      have hMc_eq : Mc = (r - c) * (t' + 1) + c := by dsimp only [Mc, pLinC]; simp
      omega
  have hdM_hi : Mc1 - Mc ≤ d := by
    have hst : dpStep q d Mp Mc false ≤ d := dpStep_le_d q d Mp Mc false
    have h2 : pLinC r c (t + 1) + d - r - Mc ≤ d := by
      cases t with
      | zero => dsimp only [Mc]; rw [pLinC_zero, pLinC_one hcr]; omega
      | succ t' =>
        have hMc_eq : Mc = (r - c) * (t' + 1) + c := by dsimp only [Mc, pLinC]; simp
        omega
    dsimp only [Mc1]; omega
  have hlin := dpIter_ge_stage1_linear (q := q) (d := d) (s := d - c) (by omega) (by omega)
    (R - (t + 1)) Mc Mc1 ((r - c) * t + d) hMc_le hdM_lo hdM_hi hM0_le hcap
  have hlhs_eq : (r - c) * t + d + (R - (t + 1)) * (d - c) = R * (d - c) + c + ((r - c) - (d - c)) * t := by
    have hdc_le : d - c ≤ r - c := by omega
    zify [hRt, show c ≤ d by omega, hcr, hdc_le]; ring
  rw [← hlhs_eq]; exact hlin

/-- Pair-reach Stage-1 linear lower bound for `a + b = q` (`R = a` and `R = b`)! -/
theorem dpMonoSubdiag_pLinC_pair_stage1 {q r c d a b t : ℕ}
    (hcr : c ≤ r) (hcd : c < d) (hdr : d ≤ r) (hab : a + b = q) (hba : b ≤ a) (hbt : t + 1 ≤ b)
    (hcap : (r - c) * t + d + (a - (t + 1)) * (d - c) + (d - c - 1) * d ≤ q * d) :
    ((q * (d - c) + 2 * c : ℕ) : ℤ) + 2 * (((r - c : ℕ) : ℤ) - ((d - c : ℕ) : ℤ)) * (t : ℤ) ≤
      (dpMonoSubdiag q r d a (pLinC r c) t : ℤ) + (dpMonoSubdiag q r d b (pLinC r c) t : ℤ) := by
  have ha := (dpRawSubdiag_pLinC_stage1_lower (R := a) hcr hcd hdr (by omega) hcap).trans
    (dpRawSubdiag_le_dpMonoSubdiag q r d a (pLinC r c) t)
  have hb := (dpRawSubdiag_pLinC_stage1_lower (R := b) hcr hcd hdr hbt
    ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : b - (t + 1) ≤ a - (t + 1))) _) _).trans hcap)).trans
    (dpRawSubdiag_le_dpMonoSubdiag q r d b (pLinC r c) t)
  have hsum : (a * (d - c) + c + ((r - c) - (d - c)) * t) + (b * (d - c) + c + ((r - c) - (d - c)) * t) ≤
      dpMonoSubdiag q r d a (pLinC r c) t + dpMonoSubdiag q r d b (pLinC r c) t := Nat.add_le_add ha hb
  have hsumZ : ((a * (d - c) + c + ((r - c) - (d - c)) * t + (b * (d - c) + c + ((r - c) - (d - c)) * t) : ℕ) : ℤ) ≤
      (dpMonoSubdiag q r d a (pLinC r c) t : ℤ) + (dpMonoSubdiag q r d b (pLinC r c) t : ℤ) := by
    exact_mod_cast hsum
  have hdc_le : d - c ≤ r - c := by omega
  have heq : ((a * (d - c) + c + ((r - c) - (d - c)) * t + (b * (d - c) + c + ((r - c) - (d - c)) * t) : ℕ) : ℤ) =
      ((q * (d - c) + 2 * c : ℕ) : ℤ) + 2 * (((r - c : ℕ) : ℤ) - ((d - c : ℕ) : ℤ)) * (t : ℤ) := by
    have habZ : (a : ℤ) + (b : ℤ) = (q : ℤ) := by exact_mod_cast hab
    have hsubZ : (((r - c) - (d - c) : ℕ) : ℤ) = ((r - c : ℕ) : ℤ) - ((d - c : ℕ) : ℤ) := Nat.cast_sub hdc_le
    push_cast [hsubZ]; linarith [mul_comm ((d - c : ℕ) : ℤ) (a : ℤ),
      show ((a : ℤ) + (b : ℤ)) * ((d - c : ℕ) : ℤ) = (q : ℤ) * ((d - c : ℕ) : ℤ) by rw [habZ]]
  linarith

/-- Single-radius `Φ`-parabola lower bound for `dpRawSubdiag q r d R (pLinC r c) t`! -/
theorem dpRawSubdiag_pLinC_phi_lower {q r c d R t : ℕ}
    (dq : d ≤ q) (hcr : c ≤ r) (hcd : c < d) (hRt : t + 1 ≤ R)
    (hM0_le : (r - c) * t + d ≤ q * d)
    (hcap_s : (d - c) * d ≤ q * d - ((r - c) * t + d))
    (hlin_nn : (0 : ℤ) ≤ ((d - c : ℕ) : ℤ) * (((d - c : ℕ) : ℤ) + 2 - (R : ℤ)) +
      ((q - 1 : ℕ) : ℤ) * (d : ℤ) - (((r - c : ℕ) : ℤ) - ((d - c : ℕ) : ℤ)) * (t : ℤ)) :
    (4 : ℤ) * ((d - c : ℕ) : ℤ) ^ 2 * ((q * d : ℤ) - (dpRawSubdiag q r d R (pLinC r c) t : ℤ)) ≤
      (((d - c : ℕ) : ℤ) * (((d - c : ℕ) : ℤ) + 2 - (R : ℤ)) +
        ((q - 1 : ℕ) : ℤ) * (d : ℤ) - (((r - c : ℕ) : ℤ) - ((d - c : ℕ) : ℤ)) * (t : ℤ)) ^ 2 := by
  unfold dpRawSubdiag
  rw [ite_eq_right (by omega : ¬ R ≤ t)]
  set Mp := if 1 ≤ t then pLinC r c (t - 1) else 0
  set Mc := pLinC r c t
  set Mc1 := max (Mc + dpStep q d Mp Mc false) (max Mc (pLinC r c (t + 1) + d - r))
  set s := d - c
  have hM0_eq : pLinC r c (t + 1) + d - r = (r - c) * t + d := by
    unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [Nat.mul_succ]; omega
  have hM0_le1 : (r - c) * t + d ≤ Mc1 := by
    rw [← hM0_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hMc_le : Mc ≤ Mc1 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdM_lo : s ≤ Mc1 - Mc := by
    cases t with
    | zero => dsimp only [Mc, s]; rw [pLinC_zero]; omega
    | succ t' =>
      have hMc_eq : Mc = (r - c) * (t' + 1) + c := by dsimp only [Mc, pLinC]; simp
      dsimp only [s]; omega
  have hdM_hi : Mc1 - Mc ≤ d := by
    have hst : dpStep q d Mp Mc false ≤ d := dpStep_le_d q d Mp Mc false
    have h2 : pLinC r c (t + 1) + d - r - Mc ≤ d := by
      cases t with
      | zero => dsimp only [Mc]; rw [pLinC_zero, pLinC_one hcr]; omega
      | succ t' =>
        have hMc_eq : Mc = (r - c) * (t' + 1) + c := by dsimp only [Mc, pLinC]; simp
        omega
    dsimp only [Mc1]; omega
  have hcap_dM : s * (Mc1 - Mc) ≤ q * d - ((r - c) * t + d) :=
    (Nat.mul_le_mul_left s hdM_hi).trans hcap_s
  have hlin_eq : (s : ℤ) * ((s : ℤ) + 1 - ((R - (t + 1) : ℕ) : ℤ)) +
      ((q * d - ((r - c) * t + d) : ℕ) : ℤ) =
      (s : ℤ) * ((s : ℤ) + 2 - (R : ℤ)) + ((q - 1 : ℕ) : ℤ) * (d : ℤ) -
        (((r - c : ℕ) : ℤ) - (s : ℤ)) * (t : ℤ) := by
    have hq1 : 1 ≤ q := by omega
    rw [Nat.cast_sub hRt, Nat.cast_sub hM0_le, Nat.cast_sub hq1]
    push_cast; ring
  have hpar := dpIter_ge_parabola dq (by omega : 1 ≤ s) hMc_le hdM_lo hdM_hi hM0_le1 hcap_dM
    (by rw [hlin_eq]; exact hlin_nn)
  rw [hlin_eq] at hpar
  have hsub_ge : ((q * d : ℤ) - (dpIter q d (R - (t + 1)) Mc Mc1 false : ℤ)) ≤
      ((q * d - dpIter q d (R - (t + 1)) Mc Mc1 false : ℕ) : ℤ) := by
    by_cases hle : dpIter q d (R - (t + 1)) Mc Mc1 false ≤ q * d
    · rw [Nat.cast_sub hle]; push_cast; rfl
    · omega
  have hmul_sub := mul_le_mul_of_nonneg_left hsub_ge (by positivity : (0 : ℤ) ≤ 4 * (s : ℤ) ^ 2)
  linarith

/-- **Parallelogram-Law Remainder-Free Pair-Reach `Φ`-Parabola Lower Bound (`dpMonoSubdiag_pLinC_pair_phi`):**
For `a + b = q` (`a - b ∈ {0, 1}`), `s = d - c`, integer numerator `X_n, Y_n` and positive `D_xy` with
`D_xy * (A_a + A_b) ≤ 2 * s * X_n` and `Y_n * s ≤ D_xy * (rp - s)`:
`8 * D_xy^2 * (dpMonoSubdiag ... a t + dpMonoSubdiag ... b t) ≥
 8 * D_xy^2 * (2 * q * d) - 4 * (X_n - Y_n * t)^2 - D_xy^2`!
(Dividing by `8 * D_xy^2` gives `2 * q * d - (1/2) * (X - Y * t)^2 - 1/8` — ZERO `a, b, s`!) -/
theorem dpMonoSubdiag_pLinC_pair_phi {q r c d a b t : ℕ} {X_n Y_n D_xy : ℤ}
    (dq : d ≤ q) (hcr : c ≤ r) (hcd : c < d)
    (hab : a + b = q) (hba : b ≤ a) (hab1 : a ≤ b + 1) (hbt : t + 1 ≤ b)
    (hM0_le : (r - c) * t + d ≤ q * d)
    (hcap_s : (d - c) * d ≤ q * d - ((r - c) * t + d))
    (hDpos : 0 < D_xy)
    (hAa_nn : (0 : ℤ) ≤ ((d - c : ℕ) : ℤ) * (((d - c : ℕ) : ℤ) + 2 - (a : ℤ)) +
      ((q - 1 : ℕ) : ℤ) * (d : ℤ) - (((r - c : ℕ) : ℤ) - ((d - c : ℕ) : ℤ)) * (t : ℤ))
    (hX_ub : D_xy * (2 * ((d - c : ℕ) : ℤ) ^ 2 + (4 - (q : ℤ)) * ((d - c : ℕ) : ℤ) +
      2 * ((q - 1 : ℕ) : ℤ) * (d : ℤ)) ≤ 2 * ((d - c : ℕ) : ℤ) * X_n)
    (hY_lb : Y_n * ((d - c : ℕ) : ℤ) ≤ D_xy * (((r - c : ℕ) : ℤ) - ((d - c : ℕ) : ℤ))) :
    8 * D_xy ^ 2 * (2 * (q : ℤ) * (d : ℤ)) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2 - D_xy ^ 2 ≤
      8 * D_xy ^ 2 * ((dpMonoSubdiag q r d a (pLinC r c) t : ℤ) +
        (dpMonoSubdiag q r d b (pLinC r c) t : ℤ)) := by
  set s : ℤ := ((d - c : ℕ) : ℤ)
  have hs_pos : 0 < s := by dsimp only [s]; omega
  set B : ℤ := ((r - c : ℕ) : ℤ) - s
  set Aa : ℤ := s * (s + 2 - (a : ℤ)) + ((q - 1 : ℕ) : ℤ) * (d : ℤ)
  set Ab : ℤ := s * (s + 2 - (b : ℤ)) + ((q - 1 : ℕ) : ℤ) * (d : ℤ)
  have hAb_nn : 0 ≤ Ab - B * (t : ℤ) := by
    have : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hba
    have : s * ((a : ℤ) - (b : ℤ)) ≥ 0 := mul_nonneg hs_pos.le (by linarith)
    dsimp only [Aa, Ab, B] at hAa_nn ⊢; nlinarith
  have ha_raw := dpRawSubdiag_pLinC_phi_lower (R := a) dq hcr hcd (by omega) hM0_le hcap_s hAa_nn
  have hb_raw := dpRawSubdiag_pLinC_phi_lower (R := b) dq hcr hcd hbt hM0_le hcap_s hAb_nn
  have ha_mono : (dpRawSubdiag q r d a (pLinC r c) t : ℤ) ≤ (dpMonoSubdiag q r d a (pLinC r c) t : ℤ) := by
    exact_mod_cast dpRawSubdiag_le_dpMonoSubdiag q r d a (pLinC r c) t
  have hb_mono : (dpRawSubdiag q r d b (pLinC r c) t : ℤ) ≤ (dpMonoSubdiag q r d b (pLinC r c) t : ℤ) := by
    exact_mod_cast dpRawSubdiag_le_dpMonoSubdiag q r d b (pLinC r c) t
  -- Parallelogram law: `2 * (u^2 + v^2) = (u + v)^2 + (u - v)^2`, with `|u - v| = (a - b) * s ≤ s`!
  have hsum_par : 8 * s ^ 2 * (2 * (q : ℤ) * (d : ℤ) -
        ((dpMonoSubdiag q r d a (pLinC r c) t : ℤ) + (dpMonoSubdiag q r d b (pLinC r c) t : ℤ))) ≤
      ((Aa + Ab) - 2 * B * (t : ℤ)) ^ 2 + (Aa - Ab) ^ 2 := by
    have hadd : 4 * s ^ 2 * (2 * (q : ℤ) * (d : ℤ) -
          ((dpRawSubdiag q r d a (pLinC r c) t : ℤ) + (dpRawSubdiag q r d b (pLinC r c) t : ℤ))) ≤
        (Aa - B * (t : ℤ)) ^ 2 + (Ab - B * (t : ℤ)) ^ 2 := by
      dsimp only [Aa, Ab, B, s] at ha_raw hb_raw ⊢; linarith
    have hpara : 2 * ((Aa - B * (t : ℤ)) ^ 2 + (Ab - B * (t : ℤ)) ^ 2) =
        ((Aa + Ab) - 2 * B * (t : ℤ)) ^ 2 + (Aa - Ab) ^ 2 := by ring
    have hmon := mul_le_mul_of_nonneg_left (show (dpRawSubdiag q r d a (pLinC r c) t : ℤ) +
        (dpRawSubdiag q r d b (pLinC r c) t : ℤ) ≤ (dpMonoSubdiag q r d a (pLinC r c) t : ℤ) +
        (dpMonoSubdiag q r d b (pLinC r c) t : ℤ) by linarith) (by positivity : (0 : ℤ) ≤ 8 * s ^ 2)
    linarith
  have hdiff_sq : (Aa - Ab) ^ 2 ≤ s ^ 2 := by
    have hdiff_eq : Aa - Ab = -s * ((a : ℤ) - (b : ℤ)) := by dsimp only [Aa, Ab]; ring
    rw [hdiff_eq]
    have hab0 : (a : ℤ) - (b : ℤ) = 0 ∨ (a : ℤ) - (b : ℤ) = 1 := by omega
    rcases hab0 with h0 | h1
    · rw [h0]; simp [sq_nonneg]
    · rw [h1]; ring_nf; exact le_rfl
  have hAab_eq : Aa + Ab = 2 * s ^ 2 + (4 - (q : ℤ)) * s + 2 * ((q - 1 : ℕ) : ℤ) * (d : ℤ) := by
    have habZ : (a : ℤ) + (b : ℤ) = (q : ℤ) := by exact_mod_cast hab
    dsimp only [Aa, Ab]; linear_combination -s * habZ
  have hlin_bound : D_xy * ((Aa + Ab) - 2 * B * (t : ℤ)) ≤ 2 * s * (X_n - Y_n * (t : ℤ)) := by
    have hYt : 2 * (Y_n * s) * (t : ℤ) ≤ 2 * (D_xy * B) * (t : ℤ) := by
      have ht0 : (0 : ℤ) ≤ 2 * (t : ℤ) := by positivity
      have := mul_le_mul_of_nonneg_right hY_lb ht0
      linarith
    rw [hAab_eq]
    dsimp only [s, B] at hX_ub hYt ⊢
    linarith
  have hlin_nn_sum : 0 ≤ D_xy * ((Aa + Ab) - 2 * B * (t : ℤ)) := by
    have : 0 ≤ (Aa - B * (t : ℤ)) + (Ab - B * (t : ℤ)) := add_nonneg hAa_nn hAb_nn
    have : (Aa + Ab) - 2 * B * (t : ℤ) = (Aa - B * (t : ℤ)) + (Ab - B * (t : ℤ)) := by ring
    exact mul_nonneg hDpos.le (by linarith)
  have hsq_bound : D_xy ^ 2 * ((Aa + Ab) - 2 * B * (t : ℤ)) ^ 2 ≤ 4 * s ^ 2 * (X_n - Y_n * (t : ℤ)) ^ 2 := by
    have h1 : (D_xy * ((Aa + Ab) - 2 * B * (t : ℤ))) ^ 2 ≤ (2 * s * (X_n - Y_n * (t : ℤ))) ^ 2 := by
      have hmul := mul_le_mul hlin_bound hlin_bound hlin_nn_sum (hlin_nn_sum.trans hlin_bound)
      linarith only [hmul, sq (D_xy * ((Aa + Ab) - 2 * B * (t : ℤ))), sq (2 * s * (X_n - Y_n * (t : ℤ)))]
    have e1 : (D_xy * ((Aa + Ab) - 2 * B * (t : ℤ))) ^ 2 = D_xy ^ 2 * ((Aa + Ab) - 2 * B * (t : ℤ)) ^ 2 := by ring
    have e2 : (2 * s * (X_n - Y_n * (t : ℤ))) ^ 2 = 4 * s ^ 2 * (X_n - Y_n * (t : ℤ)) ^ 2 := by ring
    linarith only [h1, e1, e2]
  have hmulD := mul_le_mul_of_nonneg_left hsum_par (sq_nonneg D_xy)
  have hmulD_diff := mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg D_xy)
  have hcomb : s ^ 2 * (8 * D_xy ^ 2 * (2 * (q : ℤ) * (d : ℤ) -
      ((dpMonoSubdiag q r d a (pLinC r c) t : ℤ) + (dpMonoSubdiag q r d b (pLinC r c) t : ℤ)))) ≤
      s ^ 2 * (4 * (X_n - Y_n * (t : ℤ)) ^ 2 + D_xy ^ 2) := by
    have eL : s ^ 2 * (8 * D_xy ^ 2 * (2 * (q : ℤ) * (d : ℤ) -
        ((dpMonoSubdiag q r d a (pLinC r c) t : ℤ) + (dpMonoSubdiag q r d b (pLinC r c) t : ℤ)))) =
        D_xy ^ 2 * (8 * s ^ 2 * (2 * (q : ℤ) * (d : ℤ) -
        ((dpMonoSubdiag q r d a (pLinC r c) t : ℤ) + (dpMonoSubdiag q r d b (pLinC r c) t : ℤ)))) := by ring
    have eR : D_xy ^ 2 * (((Aa + Ab) - 2 * B * (t : ℤ)) ^ 2 + (Aa - Ab) ^ 2) =
        D_xy ^ 2 * ((Aa + Ab) - 2 * B * (t : ℤ)) ^ 2 + D_xy ^ 2 * (Aa - Ab) ^ 2 := by ring
    have eR2 : 4 * s ^ 2 * (X_n - Y_n * (t : ℤ)) ^ 2 + D_xy ^ 2 * s ^ 2 =
        s ^ 2 * (4 * (X_n - Y_n * (t : ℤ)) ^ 2 + D_xy ^ 2) := by ring
    linarith only [hmulD, hmulD_diff, hsq_bound, eL, eR, eR2]
  have hs2_pos : 0 < s ^ 2 := by positivity
  have hcancel := le_of_mul_le_mul_left hcomb hs2_pos
  linarith

/-! ### 5. Pure-ℤ Remainder-Free Bernstein Polynomial Certificates -/

private theorem w70_B1_R1_g0 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 ≤ 3888*q^6*rp + 18144*q^5*rp^2 + 28080*q^4*rp^3 + 269568*q^4*rp^2 + 2481408*q^3*rp^3 + 207360*q^2*rp^4 + 7769088*q^2*rp^3 + 12939264*q*rp^4 + 8957952*rp^5 := by
  have heq : 3888*q^6*rp + 18144*q^5*rp^2 + 28080*q^4*rp^3 + 269568*q^4*rp^2 + 2481408*q^3*rp^3 + 207360*q^2*rp^4 + 7769088*q^2*rp^3 + 12939264*q*rp^4 + 8957952*rp^5 =
      304992 * u ^ 7 +
      1721520 * u ^ 6 * w +
      152053200 * u ^ 6 +
      4110912 * u ^ 5 * w ^ 2 +
      718515360 * u ^ 5 * w +
      31252295232 * u ^ 5 +
      5378400 * u ^ 4 * w ^ 3 +
      1394814816 * u ^ 4 * w ^ 2 +
      119779525872 * u ^ 4 * w +
      3406379828112 * u ^ 4 +
      4160160 * u ^ 3 * w ^ 4 +
      1422717696 * u ^ 3 * w ^ 3 +
      181121351616 * u ^ 3 * w ^ 2 +
      10179556763328 * u ^ 3 * w +
      213238158602112 * u ^ 3 +
      1901232 * u ^ 2 * w ^ 5 +
      803827152 * u ^ 2 * w ^ 4 +
      134959059360 * u ^ 2 * w ^ 3 +
      11257009165152 * u ^ 2 * w ^ 2 +
      466794779503104 * u ^ 2 * w +
      7702904252211840 * u ^ 2 +
      475200 * u * w ^ 6 +
      238502880 * u * w ^ 5 +
      49543899264 * u * w ^ 4 +
      5456731707072 * u * w ^ 3 +
      336307711121280 * u * w ^ 2 +
      11003269432787712 * u * w +
      149376207110386176 * u +
      50112 * w ^ 7 +
      29040768 * w ^ 6 +
      7170002928 * w ^ 5 +
      978351718032 * w ^ 4 +
      79729210096128 * w ^ 3 +
      3882411515776896 * w ^ 2 +
      104641568579628288 * w +
      1204688262081081600 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B1_R1_g1 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 ≤ 2592*q^6*rp + 12096*q^5*rp^2 + 18720*q^4*rp^3 + 158976*q^4*rp^2 + 1668096*q^3*rp^3 + 117504*q^2*rp^4 + 4405248*q^2*rp^3 + 10119168*q*rp^4 + 8460288*rp^5 := by
  have heq : 2592*q^6*rp + 12096*q^5*rp^2 + 18720*q^4*rp^3 + 158976*q^4*rp^2 + 1668096*q^3*rp^3 + 117504*q^2*rp^4 + 4405248*q^2*rp^3 + 10119168*q*rp^4 + 8460288*rp^5 =
      203328 * u ^ 7 +
      1147680 * u ^ 6 * w +
      101064672 * u ^ 6 +
      2740608 * u ^ 5 * w ^ 2 +
      477766080 * u ^ 5 * w +
      20839536000 * u ^ 5 +
      3585600 * u ^ 4 * w ^ 3 +
      927782208 * u ^ 4 * w ^ 2 +
      79790076576 * u ^ 4 * w +
      2277967975776 * u ^ 4 +
      2773440 * u ^ 3 * w ^ 4 +
      946612224 * u ^ 3 * w ^ 3 +
      120583739520 * u ^ 3 * w ^ 2 +
      6793271604864 * u ^ 3 * w +
      142810512387840 * u ^ 3 +
      1267488 * u ^ 2 * w ^ 5 +
      534951648 * u ^ 2 * w ^ 4 +
      89822591424 * u ^ 2 * w ^ 3 +
      7502380411968 * u ^ 2 * w ^ 2 +
      311811203676672 * u ^ 2 * w +
      5160460165986816 * u ^ 2 +
      316800 * u * w ^ 6 +
      158753088 * u * w ^ 5 +
      32968703232 * u * w ^ 4 +
      3633647326848 * u * w ^ 3 +
      224260268274432 * u * w ^ 2 +
      7351381180145664 * u * w +
      100029095406249984 * u +
      33408 * w ^ 7 +
      19332864 * w ^ 6 +
      4770850464 * w ^ 5 +
      651135422304 * w ^ 4 +
      53104580310528 * w ^ 3 +
      2589030712240128 * w ^ 2 +
      69887798171361792 * w +
      806010519605414400 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B1_R1_g2 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 ≤ 1296*q^6*rp + 6048*q^5*rp^2 + 9360*q^4*rp^3 + 69120*q^4*rp^2 + 840960*q^3*rp^3 + 48384*q^2*rp^4 + 1926144*q^2*rp^3 + 5142528*q*rp^4 + 6469632*rp^5 := by
  have heq : 1296*q^6*rp + 6048*q^5*rp^2 + 9360*q^4*rp^3 + 69120*q^4*rp^2 + 840960*q^3*rp^3 + 48384*q^2*rp^4 + 1926144*q^2*rp^3 + 5142528*q*rp^4 + 6469632*rp^5 =
      101664 * u ^ 7 +
      573840 * u ^ 6 * w +
      50380272 * u ^ 6 +
      1370304 * u ^ 5 * w ^ 2 +
      238260960 * u ^ 5 * w +
      10444222656 * u ^ 5 +
      1792800 * u ^ 4 * w ^ 3 +
      462843936 * u ^ 4 * w ^ 2 +
      39914440272 * u ^ 4 * w +
      1146332304432 * u ^ 4 +
      1386720 * u ^ 3 * w ^ 4 +
      472372992 * u ^ 3 * w ^ 3 +
      60256625472 * u ^ 3 * w ^ 2 +
      3407103300672 * u ^ 3 * w +
      71994905580672 * u ^ 3 +
      633744 * u ^ 2 * w ^ 5 +
      267009264 * u ^ 2 * w ^ 4 +
      44857582560 * u ^ 2 * w ^ 3 +
      3754858425120 * u ^ 2 * w ^ 2 +
      156574921079808 * u ^ 2 * w +
      2601897307422336 * u ^ 2 +
      158400 * u * w ^ 6 +
      79252128 * u * w ^ 5 +
      16458936192 * u * w ^ 4 +
      1816200332352 * u * w ^ 3 +
      112322773713024 * u * w ^ 2 +
      3691899710242560 * u * w +
      50392581205934592 * u +
      16704 * w ^ 7 +
      9652608 * w ^ 6 +
      2381291856 * w ^ 5 +
      325184513328 * w ^ 4 +
      26553192966144 * w ^ 3 +
      1296774735117696 * w ^ 2 +
      35078007673725696 * w +
      405511569034387200 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B1_R1_h0 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1455*q^8 - 13014*q^7*rp + 34497*q^6*rp^2 - 67248*q^6*rp + 191880*q^5*rp^2 - 173448*q^4*rp^3 - 3352896*q^4*rp^2 - 1327104*q^3*rp^4 - 376704*q^3*rp^3 + 964224*q^2*rp^4 - 20708352*q^2*rp^3 + 3981312*q^2*rp^2 - 12939264*q*rp^4 - 8957952*rp^5 := by
  have heq : -1455*q^8 - 13014*q^7*rp + 34497*q^6*rp^2 - 67248*q^6*rp + 191880*q^5*rp^2 - 173448*q^4*rp^3 - 3352896*q^4*rp^2 - 1327104*q^3*rp^4 - 376704*q^3*rp^3 + 964224*q^2*rp^4 - 20708352*q^2*rp^3 + 3981312*q^2*rp^2 - 12939264*q*rp^4 - 8957952*rp^5 =
      110505 * u ^ 8 +
      759066 * u ^ 7 * w +
      34307634 * u ^ 7 +
      2253819 * u ^ 6 * w ^ 2 +
      224301900 * u ^ 6 * w +
      4211616189 * u ^ 6 +
      3770808 * u ^ 5 * w ^ 3 +
      607968450 * u ^ 5 * w ^ 2 +
      27816102846 * u ^ 5 * w +
      256499153724 * u ^ 5 +
      3878715 * u ^ 4 * w ^ 4 +
      886871220 * u ^ 4 * w ^ 3 +
      69021712071 * u ^ 4 * w ^ 2 +
      1930667491788 * u ^ 4 * w +
      7977263685348 * u ^ 4 +
      2504130 * u ^ 3 * w ^ 5 +
      751744086 * u ^ 3 * w ^ 4 +
      84957215028 * u ^ 3 * w ^ 3 +
      4306111189752 * u ^ 3 * w ^ 2 +
      84671730940656 * u ^ 3 * w +
      126594477507072 * u ^ 3 +
      987141 * u ^ 2 * w ^ 6 +
      369621252 * u ^ 2 * w ^ 5 +
      55434505419 * u ^ 2 * w ^ 4 +
      4166952666168 * u ^ 2 * w ^ 3 +
      157483958413608 * u ^ 2 * w ^ 2 +
      2430949273729632 * u ^ 2 * w +
      1863354571833072 * u ^ 2 +
      216204 * u * w ^ 7 +
      97310838 * u * w ^ 6 +
      18273396942 * u * w ^ 5 +
      1833984483468 * u * w ^ 4 +
      103948231138320 * u * w ^ 3 +
      3171939697324800 * u * w ^ 2 +
      41786280576591072 * u * w +
      46918991838171072 * u +
      20028 * w ^ 8 +
      10536636 * w ^ 7 +
      2378881137 * w ^ 6 +
      298983626940 * w ^ 5 +
      22621928941812 * w ^ 4 +
      1033591487835936 * w ^ 3 +
      26640919382751408 * w ^ 2 +
      311489604508529856 * w +
      489913289035677120 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B1_R1_h1 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1455*q^8 - 13014*q^7*rp + 34497*q^6*rp^2 - 58032*q^6*rp + 228744*q^5*rp^2 - 210312*q^4*rp^3 - 3057984*q^4*rp^2 - 1327104*q^3*rp^4 - 800640*q^3*rp^3 + 1074816*q^2*rp^4 - 13280256*q^2*rp^3 + 3981312*q^2*rp^2 + 663552*q*rp^5 - 10119168*q*rp^4 - 8460288*rp^5 := by
  have heq : -1455*q^8 - 13014*q^7*rp + 34497*q^6*rp^2 - 58032*q^6*rp + 228744*q^5*rp^2 - 210312*q^4*rp^3 - 3057984*q^4*rp^2 - 1327104*q^3*rp^4 - 800640*q^3*rp^3 + 1074816*q^2*rp^4 - 13280256*q^2*rp^3 + 3981312*q^2*rp^2 + 663552*q*rp^5 - 10119168*q*rp^4 - 8460288*rp^5 =
      110505 * u ^ 8 +
      759066 * u ^ 7 * w +
      34178610 * u ^ 7 +
      2253819 * u ^ 6 * w ^ 2 +
      223684428 * u ^ 6 * w +
      4186428861 * u ^ 6 +
      3770808 * u ^ 5 * w ^ 3 +
      606788802 * u ^ 5 * w ^ 2 +
      27712201662 * u ^ 5 * w +
      255443221308 * u ^ 5 +
      3878715 * u ^ 4 * w ^ 4 +
      885756084 * u ^ 4 * w ^ 3 +
      68873380551 * u ^ 4 * w ^ 2 +
      1927572832716 * u ^ 4 * w +
      8108915093220 * u ^ 4 +
      2504130 * u ^ 3 * w ^ 5 +
      751246422 * u ^ 3 * w ^ 4 +
      84883063092 * u ^ 3 * w ^ 3 +
      4306659560184 * u ^ 3 * w ^ 2 +
      85165101630192 * u ^ 3 * w +
      144976306358784 * u ^ 3 +
      987141 * u ^ 2 * w ^ 6 +
      369575172 * u ^ 2 * w ^ 5 +
      55447582923 * u ^ 2 * w ^ 4 +
      4173742941240 * u ^ 2 * w ^ 3 +
      158375668418856 * u ^ 2 * w ^ 2 +
      2479478257187424 * u ^ 2 * w +
      2828676448569072 * u ^ 2 +
      216204 * u * w ^ 7 +
      97347702 * u * w ^ 6 +
      18296400078 * u * w ^ 5 +
      1839584972940 * u * w ^ 4 +
      104645365523472 * u * w ^ 3 +
      3219326936771328 * u * w ^ 2 +
      43466761728996576 * u * w +
      71328957917882304 * u +
      20028 * w ^ 8 +
      10545852 * w ^ 7 +
      2384272497 * w ^ 6 +
      300331337916 * w ^ 5 +
      22808487084276 * w ^ 4 +
      1049033795133216 * w ^ 3 +
      27405236896682160 * w ^ 2 +
      332435023364551872 * w +
      735094672016848320 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B1_R1_h2 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1455*q^8 - 13014*q^7*rp + 34497*q^6*rp^2 - 48816*q^6*rp + 265608*q^5*rp^2 - 247176*q^4*rp^3 - 2818368*q^4*rp^2 - 1327104*q^3*rp^4 - 1169280*q^3*rp^3 + 853632*q^2*rp^4 - 6736896*q^2*rp^3 + 3981312*q^2*rp^2 + 1327104*q*rp^5 - 5142528*q*rp^4 - 6469632*rp^5 := by
  have heq : -1455*q^8 - 13014*q^7*rp + 34497*q^6*rp^2 - 48816*q^6*rp + 265608*q^5*rp^2 - 247176*q^4*rp^3 - 2818368*q^4*rp^2 - 1327104*q^3*rp^4 - 1169280*q^3*rp^3 + 853632*q^2*rp^4 - 6736896*q^2*rp^3 + 3981312*q^2*rp^2 + 1327104*q*rp^5 - 5142528*q*rp^4 - 6469632*rp^5 =
      110505 * u ^ 8 +
      759066 * u ^ 7 * w +
      34049586 * u ^ 7 +
      2253819 * u ^ 6 * w ^ 2 +
      223066956 * u ^ 6 * w +
      4156154301 * u ^ 6 +
      3770808 * u ^ 5 * w ^ 3 +
      605609154 * u ^ 5 * w ^ 2 +
      27587951550 * u ^ 5 * w +
      252946496316 * u ^ 5 +
      3878715 * u ^ 4 * w ^ 4 +
      884640948 * u ^ 4 * w ^ 3 +
      68691926727 * u ^ 4 * w ^ 2 +
      1919738753484 * u ^ 4 * w +
      8071397291748 * u ^ 4 +
      2504130 * u ^ 3 * w ^ 5 +
      750748758 * u ^ 3 * w ^ 4 +
      84780765492 * u ^ 3 * w ^ 3 +
      4301118126840 * u ^ 3 * w ^ 2 +
      85219914932976 * u ^ 3 * w +
      152847518808576 * u ^ 3 +
      987141 * u ^ 2 * w ^ 6 +
      369529092 * u ^ 2 * w ^ 5 +
      55447444683 * u ^ 2 * w ^ 4 +
      4176696392760 * u ^ 2 * w ^ 3 +
      158850095288616 * u ^ 2 * w ^ 2 +
      2507859590251104 * u ^ 2 * w +
      3429636646645488 * u ^ 2 +
      216204 * u * w ^ 7 +
      97384566 * u * w ^ 6 +
      18316140750 * u * w ^ 5 +
      1843995492492 * u * w ^ 4 +
      105169014182928 * u * w ^ 3 +
      3254077848201984 * u * w ^ 2 +
      44687423059920096 * u * w +
      89051903947724736 * u +
      20028 * w ^ 8 +
      10555068 * w ^ 7 +
      2389332081 * w ^ 6 +
      301533233340 * w ^ 5 +
      22968357110004 * w ^ 4 +
      1061872431490848 * w ^ 3 +
      28026757028976816 * w ^ 2 +
      349206141089719488 * w +
      929465617822979520 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B1_R1_h3 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1455*q^8 - 13014*q^7*rp + 34497*q^6*rp^2 - 39600*q^6*rp + 302472*q^5*rp^2 - 284040*q^4*rp^3 - 2634048*q^4*rp^2 - 1327104*q^3*rp^4 - 1482624*q^3*rp^3 + 300672*q^2*rp^4 - 746496*q^2*rp^3 + 3981312*q^2*rp^2 + 1990656*q*rp^5 := by
  have heq : -1455*q^8 - 13014*q^7*rp + 34497*q^6*rp^2 - 39600*q^6*rp + 302472*q^5*rp^2 - 284040*q^4*rp^3 - 2634048*q^4*rp^2 - 1327104*q^3*rp^4 - 1482624*q^3*rp^3 + 300672*q^2*rp^4 - 746496*q^2*rp^3 + 3981312*q^2*rp^2 + 1990656*q*rp^5 =
      110505 * u ^ 8 +
      759066 * u ^ 7 * w +
      33920562 * u ^ 7 +
      2253819 * u ^ 6 * w ^ 2 +
      222449484 * u ^ 6 * w +
      4120792509 * u ^ 6 +
      3770808 * u ^ 5 * w ^ 3 +
      604429506 * u ^ 5 * w ^ 2 +
      27443352510 * u ^ 5 * w +
      249075333948 * u ^ 5 +
      3878715 * u ^ 4 * w ^ 4 +
      883525812 * u ^ 4 * w ^ 3 +
      68477350599 * u ^ 4 * w ^ 2 +
      1907317871052 * u ^ 4 * w +
      7876183095012 * u ^ 4 +
      2504130 * u ^ 3 * w ^ 5 +
      750251094 * u ^ 3 * w ^ 4 +
      84650322228 * u ^ 3 * w ^ 3 +
      4289626899192 * u ^ 3 * w ^ 2 +
      84857222699760 * u ^ 3 * w +
      150999453037056 * u ^ 3 +
      987141 * u ^ 2 * w ^ 6 +
      369483012 * u ^ 2 * w ^ 5 +
      55434090699 * u ^ 2 * w ^ 4 +
      4175877053496 * u ^ 2 * w ^ 3 +
      158921682227496 * u ^ 2 * w ^ 2 +
      2517179204633184 * u ^ 2 * w +
      3693450842580720 * u ^ 2 +
      216204 * u * w ^ 7 +
      97421430 * u * w ^ 6 +
      18332618958 * u * w ^ 5 +
      1847230640268 * u * w ^ 4 +
      105523567840272 * u * w ^ 3 +
      3276687659053824 * u * w ^ 2 +
      45473089592440032 * u * w +
      100554494437138368 * u +
      20028 * w ^ 8 +
      10564284 * w ^ 7 +
      2394059889 * w ^ 6 +
      302590640316 * w ^ 5 +
      23102038010100 * w ^ 4 +
      1072182444971808 * w ^ 3 +
      28511123364044976 * w ^ 2 +
      362015154770752704 * w +
      1076217536822070720 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B2_R1_c0 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1536*q^8 - 13824*q^7*rp + 37440*q^6*rp^2 - 73728*q^6*rp + 32256*q^5*rp^2 - 179712*q^4*rp^3 - 3714048*q^4*rp^2 - 1327104*q^3*rp^4 + 1575936*q^3*rp^3 + 2737152*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2 := by
  have heq : -1536*q^8 - 13824*q^7*rp + 37440*q^6*rp^2 - 73728*q^6*rp + 32256*q^5*rp^2 - 179712*q^4*rp^3 - 3714048*q^4*rp^2 - 1327104*q^3*rp^4 + 1575936*q^3*rp^3 + 2737152*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2 =
      120576 * u ^ 8 +
      828672 * u ^ 7 * w +
      38767872 * u ^ 7 +
      2462016 * u ^ 6 * w ^ 2 +
      250995072 * u ^ 6 * w +
      5088650304 * u ^ 6 +
      4122240 * u ^ 5 * w ^ 3 +
      675571968 * u ^ 5 * w ^ 2 +
      32220729216 * u ^ 5 * w +
      355287680256 * u ^ 5 +
      4244160 * u ^ 4 * w ^ 4 +
      980605824 * u ^ 4 * w ^ 3 +
      78113380032 * u ^ 4 * w ^ 2 +
      2330550696192 * u ^ 4 * w +
      14808991782144 * u ^ 4 +
      2743296 * u ^ 3 * w ^ 5 +
      828402432 * u ^ 3 * w ^ 4 +
      94804023552 * u ^ 3 * w ^ 3 +
      4944713037312 * u ^ 3 * w ^ 2 +
      105820708454400 * u ^ 3 * w +
      416788943416320 * u ^ 3 +
      1083072 * u ^ 2 * w ^ 6 +
      406491264 * u ^ 2 * w ^ 5 +
      61317448128 * u ^ 2 * w ^ 4 +
      4668015945216 * u ^ 2 * w ^ 3 +
      181689043189248 * u ^ 2 * w ^ 2 +
      3066676493349888 * u ^ 2 * w +
      9055990651459584 * u ^ 2 +
      237696 * u * w ^ 7 +
      106934016 * u * w ^ 6 +
      20104601472 * u * w ^ 5 +
      2026260595968 * u * w ^ 4 +
      116020503920640 * u * w ^ 3 +
      3628057921201152 * u * w ^ 2 +
      51489786717413376 * u * w +
      137969471769415680 * u +
      22080 * w ^ 8 +
      11584128 * w ^ 7 +
      2609875776 * w ^ 6 +
      327694672128 * w ^ 5 +
      24820391656704 * w ^ 4 +
      1139827291216896 * w ^ 3 +
      29813125525616640 * w ^ 2 +
      365396391245328384 * w +
      895344378534027264 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B2_R1_c1 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1536*q^8 - 13824*q^7*rp + 37440*q^6*rp^2 - 64512*q^6*rp + 69120*q^5*rp^2 - 226944*q^4*rp^3 - 3419136*q^4*rp^2 - 1327104*q^3*rp^4 + 1152000*q^3*rp^3 + 2847744*q^2*rp^4 - 5511168*q^2*rp^3 + 3981312*q^2*rp^2 + 663552*q*rp^5 + 2820096*q*rp^4 + 497664*rp^5 := by
  have heq : -1536*q^8 - 13824*q^7*rp + 37440*q^6*rp^2 - 64512*q^6*rp + 69120*q^5*rp^2 - 226944*q^4*rp^3 - 3419136*q^4*rp^2 - 1327104*q^3*rp^4 + 1152000*q^3*rp^3 + 2847744*q^2*rp^4 - 5511168*q^2*rp^3 + 3981312*q^2*rp^2 + 663552*q*rp^5 + 2820096*q*rp^4 + 497664*rp^5 =
      120576 * u ^ 8 +
      828672 * u ^ 7 * w +
      38555904 * u ^ 7 +
      2462016 * u ^ 6 * w ^ 2 +
      249921408 * u ^ 6 * w +
      5029580352 * u ^ 6 +
      4122240 * u ^ 5 * w ^ 3 +
      673334784 * u ^ 5 * w ^ 2 +
      31959690624 * u ^ 5 * w +
      348394584576 * u ^ 5 +
      4244160 * u ^ 4 * w ^ 4 +
      978153216 * u ^ 4 * w ^ 3 +
      77666854464 * u ^ 4 * w ^ 2 +
      2305295028096 * u ^ 4 * w +
      14391663364992 * u ^ 4 +
      2743296 * u ^ 3 * w ^ 5 +
      826909440 * u ^ 3 * w ^ 4 +
      94433885952 * u ^ 3 * w ^ 3 +
      4912254589440 * u ^ 3 * w ^ 2 +
      104678199307776 * u ^ 3 * w +
      404766985433088 * u ^ 3 +
      1083072 * u ^ 2 * w ^ 6 +
      406009728 * u ^ 2 * w ^ 5 +
      61168598208 * u ^ 2 * w ^ 4 +
      4650720837888 * u ^ 2 * w ^ 3 +
      180789513460992 * u ^ 2 * w ^ 2 +
      3048598316657664 * u ^ 2 * w +
      9030605717904384 * u ^ 2 +
      237696 * u * w ^ 7 +
      106867200 * u * w ^ 6 +
      20081321856 * u * w ^ 5 +
      2023252555776 * u * w ^ 4 +
      115863684496896 * u * w ^ 3 +
      3627795569743872 * u * w ^ 2 +
      51752256951367680 * u * w +
      144796736071206912 * u +
      22080 * w ^ 8 +
      11582976 * w ^ 7 +
      2609865408 * w ^ 6 +
      327836263296 * w ^ 5 +
      24857335712640 * w ^ 4 +
      1144134281745408 * w ^ 3 +
      30080186246894592 * w ^ 2 +
      374005559660390400 * w +
      1009364478091198464 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B2_R1_c2 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1536*q^8 - 13824*q^7*rp + 37440*q^6*rp^2 - 55296*q^6*rp + 105984*q^5*rp^2 - 274176*q^4*rp^3 - 3179520*q^4*rp^2 - 1327104*q^3*rp^4 + 783360*q^3*rp^3 + 2626560*q^2*rp^4 + 1032192*q^2*rp^3 + 3981312*q^2*rp^2 + 1327104*q*rp^5 + 7796736*q*rp^4 + 2488320*rp^5 := by
  have heq : -1536*q^8 - 13824*q^7*rp + 37440*q^6*rp^2 - 55296*q^6*rp + 105984*q^5*rp^2 - 274176*q^4*rp^3 - 3179520*q^4*rp^2 - 1327104*q^3*rp^4 + 783360*q^3*rp^3 + 2626560*q^2*rp^4 + 1032192*q^2*rp^3 + 3981312*q^2*rp^2 + 1327104*q*rp^5 + 7796736*q*rp^4 + 2488320*rp^5 =
      120576 * u ^ 8 +
      828672 * u ^ 7 * w +
      38343936 * u ^ 7 +
      2462016 * u ^ 6 * w ^ 2 +
      248847744 * u ^ 6 * w +
      4965423168 * u ^ 6 +
      4122240 * u ^ 5 * w ^ 3 +
      671097600 * u ^ 5 * w ^ 2 +
      31678303104 * u ^ 5 * w +
      340060696320 * u ^ 5 +
      4244160 * u ^ 4 * w ^ 4 +
      975700608 * u ^ 4 * w ^ 3 +
      77187206592 * u ^ 4 * w ^ 2 +
      2275299939840 * u ^ 4 * w +
      13805165738496 * u ^ 4 +
      2743296 * u ^ 3 * w ^ 5 +
      825416448 * u ^ 3 * w ^ 4 +
      94035602688 * u ^ 3 * w ^ 3 +
      4873706337792 * u ^ 3 * w ^ 2 +
      103097132774400 * u ^ 3 * w +
      382234411047936 * u ^ 3 +
      1083072 * u ^ 2 * w ^ 6 +
      405528192 * u ^ 2 * w ^ 5 +
      61006532544 * u ^ 2 * w ^ 4 +
      4629588907008 * u ^ 2 * w ^ 3 +
      179472700597248 * u ^ 2 * w ^ 2 +
      3010372489571328 * u ^ 2 * w +
      8640859105689600 * u ^ 2 +
      237696 * u * w ^ 7 +
      106800384 * u * w ^ 6 +
      20054779776 * u * w ^ 5 +
      2019054545664 * u * w ^ 4 +
      115533379347456 * u * w ^ 3 +
      3614896890270720 * u * w ^ 2 +
      51554907363840000 * u * w +
      144936980323129344 * u +
      22080 * w ^ 8 +
      11581824 * w ^ 7 +
      2609523264 * w ^ 6 +
      327832038912 * w ^ 5 +
      24867591651840 * w ^ 4 +
      1145837601334272 * w ^ 3 +
      30204449586536448 * w ^ 2 +
      378440426944598016 * w +
      1072574140473329664 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B2_R1_c3 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1536*q^8 - 13824*q^7*rp + 37440*q^6*rp^2 - 46080*q^6*rp + 142848*q^5*rp^2 - 321408*q^4*rp^3 - 2995200*q^4*rp^2 - 1327104*q^3*rp^4 + 470016*q^3*rp^3 + 2073600*q^2*rp^4 + 7022592*q^2*rp^3 + 3981312*q^2*rp^2 + 1990656*q*rp^5 + 12939264*q*rp^4 + 8957952*rp^5 := by
  have heq : -1536*q^8 - 13824*q^7*rp + 37440*q^6*rp^2 - 46080*q^6*rp + 142848*q^5*rp^2 - 321408*q^4*rp^3 - 2995200*q^4*rp^2 - 1327104*q^3*rp^4 + 470016*q^3*rp^3 + 2073600*q^2*rp^4 + 7022592*q^2*rp^3 + 3981312*q^2*rp^2 + 1990656*q*rp^5 + 12939264*q*rp^4 + 8957952*rp^5 =
      120576 * u ^ 8 +
      828672 * u ^ 7 * w +
      38131968 * u ^ 7 +
      2462016 * u ^ 6 * w ^ 2 +
      247774080 * u ^ 6 * w +
      4896178752 * u ^ 6 +
      4122240 * u ^ 5 * w ^ 3 +
      668860416 * u ^ 5 * w ^ 2 +
      31376566656 * u ^ 5 * w +
      330352370688 * u ^ 5 +
      4244160 * u ^ 4 * w ^ 4 +
      973248000 * u ^ 4 * w ^ 3 +
      76674436416 * u ^ 4 * w ^ 2 +
      2240718048384 * u ^ 4 * w +
      13060971716736 * u ^ 4 +
      2743296 * u ^ 3 * w ^ 5 +
      823923456 * u ^ 3 * w ^ 4 +
      93609173760 * u ^ 3 * w ^ 3 +
      4829208291840 * u ^ 3 * w ^ 2 +
      101098560705024 * u ^ 3 * w +
      349982558441472 * u ^ 3 +
      1083072 * u ^ 2 * w ^ 6 +
      405046656 * u ^ 2 * w ^ 5 +
      60831251136 * u ^ 2 * w ^ 4 +
      4604684185344 * u ^ 2 * w ^ 3 +
      177753047802624 * u ^ 2 * w ^ 2 +
      2953084943803392 * u ^ 2 * w +
      7913966491333632 * u ^ 2 +
      237696 * u * w ^ 7 +
      106733568 * u * w ^ 6 +
      20024975232 * u * w ^ 5 +
      2013681163776 * u * w ^ 4 +
      115033979195904 * u * w ^ 3 +
      3589857110218752 * u * w ^ 2 +
      50922562977908736 * u * w +
      138856869034622976 * u +
      22080 * w ^ 8 +
      11580672 * w ^ 7 +
      2608849344 * w ^ 6 +
      327683326080 * w ^ 5 +
      24851658465408 * w ^ 4 +
      1145012298046464 * w ^ 3 +
      30191559128951808 * w ^ 2 +
      378913190184671232 * w +
      1088164776048420864 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_C_R1_c0 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1536*q^8 - 13824*q^7*rp + 105984*q^6*rp^2 - 73728*q^6*rp - 889344*q^5*rp^2 - 622080*q^4*rp^3 - 1207296*q^4*rp^2 - 4313088*q^3*rp^4 + 1575936*q^3*rp^3 + 8709120*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2 := by
  have heq : -1536*q^8 - 13824*q^7*rp + 105984*q^6*rp^2 - 73728*q^6*rp - 889344*q^5*rp^2 - 622080*q^4*rp^3 - 1207296*q^4*rp^2 - 4313088*q^3*rp^4 + 1575936*q^3*rp^3 + 8709120*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2 =
      394752 * u ^ 8 +
      2747904 * u ^ 7 * w +
      126064128 * u ^ 7 +
      8288256 * u ^ 6 * w ^ 2 +
      834599424 * u ^ 6 * w +
      16371982848 * u ^ 6 +
      14129664 * u ^ 5 * w ^ 3 +
      2299170816 * u ^ 5 * w ^ 2 +
      108067350528 * u ^ 5 * w +
      1132484639232 * u ^ 5 +
      14868480 * u ^ 4 * w ^ 4 +
      3424233984 * u ^ 4 * w ^ 3 +
      271362272256 * u ^ 4 * w ^ 2 +
      8008791899136 * u ^ 4 * w +
      48397826864640 * u ^ 4 +
      9871872 * u ^ 3 * w ^ 5 +
      2980658688 * u ^ 3 * w ^ 4 +
      341282098176 * u ^ 3 * w ^ 3 +
      17835524474880 * u ^ 3 * w ^ 2 +
      384294972269568 * u ^ 3 * w +
      1592193961509888 * u ^ 3 +
      4030464 * u ^ 2 * w ^ 6 +
      1516635648 * u ^ 2 * w ^ 5 +
      229817627136 * u ^ 2 * w ^ 4 +
      17639941168128 * u ^ 2 * w ^ 3 +
      698053497366528 * u ^ 2 * w ^ 2 +
      12301643933623296 * u ^ 2 * w +
      48060679054752768 * u ^ 2 +
      923136 * u * w ^ 7 +
      417524736 * u * w ^ 6 +
      79133193216 * u * w ^ 5 +
      8076486852096 * u * w ^ 4 +
      472268280916992 * u * w ^ 3 +
      15364481693174784 * u * w ^ 2 +
      239844113430005760 * u * w +
      1054910435398164480 * u +
      90624 * w ^ 8 +
      47949312 * w ^ 7 +
      10930759680 * w ^ 6 +
      1395762898944 * w ^ 5 +
      108411853324800 * w ^ 4 +
      5183140707757056 * w ^ 3 +
      145730084457409536 * w ^ 2 +
      2100037313811062784 * w +
      10279891022909067264 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_C_R1_c1 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1536*q^8 - 13824*q^7*rp + 105984*q^6*rp^2 - 64512*q^6*rp - 852480*q^5*rp^2 - 806400*q^4*rp^3 - 912384*q^4*rp^2 - 4313088*q^3*rp^4 + 2995200*q^3*rp^3 + 9704448*q^2*rp^4 - 10524672*q^2*rp^3 + 3981312*q^2*rp^2 + 2654208*q*rp^5 + 2820096*q*rp^4 + 497664*rp^5 := by
  have heq : -1536*q^8 - 13824*q^7*rp + 105984*q^6*rp^2 - 64512*q^6*rp - 852480*q^5*rp^2 - 806400*q^4*rp^3 - 912384*q^4*rp^2 - 4313088*q^3*rp^4 + 2995200*q^3*rp^3 + 9704448*q^2*rp^4 - 10524672*q^2*rp^3 + 3981312*q^2*rp^2 + 2654208*q*rp^5 + 2820096*q*rp^4 + 497664*rp^5 =
      394752 * u ^ 8 +
      2747904 * u ^ 7 * w +
      124755456 * u ^ 7 +
      8288256 * u ^ 6 * w ^ 2 +
      827493888 * u ^ 6 * w +
      15957511680 * u ^ 6 +
      14129664 * u ^ 5 * w ^ 3 +
      2282950656 * u ^ 5 * w ^ 2 +
      106074537984 * u ^ 5 * w +
      1074179799552 * u ^ 5 +
      14868480 * u ^ 4 * w ^ 4 +
      3404097024 * u ^ 4 * w ^ 3 +
      267505127424 * u ^ 4 * w ^ 2 +
      7769804356608 * u ^ 4 * w +
      43674898220544 * u ^ 4 +
      9871872 * u ^ 3 * w ^ 5 +
      2966005248 * u ^ 3 * w ^ 4 +
      337431229440 * u ^ 3 * w ^ 3 +
      17463376404480 * u ^ 3 * w ^ 2 +
      368728452074496 * u ^ 3 * w +
      1357096597662720 * u ^ 3 +
      4030464 * u ^ 2 * w ^ 6 +
      1510396416 * u ^ 2 * w ^ 5 +
      227724369408 * u ^ 2 * w ^ 4 +
      17362773728256 * u ^ 2 * w ^ 3 +
      680016487458816 * u ^ 2 * w ^ 2 +
      11727986581767168 * u ^ 2 * w +
      40990537501344768 * u ^ 2 +
      923136 * u * w ^ 7 +
      416087040 * u * w ^ 6 +
      78545286144 * u * w ^ 5 +
      7977284759040 * u * w ^ 4 +
      463446859846656 * u * w ^ 3 +
      14929843633431552 * u * w ^ 2 +
      228644768999307264 * u * w +
      937825860703475712 * u +
      90624 * w ^ 8 +
      47811072 * w ^ 7 +
      10864045056 * w ^ 6 +
      1382065969152 * w ^ 5 +
      106863350610432 * w ^ 4 +
      5079227554200576 * w ^ 3 +
      141602004957324288 * w ^ 2 +
      2010483290567884800 * w +
      9466050567810238464 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_C_R1_c2 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1536*q^8 - 13824*q^7*rp + 105984*q^6*rp^2 - 55296*q^6*rp - 815616*q^5*rp^2 - 990720*q^4*rp^3 - 672768*q^4*rp^2 - 4313088*q^3*rp^4 + 4469760*q^3*rp^3 + 10368000*q^2*rp^4 - 8994816*q^2*rp^3 + 3981312*q^2*rp^2 + 5308416*q*rp^5 + 7796736*q*rp^4 + 2488320*rp^5 := by
  have heq : -1536*q^8 - 13824*q^7*rp + 105984*q^6*rp^2 - 55296*q^6*rp - 815616*q^5*rp^2 - 990720*q^4*rp^3 - 672768*q^4*rp^2 - 4313088*q^3*rp^4 + 4469760*q^3*rp^3 + 10368000*q^2*rp^4 - 8994816*q^2*rp^3 + 3981312*q^2*rp^2 + 5308416*q*rp^5 + 7796736*q*rp^4 + 2488320*rp^5 =
      394752 * u ^ 8 +
      2747904 * u ^ 7 * w +
      123446784 * u ^ 7 +
      8288256 * u ^ 6 * w ^ 2 +
      820388352 * u ^ 6 * w +
      15537953280 * u ^ 6 +
      14129664 * u ^ 5 * w ^ 3 +
      2266730496 * u ^ 5 * w ^ 2 +
      104061376512 * u ^ 5 * w +
      1014434167296 * u ^ 5 +
      14868480 * u ^ 4 * w ^ 4 +
      3383960064 * u ^ 4 * w ^ 3 +
      263614860288 * u ^ 4 * w ^ 2 +
      7526077393920 * u ^ 4 * w +
      38782800367104 * u ^ 4 +
      9871872 * u ^ 3 * w ^ 5 +
      2951351808 * u ^ 3 * w ^ 4 +
      333552215040 * u ^ 3 * w ^ 3 +
      17085138530304 * u ^ 3 * w ^ 2 +
      352723374492672 * u ^ 3 * w +
      1111488617413632 * u ^ 3 +
      4030464 * u ^ 2 * w ^ 6 +
      1504157184 * u ^ 2 * w ^ 5 +
      225617895936 * u ^ 2 * w ^ 4 +
      17081769464832 * u ^ 2 * w ^ 3 +
      661562194415616 * u ^ 2 * w ^ 2 +
      11134181579516928 * u ^ 2 * w +
      33556034269277184 * u ^ 2 +
      923136 * u * w ^ 7 +
      414649344 * u * w ^ 6 +
      77954116608 * u * w ^ 5 +
      7876892696064 * u * w ^ 4 +
      454451953050624 * u * w ^ 3 +
      14482569245672448 * u * w ^ 2 +
      216985604747126784 * u * w +
      814054265958918144 * u +
      90624 * w ^ 8 +
      47672832 * w ^ 7 +
      10796998656 * w ^ 6 +
      1368223223808 * w ^ 5 +
      105288159779328 * w ^ 4 +
      4972710729704448 * w ^ 3 +
      137331128075602944 * w ^ 2 +
      1916754966193852416 * w +
      8601399675536369664 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_C_R1_c3 {q rp u w : ℤ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : q = 74 + u + w) (hrp : rp = q + 1 + u) :
    0 < -1536*q^8 - 13824*q^7*rp + 105984*q^6*rp^2 - 46080*q^6*rp - 778752*q^5*rp^2 - 1175040*q^4*rp^3 - 488448*q^4*rp^2 - 4313088*q^3*rp^4 + 5999616*q^3*rp^3 + 10699776*q^2*rp^4 - 8017920*q^2*rp^3 + 3981312*q^2*rp^2 + 7962624*q*rp^5 + 12939264*q*rp^4 + 8957952*rp^5 := by
  have heq : -1536*q^8 - 13824*q^7*rp + 105984*q^6*rp^2 - 46080*q^6*rp - 778752*q^5*rp^2 - 1175040*q^4*rp^3 - 488448*q^4*rp^2 - 4313088*q^3*rp^4 + 5999616*q^3*rp^3 + 10699776*q^2*rp^4 - 8017920*q^2*rp^3 + 3981312*q^2*rp^2 + 7962624*q*rp^5 + 12939264*q*rp^4 + 8957952*rp^5 =
      394752 * u ^ 8 +
      2747904 * u ^ 7 * w +
      122138112 * u ^ 7 +
      8288256 * u ^ 6 * w ^ 2 +
      813282816 * u ^ 6 * w +
      15113307648 * u ^ 6 +
      14129664 * u ^ 5 * w ^ 3 +
      2250510336 * u ^ 5 * w ^ 2 +
      102027866112 * u ^ 5 * w +
      953314097664 * u ^ 5 +
      14868480 * u ^ 4 * w ^ 4 +
      3363823104 * u ^ 4 * w ^ 3 +
      259691470848 * u ^ 4 * w ^ 2 +
      7277763628032 * u ^ 4 * w +
      33733006118400 * u ^ 4 +
      9871872 * u ^ 3 * w ^ 5 +
      2936698368 * u ^ 3 * w ^ 4 +
      329645054976 * u ^ 3 * w ^ 3 +
      16700950861824 * u ^ 3 * w ^ 2 +
      336300791374848 * u ^ 3 * w +
      856161358943232 * u ^ 3 +
      4030464 * u ^ 2 * w ^ 6 +
      1497917952 * u ^ 2 * w ^ 5 +
      223498206720 * u ^ 2 * w ^ 4 +
      16796992410624 * u ^ 2 * w ^ 3 +
      642705061441536 * u ^ 2 * w ^ 2 +
      10521314858585088 * u ^ 2 * w +
      25784385035068416 * u ^ 2 +
      923136 * u * w ^ 7 +
      413211648 * u * w ^ 6 +
      77359684608 * u * w ^ 5 +
      7775325261312 * u * w ^ 4 +
      445287951252480 * u * w ^ 3 +
      14023153757334528 * u * w ^ 2 +
      204891445696542720 * u * w +
      684062315673931776 * u +
      90624 * w ^ 8 +
      47534592 * w ^ 7 +
      10729620480 * w ^ 6 +
      1354235990016 * w ^ 5 +
      103686779822592 * w ^ 4 +
      4863665282331648 * w ^ 3 +
      132923097396655104 * w ^ 2 +
      1819064537775685632 * w +
      7689129756455460864 := by
    rw [hrp, hq]; ring
  rw [heq]; positivity

private theorem w70_B1_R2_g0 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (_h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 ≤ 62208*q^6*rp + 290304*q^5*rp^2 + 449280*q^4*rp^3 + 663552*q^4*rp^2 + 6967296*q^3*rp^3 + 54743040*q^2*rp^4 + 210567168*q^2*rp^3 - 61046784*q*rp^4 + 382205952*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 61046784 * (q * rp ^ 4) ≤ 3680 * (q ^ 4 * rp ^ 3) := by
    have hbase : 16590 * (q * rp ^ 4) ≤ 1 * (q ^ 4 * rp ^ 3) := by
      calc 16590 * (q * rp ^ 4)
        _ ≤ 158 * (q ^ 3 * rp ^ 3) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 1 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 16590 * (q * rp ^ 4) = (158 : ℤ) * q ^ 1 * rp ^ 3 * (105 * rp) := by ring
            have hr : 158 * (q ^ 3 * rp ^ 3) = (158 : ℤ) * q ^ 1 * rp ^ 3 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 4 * rp ^ 3) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 3 * rp ^ 3) = (1 : ℤ) * q ^ 3 * rp ^ 3 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 3 * rp ^ 3 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 4 * rp ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 61046784)
    have hslack : 61046784 * (q ^ 4 * rp ^ 3) ≤ 61051200 * (q ^ 4 * rp ^ 3) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 16590 * (61046784 * (q * rp ^ 4)) ≤ 16590 * (3680 * (q ^ 4 * rp ^ 3)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 16590)
  have heq : 62208*q^6*rp + 290304*q^5*rp^2 + 449280*q^4*rp^3 + 663552*q^4*rp^2 + 6967296*q^3*rp^3 + 54743040*q^2*rp^4 + 210567168*q^2*rp^3 - 61046784*q*rp^4 + 382205952*rp^5 =
      445600 * (q ^ 4 * rp ^ 3) + 62208 * (q ^ 6 * rp) + 290304 * (q ^ 5 * rp ^ 2) + 663552 * (q ^ 4 * rp ^ 2) + 6967296 * (q ^ 3 * rp ^ 3) + 54743040 * (q ^ 2 * rp ^ 4) + 210567168 * (q ^ 2 * rp ^ 3) + 382205952 * (rp ^ 5) + (3680 * (q ^ 4 * rp ^ 3) - 61046784 * (q * rp ^ 4)) := by ring
  rw [heq]
  have hpos : 0 ≤ 445600 * (q ^ 4 * rp ^ 3) + 62208 * (q ^ 6 * rp) + 290304 * (q ^ 5 * rp ^ 2) + 663552 * (q ^ 4 * rp ^ 2) + 6967296 * (q ^ 3 * rp ^ 3) + 54743040 * (q ^ 2 * rp ^ 4) + 210567168 * (q ^ 2 * rp ^ 3) + 382205952 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0]

private theorem w70_B1_R2_g1 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (_h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 ≤ 41472*q^6*rp + 193536*q^5*rp^2 + 299520*q^4*rp^3 + 110592*q^4*rp^2 + 4866048*q^3*rp^3 + 36163584*q^2*rp^4 + 137723904*q^2*rp^3 - 59277312*q*rp^4 + 334430208*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 59277312 * (q * rp ^ 4) ≤ 3574 * (q ^ 4 * rp ^ 3) := by
    have hbase : 16590 * (q * rp ^ 4) ≤ 1 * (q ^ 4 * rp ^ 3) := by
      calc 16590 * (q * rp ^ 4)
        _ ≤ 158 * (q ^ 3 * rp ^ 3) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 1 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 16590 * (q * rp ^ 4) = (158 : ℤ) * q ^ 1 * rp ^ 3 * (105 * rp) := by ring
            have hr : 158 * (q ^ 3 * rp ^ 3) = (158 : ℤ) * q ^ 1 * rp ^ 3 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 4 * rp ^ 3) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 3 * rp ^ 3) = (1 : ℤ) * q ^ 3 * rp ^ 3 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 3 * rp ^ 3 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 4 * rp ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 59277312)
    have hslack : 59277312 * (q ^ 4 * rp ^ 3) ≤ 59292660 * (q ^ 4 * rp ^ 3) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 16590 * (59277312 * (q * rp ^ 4)) ≤ 16590 * (3574 * (q ^ 4 * rp ^ 3)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 16590)
  have heq : 41472*q^6*rp + 193536*q^5*rp^2 + 299520*q^4*rp^3 + 110592*q^4*rp^2 + 4866048*q^3*rp^3 + 36163584*q^2*rp^4 + 137723904*q^2*rp^3 - 59277312*q*rp^4 + 334430208*rp^5 =
      295946 * (q ^ 4 * rp ^ 3) + 41472 * (q ^ 6 * rp) + 193536 * (q ^ 5 * rp ^ 2) + 110592 * (q ^ 4 * rp ^ 2) + 4866048 * (q ^ 3 * rp ^ 3) + 36163584 * (q ^ 2 * rp ^ 4) + 137723904 * (q ^ 2 * rp ^ 3) + 334430208 * (rp ^ 5) + (3574 * (q ^ 4 * rp ^ 3) - 59277312 * (q * rp ^ 4)) := by ring
  rw [heq]
  have hpos : 0 ≤ 295946 * (q ^ 4 * rp ^ 3) + 41472 * (q ^ 6 * rp) + 193536 * (q ^ 5 * rp ^ 2) + 110592 * (q ^ 4 * rp ^ 2) + 4866048 * (q ^ 3 * rp ^ 3) + 36163584 * (q ^ 2 * rp ^ 4) + 137723904 * (q ^ 2 * rp ^ 3) + 334430208 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0]

private theorem w70_B1_R2_g2 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (_h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 ≤ 20736*q^6*rp + 96768*q^5*rp^2 + 149760*q^4*rp^3 - 110592*q^4*rp^2 + 2543616*q^3*rp^3 + 17915904*q^2*rp^4 + 69304320*q^2*rp^3 - 49545216*q*rp^4 + 222953472*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 110592 * (q ^ 4 * rp ^ 2) ≤ 467 * (q ^ 4 * rp ^ 3) := by
    have hbase : 474 * (q ^ 4 * rp ^ 2) ≤ 2 * (q ^ 4 * rp ^ 3) := by
      calc 474 * (q ^ 4 * rp ^ 2)
        _ ≤ 316 * (q ^ 3 * rp ^ 3) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 4 * rp ^ 2) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (3 * q) := by ring
            have hr : 316 * (q ^ 3 * rp ^ 3) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 4 * rp ^ 3) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 3 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 3 * rp ^ 3) = (2 : ℤ) * q ^ 3 * rp ^ 3 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 4 * rp ^ 3) = (2 : ℤ) * q ^ 3 * rp ^ 3 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 4 * rp ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 110592)
    have hslack : 221184 * (q ^ 4 * rp ^ 3) ≤ 221358 * (q ^ 4 * rp ^ 3) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (110592 * (q ^ 4 * rp ^ 2)) ≤ 474 * (467 * (q ^ 4 * rp ^ 3)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn1 : 49545216 * (q * rp ^ 4) ≤ 2987 * (q ^ 4 * rp ^ 3) := by
    have hbase : 16590 * (q * rp ^ 4) ≤ 1 * (q ^ 4 * rp ^ 3) := by
      calc 16590 * (q * rp ^ 4)
        _ ≤ 158 * (q ^ 3 * rp ^ 3) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 1 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 16590 * (q * rp ^ 4) = (158 : ℤ) * q ^ 1 * rp ^ 3 * (105 * rp) := by ring
            have hr : 158 * (q ^ 3 * rp ^ 3) = (158 : ℤ) * q ^ 1 * rp ^ 3 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 4 * rp ^ 3) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 3 * rp ^ 3) = (1 : ℤ) * q ^ 3 * rp ^ 3 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 3 * rp ^ 3 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 4 * rp ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 49545216)
    have hslack : 49545216 * (q ^ 4 * rp ^ 3) ≤ 49554330 * (q ^ 4 * rp ^ 3) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 16590 * (49545216 * (q * rp ^ 4)) ≤ 16590 * (2987 * (q ^ 4 * rp ^ 3)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 16590)
  have heq : 20736*q^6*rp + 96768*q^5*rp^2 + 149760*q^4*rp^3 - 110592*q^4*rp^2 + 2543616*q^3*rp^3 + 17915904*q^2*rp^4 + 69304320*q^2*rp^3 - 49545216*q*rp^4 + 222953472*rp^5 =
      146306 * (q ^ 4 * rp ^ 3) + 20736 * (q ^ 6 * rp) + 96768 * (q ^ 5 * rp ^ 2) + 2543616 * (q ^ 3 * rp ^ 3) + 17915904 * (q ^ 2 * rp ^ 4) + 69304320 * (q ^ 2 * rp ^ 3) + 222953472 * (rp ^ 5) + (467 * (q ^ 4 * rp ^ 3) - 110592 * (q ^ 4 * rp ^ 2)) + (2987 * (q ^ 4 * rp ^ 3) - 49545216 * (q * rp ^ 4)) := by ring
  rw [heq]
  have hpos : 0 ≤ 146306 * (q ^ 4 * rp ^ 3) + 20736 * (q ^ 6 * rp) + 96768 * (q ^ 5 * rp ^ 2) + 2543616 * (q ^ 3 * rp ^ 3) + 17915904 * (q ^ 2 * rp ^ 4) + 69304320 * (q ^ 2 * rp ^ 3) + 222953472 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0, hn1]

private theorem w70_B1_R2_h0 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -23280*q^8 - 208224*q^7*rp + 551952*q^6*rp^2 - 379008*q^6*rp + 5097600*q^5*rp^2 - 6835968*q^4*rp^3 - 29399040*q^4*rp^2 - 21233664*q^3*rp^4 + 21454848*q^3*rp^3 - 65028096*q^2*rp^4 - 417595392*q^2*rp^3 + 63700992*q^2*rp^2 + 61046784*q*rp^4 - 382205952*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 23280 * (q ^ 8) ≤ 10347 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 23280)
    have hslack : 93120 * (q ^ 6 * rp ^ 2) ≤ 93123 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (23280 * (q ^ 8)) ≤ 9 * (10347 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 208224 * (q ^ 7 * rp) ≤ 138816 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 208224)
    have hslack : 416448 * (q ^ 6 * rp ^ 2) ≤ 416448 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (208224 * (q ^ 7 * rp)) ≤ 3 * (138816 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 379008 * (q ^ 6 * rp) ≤ 1600 * (q ^ 6 * rp ^ 2) := by
    have hbase : 474 * (q ^ 6 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 474 * (q ^ 6 * rp)
        _ ≤ 316 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 5 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 6 * rp) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (3 * q) := by ring
            have hr : 316 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 5 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 379008)
    have hslack : 758016 * (q ^ 6 * rp ^ 2) ≤ 758400 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (379008 * (q ^ 6 * rp)) ≤ 474 * (1600 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn3 : 6835968 * (q ^ 4 * rp ^ 3) ≤ 65105 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 6835968)
    have hslack : 6835968 * (q ^ 6 * rp ^ 2) ≤ 6836025 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (6835968 * (q ^ 4 * rp ^ 3)) ≤ 105 * (65105 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn4 : 29399040 * (q ^ 4 * rp ^ 2) ≤ 1178 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 29399040)
    have hslack : 29399040 * (q ^ 6 * rp ^ 2) ≤ 29407592 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (29399040 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (1178 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn5 : 21233664 * (q ^ 3 * rp ^ 4) ≤ 303339 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 21233664)
    have hslack : 21233664 * (q ^ 6 * rp ^ 2) ≤ 21233730 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (21233664 * (q ^ 3 * rp ^ 4)) ≤ 70 * (303339 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn6 : 65028096 * (q ^ 2 * rp ^ 4) ≤ 5880 * (q ^ 6 * rp ^ 2) := by
    have hbase : 11060 * (q ^ 2 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 11060 * (q ^ 2 * rp ^ 4)
        _ ≤ 158 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 11060 * (q ^ 2 * rp ^ 4) = (158 : ℤ) * q ^ 2 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 158 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 65028096)
    have hslack : 65028096 * (q ^ 6 * rp ^ 2) ≤ 65032800 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 11060 * (65028096 * (q ^ 2 * rp ^ 4)) ≤ 11060 * (5880 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 11060)
  have hn7 : 417595392 * (q ^ 2 * rp ^ 3) ≤ 160 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 417595392)
    have hslack : 417595392 * (q ^ 6 * rp ^ 2) ≤ 419395200 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (417595392 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (160 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have hn8 : 382205952 * (rp ^ 5) ≤ 330 * (q ^ 6 * rp ^ 2) := by
    have hbase : 1161300 * (rp ^ 5) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 1161300 * (rp ^ 5)
        _ ≤ 16590 * (q ^ 3 * rp ^ 3) := by
            have h1 : 0 ≤ (16590 : ℤ) * q ^ 0 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 1161300 * (rp ^ 5) = (16590 : ℤ) * q ^ 0 * rp ^ 3 * (70 * rp ^ 2) := by ring
            have hr : 16590 * (q ^ 3 * rp ^ 3) = (16590 : ℤ) * q ^ 0 * rp ^ 3 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 158 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 16590 * (q ^ 3 * rp ^ 3) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (105 * rp) := by ring
            have hr : 158 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 382205952)
    have hslack : 382205952 * (q ^ 6 * rp ^ 2) ≤ 383229000 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 1161300 * (382205952 * (rp ^ 5)) ≤ 1161300 * (330 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 1161300)
  have heq : -23280*q^8 - 208224*q^7*rp + 551952*q^6*rp^2 - 379008*q^6*rp + 5097600*q^5*rp^2 - 6835968*q^4*rp^3 - 29399040*q^4*rp^2 - 21233664*q^3*rp^4 + 21454848*q^3*rp^3 - 65028096*q^2*rp^4 - 417595392*q^2*rp^3 + 63700992*q^2*rp^2 + 61046784*q*rp^4 - 382205952*rp^5 =
      25197 * (q ^ 6 * rp ^ 2) + 5097600 * (q ^ 5 * rp ^ 2) + 21454848 * (q ^ 3 * rp ^ 3) + 63700992 * (q ^ 2 * rp ^ 2) + 61046784 * (q * rp ^ 4) + (10347 * (q ^ 6 * rp ^ 2) - 23280 * (q ^ 8)) + (138816 * (q ^ 6 * rp ^ 2) - 208224 * (q ^ 7 * rp)) + (1600 * (q ^ 6 * rp ^ 2) - 379008 * (q ^ 6 * rp)) + (65105 * (q ^ 6 * rp ^ 2) - 6835968 * (q ^ 4 * rp ^ 3)) + (1178 * (q ^ 6 * rp ^ 2) - 29399040 * (q ^ 4 * rp ^ 2)) + (303339 * (q ^ 6 * rp ^ 2) - 21233664 * (q ^ 3 * rp ^ 4)) + (5880 * (q ^ 6 * rp ^ 2) - 65028096 * (q ^ 2 * rp ^ 4)) + (160 * (q ^ 6 * rp ^ 2) - 417595392 * (q ^ 2 * rp ^ 3)) + (330 * (q ^ 6 * rp ^ 2) - 382205952 * (rp ^ 5)) := by ring
  rw [heq]
  have hpos : 0 < 25197 * (q ^ 6 * rp ^ 2) + 5097600 * (q ^ 5 * rp ^ 2) + 21454848 * (q ^ 3 * rp ^ 3) + 63700992 * (q ^ 2 * rp ^ 2) + 61046784 * (q * rp ^ 4) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]

private theorem w70_B1_R2_h1 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -23280*q^8 - 208224*q^7*rp + 551952*q^6*rp^2 - 231552*q^6*rp + 5687424*q^5*rp^2 - 7425792*q^4*rp^3 - 27924480*q^4*rp^2 - 21233664*q^3*rp^4 + 12607488*q^3*rp^3 - 54411264*q^2*rp^4 - 332808192*q^2*rp^3 + 63700992*q^2*rp^2 + 10616832*q*rp^5 + 99090432*q*rp^4 - 301252608*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 23280 * (q ^ 8) ≤ 10347 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 23280)
    have hslack : 93120 * (q ^ 6 * rp ^ 2) ≤ 93123 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (23280 * (q ^ 8)) ≤ 9 * (10347 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 208224 * (q ^ 7 * rp) ≤ 138816 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 208224)
    have hslack : 416448 * (q ^ 6 * rp ^ 2) ≤ 416448 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (208224 * (q ^ 7 * rp)) ≤ 3 * (138816 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 231552 * (q ^ 6 * rp) ≤ 978 * (q ^ 6 * rp ^ 2) := by
    have hbase : 474 * (q ^ 6 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 474 * (q ^ 6 * rp)
        _ ≤ 316 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 5 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 6 * rp) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (3 * q) := by ring
            have hr : 316 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 5 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 231552)
    have hslack : 463104 * (q ^ 6 * rp ^ 2) ≤ 463572 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (231552 * (q ^ 6 * rp)) ≤ 474 * (978 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn3 : 7425792 * (q ^ 4 * rp ^ 3) ≤ 70722 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 7425792)
    have hslack : 7425792 * (q ^ 6 * rp ^ 2) ≤ 7425810 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (7425792 * (q ^ 4 * rp ^ 3)) ≤ 105 * (70722 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn4 : 27924480 * (q ^ 4 * rp ^ 2) ≤ 1119 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 27924480)
    have hslack : 27924480 * (q ^ 6 * rp ^ 2) ≤ 27934716 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (27924480 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (1119 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn5 : 21233664 * (q ^ 3 * rp ^ 4) ≤ 303339 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 21233664)
    have hslack : 21233664 * (q ^ 6 * rp ^ 2) ≤ 21233730 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (21233664 * (q ^ 3 * rp ^ 4)) ≤ 70 * (303339 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn6 : 54411264 * (q ^ 2 * rp ^ 4) ≤ 4920 * (q ^ 6 * rp ^ 2) := by
    have hbase : 11060 * (q ^ 2 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 11060 * (q ^ 2 * rp ^ 4)
        _ ≤ 158 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 11060 * (q ^ 2 * rp ^ 4) = (158 : ℤ) * q ^ 2 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 158 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 54411264)
    have hslack : 54411264 * (q ^ 6 * rp ^ 2) ≤ 54415200 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 11060 * (54411264 * (q ^ 2 * rp ^ 4)) ≤ 11060 * (4920 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 11060)
  have hn7 : 332808192 * (q ^ 2 * rp ^ 3) ≤ 127 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 332808192)
    have hslack : 332808192 * (q ^ 6 * rp ^ 2) ≤ 332894940 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (332808192 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (127 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have hn8 : 301252608 * (rp ^ 5) ≤ 260 * (q ^ 6 * rp ^ 2) := by
    have hbase : 1161300 * (rp ^ 5) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 1161300 * (rp ^ 5)
        _ ≤ 16590 * (q ^ 3 * rp ^ 3) := by
            have h1 : 0 ≤ (16590 : ℤ) * q ^ 0 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 1161300 * (rp ^ 5) = (16590 : ℤ) * q ^ 0 * rp ^ 3 * (70 * rp ^ 2) := by ring
            have hr : 16590 * (q ^ 3 * rp ^ 3) = (16590 : ℤ) * q ^ 0 * rp ^ 3 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 158 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 16590 * (q ^ 3 * rp ^ 3) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (105 * rp) := by ring
            have hr : 158 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 301252608)
    have hslack : 301252608 * (q ^ 6 * rp ^ 2) ≤ 301938000 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 1161300 * (301252608 * (rp ^ 5)) ≤ 1161300 * (260 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 1161300)
  have heq : -23280*q^8 - 208224*q^7*rp + 551952*q^6*rp^2 - 231552*q^6*rp + 5687424*q^5*rp^2 - 7425792*q^4*rp^3 - 27924480*q^4*rp^2 - 21233664*q^3*rp^4 + 12607488*q^3*rp^3 - 54411264*q^2*rp^4 - 332808192*q^2*rp^3 + 63700992*q^2*rp^2 + 10616832*q*rp^5 + 99090432*q*rp^4 - 301252608*rp^5 =
      21324 * (q ^ 6 * rp ^ 2) + 5687424 * (q ^ 5 * rp ^ 2) + 12607488 * (q ^ 3 * rp ^ 3) + 63700992 * (q ^ 2 * rp ^ 2) + 10616832 * (q * rp ^ 5) + 99090432 * (q * rp ^ 4) + (10347 * (q ^ 6 * rp ^ 2) - 23280 * (q ^ 8)) + (138816 * (q ^ 6 * rp ^ 2) - 208224 * (q ^ 7 * rp)) + (978 * (q ^ 6 * rp ^ 2) - 231552 * (q ^ 6 * rp)) + (70722 * (q ^ 6 * rp ^ 2) - 7425792 * (q ^ 4 * rp ^ 3)) + (1119 * (q ^ 6 * rp ^ 2) - 27924480 * (q ^ 4 * rp ^ 2)) + (303339 * (q ^ 6 * rp ^ 2) - 21233664 * (q ^ 3 * rp ^ 4)) + (4920 * (q ^ 6 * rp ^ 2) - 54411264 * (q ^ 2 * rp ^ 4)) + (127 * (q ^ 6 * rp ^ 2) - 332808192 * (q ^ 2 * rp ^ 3)) + (260 * (q ^ 6 * rp ^ 2) - 301252608 * (rp ^ 5)) := by ring
  rw [heq]
  have hpos : 0 < 21324 * (q ^ 6 * rp ^ 2) + 5687424 * (q ^ 5 * rp ^ 2) + 12607488 * (q ^ 3 * rp ^ 3) + 63700992 * (q ^ 2 * rp ^ 2) + 10616832 * (q * rp ^ 5) + 99090432 * (q * rp ^ 4) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]

private theorem w70_B1_R2_h2 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -23280*q^8 - 208224*q^7*rp + 551952*q^6*rp^2 - 84096*q^6*rp + 6277248*q^5*rp^2 - 8015616*q^4*rp^3 - 27334656*q^4*rp^2 - 21233664*q^3*rp^4 + 4644864*q^3*rp^3 - 49102848*q^2*rp^4 - 252444672*q^2*rp^3 + 63700992*q^2*rp^2 + 21233664*q*rp^5 + 129171456*q*rp^4 - 156598272*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 23280 * (q ^ 8) ≤ 10347 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 23280)
    have hslack : 93120 * (q ^ 6 * rp ^ 2) ≤ 93123 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (23280 * (q ^ 8)) ≤ 9 * (10347 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 208224 * (q ^ 7 * rp) ≤ 138816 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 208224)
    have hslack : 416448 * (q ^ 6 * rp ^ 2) ≤ 416448 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (208224 * (q ^ 7 * rp)) ≤ 3 * (138816 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 84096 * (q ^ 6 * rp) ≤ 355 * (q ^ 6 * rp ^ 2) := by
    have hbase : 474 * (q ^ 6 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 474 * (q ^ 6 * rp)
        _ ≤ 316 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 5 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 6 * rp) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (3 * q) := by ring
            have hr : 316 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 5 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 84096)
    have hslack : 168192 * (q ^ 6 * rp ^ 2) ≤ 168270 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (84096 * (q ^ 6 * rp)) ≤ 474 * (355 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn3 : 8015616 * (q ^ 4 * rp ^ 3) ≤ 76340 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 8015616)
    have hslack : 8015616 * (q ^ 6 * rp ^ 2) ≤ 8015700 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (8015616 * (q ^ 4 * rp ^ 3)) ≤ 105 * (76340 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn4 : 27334656 * (q ^ 4 * rp ^ 2) ≤ 1095 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 27334656)
    have hslack : 27334656 * (q ^ 6 * rp ^ 2) ≤ 27335580 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (27334656 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (1095 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn5 : 21233664 * (q ^ 3 * rp ^ 4) ≤ 303339 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 21233664)
    have hslack : 21233664 * (q ^ 6 * rp ^ 2) ≤ 21233730 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (21233664 * (q ^ 3 * rp ^ 4)) ≤ 70 * (303339 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn6 : 49102848 * (q ^ 2 * rp ^ 4) ≤ 4440 * (q ^ 6 * rp ^ 2) := by
    have hbase : 11060 * (q ^ 2 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 11060 * (q ^ 2 * rp ^ 4)
        _ ≤ 158 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 11060 * (q ^ 2 * rp ^ 4) = (158 : ℤ) * q ^ 2 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 158 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 49102848)
    have hslack : 49102848 * (q ^ 6 * rp ^ 2) ≤ 49106400 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 11060 * (49102848 * (q ^ 2 * rp ^ 4)) ≤ 11060 * (4440 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 11060)
  have hn7 : 252444672 * (q ^ 2 * rp ^ 3) ≤ 97 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 252444672)
    have hslack : 252444672 * (q ^ 6 * rp ^ 2) ≤ 254258340 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (252444672 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (97 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have hn8 : 156598272 * (rp ^ 5) ≤ 135 * (q ^ 6 * rp ^ 2) := by
    have hbase : 1161300 * (rp ^ 5) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 1161300 * (rp ^ 5)
        _ ≤ 16590 * (q ^ 3 * rp ^ 3) := by
            have h1 : 0 ≤ (16590 : ℤ) * q ^ 0 * rp ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 1161300 * (rp ^ 5) = (16590 : ℤ) * q ^ 0 * rp ^ 3 * (70 * rp ^ 2) := by ring
            have hr : 16590 * (q ^ 3 * rp ^ 3) = (16590 : ℤ) * q ^ 0 * rp ^ 3 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 158 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 16590 * (q ^ 3 * rp ^ 3) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (105 * rp) := by ring
            have hr : 158 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 156598272)
    have hslack : 156598272 * (q ^ 6 * rp ^ 2) ≤ 156775500 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 1161300 * (156598272 * (rp ^ 5)) ≤ 1161300 * (135 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 1161300)
  have heq : -23280*q^8 - 208224*q^7*rp + 551952*q^6*rp^2 - 84096*q^6*rp + 6277248*q^5*rp^2 - 8015616*q^4*rp^3 - 27334656*q^4*rp^2 - 21233664*q^3*rp^4 + 4644864*q^3*rp^3 - 49102848*q^2*rp^4 - 252444672*q^2*rp^3 + 63700992*q^2*rp^2 + 21233664*q*rp^5 + 129171456*q*rp^4 - 156598272*rp^5 =
      16988 * (q ^ 6 * rp ^ 2) + 6277248 * (q ^ 5 * rp ^ 2) + 4644864 * (q ^ 3 * rp ^ 3) + 63700992 * (q ^ 2 * rp ^ 2) + 21233664 * (q * rp ^ 5) + 129171456 * (q * rp ^ 4) + (10347 * (q ^ 6 * rp ^ 2) - 23280 * (q ^ 8)) + (138816 * (q ^ 6 * rp ^ 2) - 208224 * (q ^ 7 * rp)) + (355 * (q ^ 6 * rp ^ 2) - 84096 * (q ^ 6 * rp)) + (76340 * (q ^ 6 * rp ^ 2) - 8015616 * (q ^ 4 * rp ^ 3)) + (1095 * (q ^ 6 * rp ^ 2) - 27334656 * (q ^ 4 * rp ^ 2)) + (303339 * (q ^ 6 * rp ^ 2) - 21233664 * (q ^ 3 * rp ^ 4)) + (4440 * (q ^ 6 * rp ^ 2) - 49102848 * (q ^ 2 * rp ^ 4)) + (97 * (q ^ 6 * rp ^ 2) - 252444672 * (q ^ 2 * rp ^ 3)) + (135 * (q ^ 6 * rp ^ 2) - 156598272 * (rp ^ 5)) := by ring
  rw [heq]
  have hpos : 0 < 16988 * (q ^ 6 * rp ^ 2) + 6277248 * (q ^ 5 * rp ^ 2) + 4644864 * (q ^ 3 * rp ^ 3) + 63700992 * (q ^ 2 * rp ^ 2) + 21233664 * (q * rp ^ 5) + 129171456 * (q * rp ^ 4) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]

private theorem w70_B1_R2_h3 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -23280*q^8 - 208224*q^7*rp + 551952*q^6*rp^2 + 63360*q^6*rp + 6867072*q^5*rp^2 - 8605440*q^4*rp^3 - 27629568*q^4*rp^2 - 21233664*q^3*rp^4 - 2433024*q^3*rp^3 - 49102848*q^2*rp^4 - 171196416*q^2*rp^3 + 63700992*q^2*rp^2 + 31850496*q*rp^5 + 119439360*q*rp^4 + 99532800*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 23280 * (q ^ 8) ≤ 10347 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 23280)
    have hslack : 93120 * (q ^ 6 * rp ^ 2) ≤ 93123 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (23280 * (q ^ 8)) ≤ 9 * (10347 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 208224 * (q ^ 7 * rp) ≤ 138816 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 208224)
    have hslack : 416448 * (q ^ 6 * rp ^ 2) ≤ 416448 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (208224 * (q ^ 7 * rp)) ≤ 3 * (138816 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 8605440 * (q ^ 4 * rp ^ 3) ≤ 81957 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 8605440)
    have hslack : 8605440 * (q ^ 6 * rp ^ 2) ≤ 8605485 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (8605440 * (q ^ 4 * rp ^ 3)) ≤ 105 * (81957 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn3 : 27629568 * (q ^ 4 * rp ^ 2) ≤ 1107 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 27629568)
    have hslack : 27629568 * (q ^ 6 * rp ^ 2) ≤ 27635148 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (27629568 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (1107 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn4 : 21233664 * (q ^ 3 * rp ^ 4) ≤ 303339 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 21233664)
    have hslack : 21233664 * (q ^ 6 * rp ^ 2) ≤ 21233730 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (21233664 * (q ^ 3 * rp ^ 4)) ≤ 70 * (303339 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn5 : 2433024 * (q ^ 3 * rp ^ 3) ≤ 147 * (q ^ 6 * rp ^ 2) := by
    have hbase : 16590 * (q ^ 3 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 16590 * (q ^ 3 * rp ^ 3)
        _ ≤ 158 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 16590 * (q ^ 3 * rp ^ 3) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (105 * rp) := by ring
            have hr : 158 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 2433024)
    have hslack : 2433024 * (q ^ 6 * rp ^ 2) ≤ 2438730 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 16590 * (2433024 * (q ^ 3 * rp ^ 3)) ≤ 16590 * (147 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 16590)
  have hn6 : 49102848 * (q ^ 2 * rp ^ 4) ≤ 4440 * (q ^ 6 * rp ^ 2) := by
    have hbase : 11060 * (q ^ 2 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 11060 * (q ^ 2 * rp ^ 4)
        _ ≤ 158 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 11060 * (q ^ 2 * rp ^ 4) = (158 : ℤ) * q ^ 2 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 158 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 49102848)
    have hslack : 49102848 * (q ^ 6 * rp ^ 2) ≤ 49106400 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 11060 * (49102848 * (q ^ 2 * rp ^ 4)) ≤ 11060 * (4440 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 11060)
  have hn7 : 171196416 * (q ^ 2 * rp ^ 3) ≤ 66 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 171196416)
    have hslack : 171196416 * (q ^ 6 * rp ^ 2) ≤ 173000520 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (171196416 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (66 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have heq : -23280*q^8 - 208224*q^7*rp + 551952*q^6*rp^2 + 63360*q^6*rp + 6867072*q^5*rp^2 - 8605440*q^4*rp^3 - 27629568*q^4*rp^2 - 21233664*q^3*rp^4 - 2433024*q^3*rp^3 - 49102848*q^2*rp^4 - 171196416*q^2*rp^3 + 63700992*q^2*rp^2 + 31850496*q*rp^5 + 119439360*q*rp^4 + 99532800*rp^5 =
      11733 * (q ^ 6 * rp ^ 2) + 63360 * (q ^ 6 * rp) + 6867072 * (q ^ 5 * rp ^ 2) + 63700992 * (q ^ 2 * rp ^ 2) + 31850496 * (q * rp ^ 5) + 119439360 * (q * rp ^ 4) + 99532800 * (rp ^ 5) + (10347 * (q ^ 6 * rp ^ 2) - 23280 * (q ^ 8)) + (138816 * (q ^ 6 * rp ^ 2) - 208224 * (q ^ 7 * rp)) + (81957 * (q ^ 6 * rp ^ 2) - 8605440 * (q ^ 4 * rp ^ 3)) + (1107 * (q ^ 6 * rp ^ 2) - 27629568 * (q ^ 4 * rp ^ 2)) + (303339 * (q ^ 6 * rp ^ 2) - 21233664 * (q ^ 3 * rp ^ 4)) + (147 * (q ^ 6 * rp ^ 2) - 2433024 * (q ^ 3 * rp ^ 3)) + (4440 * (q ^ 6 * rp ^ 2) - 49102848 * (q ^ 2 * rp ^ 4)) + (66 * (q ^ 6 * rp ^ 2) - 171196416 * (q ^ 2 * rp ^ 3)) := by ring
  rw [heq]
  have hpos : 0 < 11733 * (q ^ 6 * rp ^ 2) + 63360 * (q ^ 6 * rp) + 6867072 * (q ^ 5 * rp ^ 2) + 63700992 * (q ^ 2 * rp ^ 2) + 31850496 * (q * rp ^ 5) + 119439360 * (q * rp ^ 4) + 99532800 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]

private theorem w70_B2_R2_c0 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -24576*q^8 - 221184*q^7*rp + 599040*q^6*rp^2 - 368640*q^6*rp + 5087232*q^5*rp^2 - 10616832*q^4*rp^3 - 42393600*q^4*rp^2 - 21233664*q^3*rp^4 + 28753920*q^3*rp^3 + 7299072*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 24576 * (q ^ 8) ≤ 10923 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 24576)
    have hslack : 98304 * (q ^ 6 * rp ^ 2) ≤ 98307 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (24576 * (q ^ 8)) ≤ 9 * (10923 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 221184 * (q ^ 7 * rp) ≤ 147456 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442368 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (221184 * (q ^ 7 * rp)) ≤ 3 * (147456 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 368640 * (q ^ 6 * rp) ≤ 1556 * (q ^ 6 * rp ^ 2) := by
    have hbase : 474 * (q ^ 6 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 474 * (q ^ 6 * rp)
        _ ≤ 316 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 5 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 6 * rp) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (3 * q) := by ring
            have hr : 316 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 5 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 368640)
    have hslack : 737280 * (q ^ 6 * rp ^ 2) ≤ 737544 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (368640 * (q ^ 6 * rp)) ≤ 474 * (1556 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn3 : 10616832 * (q ^ 4 * rp ^ 3) ≤ 101113 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 10616832)
    have hslack : 10616832 * (q ^ 6 * rp ^ 2) ≤ 10616865 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (10616832 * (q ^ 4 * rp ^ 3)) ≤ 105 * (101113 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn4 : 42393600 * (q ^ 4 * rp ^ 2) ≤ 1699 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 42393600)
    have hslack : 42393600 * (q ^ 6 * rp ^ 2) ≤ 42413836 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (42393600 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (1699 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn5 : 21233664 * (q ^ 3 * rp ^ 4) ≤ 303339 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 21233664)
    have hslack : 21233664 * (q ^ 6 * rp ^ 2) ≤ 21233730 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (21233664 * (q ^ 3 * rp ^ 4)) ≤ 70 * (303339 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn6 : 207028224 * (q ^ 2 * rp ^ 3) ≤ 79 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 207028224)
    have hslack : 207028224 * (q ^ 6 * rp ^ 2) ≤ 207076380 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (207028224 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (79 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have heq : -24576*q^8 - 221184*q^7*rp + 599040*q^6*rp^2 - 368640*q^6*rp + 5087232*q^5*rp^2 - 10616832*q^4*rp^3 - 42393600*q^4*rp^2 - 21233664*q^3*rp^4 + 28753920*q^3*rp^3 + 7299072*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2 =
      32875 * (q ^ 6 * rp ^ 2) + 5087232 * (q ^ 5 * rp ^ 2) + 28753920 * (q ^ 3 * rp ^ 3) + 7299072 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + (10923 * (q ^ 6 * rp ^ 2) - 24576 * (q ^ 8)) + (147456 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 7 * rp)) + (1556 * (q ^ 6 * rp ^ 2) - 368640 * (q ^ 6 * rp)) + (101113 * (q ^ 6 * rp ^ 2) - 10616832 * (q ^ 4 * rp ^ 3)) + (1699 * (q ^ 6 * rp ^ 2) - 42393600 * (q ^ 4 * rp ^ 2)) + (303339 * (q ^ 6 * rp ^ 2) - 21233664 * (q ^ 3 * rp ^ 4)) + (79 * (q ^ 6 * rp ^ 2) - 207028224 * (q ^ 2 * rp ^ 3)) := by ring
  rw [heq]
  have hpos : 0 < 32875 * (q ^ 6 * rp ^ 2) + 5087232 * (q ^ 5 * rp ^ 2) + 28753920 * (q ^ 3 * rp ^ 3) + 7299072 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6]

private theorem w70_B2_R2_c1 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -24576*q^8 - 221184*q^7*rp + 599040*q^6*rp^2 - 221184*q^6*rp + 5677056*q^5*rp^2 - 11372544*q^4*rp^3 - 40919040*q^4*rp^2 - 21233664*q^3*rp^4 + 19906560*q^3*rp^3 + 17915904*q^2*rp^4 - 122241024*q^2*rp^3 + 63700992*q^2*rp^2 + 10616832*q*rp^5 + 38043648*q*rp^4 + 80953344*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 24576 * (q ^ 8) ≤ 10923 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 24576)
    have hslack : 98304 * (q ^ 6 * rp ^ 2) ≤ 98307 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (24576 * (q ^ 8)) ≤ 9 * (10923 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 221184 * (q ^ 7 * rp) ≤ 147456 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442368 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (221184 * (q ^ 7 * rp)) ≤ 3 * (147456 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 221184 * (q ^ 6 * rp) ≤ 934 * (q ^ 6 * rp ^ 2) := by
    have hbase : 474 * (q ^ 6 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 474 * (q ^ 6 * rp)
        _ ≤ 316 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 5 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 6 * rp) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (3 * q) := by ring
            have hr : 316 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 5 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442716 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (221184 * (q ^ 6 * rp)) ≤ 474 * (934 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn3 : 11372544 * (q ^ 4 * rp ^ 3) ≤ 108310 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 11372544)
    have hslack : 11372544 * (q ^ 6 * rp ^ 2) ≤ 11372550 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (11372544 * (q ^ 4 * rp ^ 3)) ≤ 105 * (108310 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn4 : 40919040 * (q ^ 4 * rp ^ 2) ≤ 1640 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 40919040)
    have hslack : 40919040 * (q ^ 6 * rp ^ 2) ≤ 40940960 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (40919040 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (1640 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn5 : 21233664 * (q ^ 3 * rp ^ 4) ≤ 303339 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 21233664)
    have hslack : 21233664 * (q ^ 6 * rp ^ 2) ≤ 21233730 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (21233664 * (q ^ 3 * rp ^ 4)) ≤ 70 * (303339 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn6 : 122241024 * (q ^ 2 * rp ^ 3) ≤ 47 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 122241024)
    have hslack : 122241024 * (q ^ 6 * rp ^ 2) ≤ 123197340 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (122241024 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (47 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have heq : -24576*q^8 - 221184*q^7*rp + 599040*q^6*rp^2 - 221184*q^6*rp + 5677056*q^5*rp^2 - 11372544*q^4*rp^3 - 40919040*q^4*rp^2 - 21233664*q^3*rp^4 + 19906560*q^3*rp^3 + 17915904*q^2*rp^4 - 122241024*q^2*rp^3 + 63700992*q^2*rp^2 + 10616832*q*rp^5 + 38043648*q*rp^4 + 80953344*rp^5 =
      26391 * (q ^ 6 * rp ^ 2) + 5677056 * (q ^ 5 * rp ^ 2) + 19906560 * (q ^ 3 * rp ^ 3) + 17915904 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 10616832 * (q * rp ^ 5) + 38043648 * (q * rp ^ 4) + 80953344 * (rp ^ 5) + (10923 * (q ^ 6 * rp ^ 2) - 24576 * (q ^ 8)) + (147456 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 7 * rp)) + (934 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 6 * rp)) + (108310 * (q ^ 6 * rp ^ 2) - 11372544 * (q ^ 4 * rp ^ 3)) + (1640 * (q ^ 6 * rp ^ 2) - 40919040 * (q ^ 4 * rp ^ 2)) + (303339 * (q ^ 6 * rp ^ 2) - 21233664 * (q ^ 3 * rp ^ 4)) + (47 * (q ^ 6 * rp ^ 2) - 122241024 * (q ^ 2 * rp ^ 3)) := by ring
  rw [heq]
  have hpos : 0 < 26391 * (q ^ 6 * rp ^ 2) + 5677056 * (q ^ 5 * rp ^ 2) + 19906560 * (q ^ 3 * rp ^ 3) + 17915904 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 10616832 * (q * rp ^ 5) + 38043648 * (q * rp ^ 4) + 80953344 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6]

private theorem w70_B2_R2_c2 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -24576*q^8 - 221184*q^7*rp + 599040*q^6*rp^2 - 73728*q^6*rp + 6266880*q^5*rp^2 - 12128256*q^4*rp^3 - 40329216*q^4*rp^2 - 21233664*q^3*rp^4 + 11943936*q^3*rp^3 + 23224320*q^2*rp^4 - 41877504*q^2*rp^3 + 63700992*q^2*rp^2 + 21233664*q*rp^5 + 68124672*q*rp^4 + 225607680*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 24576 * (q ^ 8) ≤ 10923 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 24576)
    have hslack : 98304 * (q ^ 6 * rp ^ 2) ≤ 98307 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (24576 * (q ^ 8)) ≤ 9 * (10923 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 221184 * (q ^ 7 * rp) ≤ 147456 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442368 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (221184 * (q ^ 7 * rp)) ≤ 3 * (147456 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 73728 * (q ^ 6 * rp) ≤ 312 * (q ^ 6 * rp ^ 2) := by
    have hbase : 474 * (q ^ 6 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 474 * (q ^ 6 * rp)
        _ ≤ 316 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 5 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 6 * rp) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (3 * q) := by ring
            have hr : 316 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 5 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 73728)
    have hslack : 147456 * (q ^ 6 * rp ^ 2) ≤ 147888 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (73728 * (q ^ 6 * rp)) ≤ 474 * (312 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn3 : 12128256 * (q ^ 4 * rp ^ 3) ≤ 115508 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 12128256)
    have hslack : 12128256 * (q ^ 6 * rp ^ 2) ≤ 12128340 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (12128256 * (q ^ 4 * rp ^ 3)) ≤ 105 * (115508 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn4 : 40329216 * (q ^ 4 * rp ^ 2) ≤ 1616 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 40329216)
    have hslack : 40329216 * (q ^ 6 * rp ^ 2) ≤ 40341824 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (40329216 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (1616 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn5 : 21233664 * (q ^ 3 * rp ^ 4) ≤ 303339 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 21233664)
    have hslack : 21233664 * (q ^ 6 * rp ^ 2) ≤ 21233730 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (21233664 * (q ^ 3 * rp ^ 4)) ≤ 70 * (303339 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn6 : 41877504 * (q ^ 2 * rp ^ 3) ≤ 16 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 41877504)
    have hslack : 41877504 * (q ^ 6 * rp ^ 2) ≤ 41939520 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (41877504 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (16 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have heq : -24576*q^8 - 221184*q^7*rp + 599040*q^6*rp^2 - 73728*q^6*rp + 6266880*q^5*rp^2 - 12128256*q^4*rp^3 - 40329216*q^4*rp^2 - 21233664*q^3*rp^4 + 11943936*q^3*rp^3 + 23224320*q^2*rp^4 - 41877504*q^2*rp^3 + 63700992*q^2*rp^2 + 21233664*q*rp^5 + 68124672*q*rp^4 + 225607680*rp^5 =
      19870 * (q ^ 6 * rp ^ 2) + 6266880 * (q ^ 5 * rp ^ 2) + 11943936 * (q ^ 3 * rp ^ 3) + 23224320 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 21233664 * (q * rp ^ 5) + 68124672 * (q * rp ^ 4) + 225607680 * (rp ^ 5) + (10923 * (q ^ 6 * rp ^ 2) - 24576 * (q ^ 8)) + (147456 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 7 * rp)) + (312 * (q ^ 6 * rp ^ 2) - 73728 * (q ^ 6 * rp)) + (115508 * (q ^ 6 * rp ^ 2) - 12128256 * (q ^ 4 * rp ^ 3)) + (1616 * (q ^ 6 * rp ^ 2) - 40329216 * (q ^ 4 * rp ^ 2)) + (303339 * (q ^ 6 * rp ^ 2) - 21233664 * (q ^ 3 * rp ^ 4)) + (16 * (q ^ 6 * rp ^ 2) - 41877504 * (q ^ 2 * rp ^ 3)) := by ring
  rw [heq]
  have hpos : 0 < 19870 * (q ^ 6 * rp ^ 2) + 6266880 * (q ^ 5 * rp ^ 2) + 11943936 * (q ^ 3 * rp ^ 3) + 23224320 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 21233664 * (q * rp ^ 5) + 68124672 * (q * rp ^ 4) + 225607680 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6]

private theorem w70_B2_R2_c3 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -24576*q^8 - 221184*q^7*rp + 599040*q^6*rp^2 + 73728*q^6*rp + 6856704*q^5*rp^2 - 12883968*q^4*rp^3 - 40624128*q^4*rp^2 - 21233664*q^3*rp^4 + 4866048*q^3*rp^3 + 23224320*q^2*rp^4 + 39370752*q^2*rp^3 + 63700992*q^2*rp^2 + 31850496*q*rp^5 + 58392576*q*rp^4 + 481738752*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 24576 * (q ^ 8) ≤ 10923 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 24576)
    have hslack : 98304 * (q ^ 6 * rp ^ 2) ≤ 98307 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (24576 * (q ^ 8)) ≤ 9 * (10923 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 221184 * (q ^ 7 * rp) ≤ 147456 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442368 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (221184 * (q ^ 7 * rp)) ≤ 3 * (147456 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 12883968 * (q ^ 4 * rp ^ 3) ≤ 122705 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 12883968)
    have hslack : 12883968 * (q ^ 6 * rp ^ 2) ≤ 12884025 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (12883968 * (q ^ 4 * rp ^ 3)) ≤ 105 * (122705 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn3 : 40624128 * (q ^ 4 * rp ^ 2) ≤ 1628 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 40624128)
    have hslack : 40624128 * (q ^ 6 * rp ^ 2) ≤ 40641392 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (40624128 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (1628 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn4 : 21233664 * (q ^ 3 * rp ^ 4) ≤ 303339 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 21233664)
    have hslack : 21233664 * (q ^ 6 * rp ^ 2) ≤ 21233730 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (21233664 * (q ^ 3 * rp ^ 4)) ≤ 70 * (303339 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have heq : -24576*q^8 - 221184*q^7*rp + 599040*q^6*rp^2 + 73728*q^6*rp + 6856704*q^5*rp^2 - 12883968*q^4*rp^3 - 40624128*q^4*rp^2 - 21233664*q^3*rp^4 + 4866048*q^3*rp^3 + 23224320*q^2*rp^4 + 39370752*q^2*rp^3 + 63700992*q^2*rp^2 + 31850496*q*rp^5 + 58392576*q*rp^4 + 481738752*rp^5 =
      12989 * (q ^ 6 * rp ^ 2) + 73728 * (q ^ 6 * rp) + 6856704 * (q ^ 5 * rp ^ 2) + 4866048 * (q ^ 3 * rp ^ 3) + 23224320 * (q ^ 2 * rp ^ 4) + 39370752 * (q ^ 2 * rp ^ 3) + 63700992 * (q ^ 2 * rp ^ 2) + 31850496 * (q * rp ^ 5) + 58392576 * (q * rp ^ 4) + 481738752 * (rp ^ 5) + (10923 * (q ^ 6 * rp ^ 2) - 24576 * (q ^ 8)) + (147456 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 7 * rp)) + (122705 * (q ^ 6 * rp ^ 2) - 12883968 * (q ^ 4 * rp ^ 3)) + (1628 * (q ^ 6 * rp ^ 2) - 40624128 * (q ^ 4 * rp ^ 2)) + (303339 * (q ^ 6 * rp ^ 2) - 21233664 * (q ^ 3 * rp ^ 4)) := by ring
  rw [heq]
  have hpos : 0 < 12989 * (q ^ 6 * rp ^ 2) + 73728 * (q ^ 6 * rp) + 6856704 * (q ^ 5 * rp ^ 2) + 4866048 * (q ^ 3 * rp ^ 3) + 23224320 * (q ^ 2 * rp ^ 4) + 39370752 * (q ^ 2 * rp ^ 3) + 63700992 * (q ^ 2 * rp ^ 2) + 31850496 * (q * rp ^ 5) + 58392576 * (q * rp ^ 4) + 481738752 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4]

private theorem w70_C_R2_c0 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -24576*q^8 - 221184*q^7*rp + 1695744*q^6*rp^2 - 368640*q^6*rp - 9658368*q^5*rp^2 - 17694720*q^4*rp^3 - 2285568*q^4*rp^2 - 69009408*q^3*rp^4 + 28753920*q^3*rp^3 + 102850560*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 24576 * (q ^ 8) ≤ 10923 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 24576)
    have hslack : 98304 * (q ^ 6 * rp ^ 2) ≤ 98307 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (24576 * (q ^ 8)) ≤ 9 * (10923 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 221184 * (q ^ 7 * rp) ≤ 147456 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442368 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (221184 * (q ^ 7 * rp)) ≤ 3 * (147456 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 368640 * (q ^ 6 * rp) ≤ 1556 * (q ^ 6 * rp ^ 2) := by
    have hbase : 474 * (q ^ 6 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 474 * (q ^ 6 * rp)
        _ ≤ 316 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 5 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 6 * rp) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (3 * q) := by ring
            have hr : 316 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 5 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 368640)
    have hslack : 737280 * (q ^ 6 * rp ^ 2) ≤ 737544 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (368640 * (q ^ 6 * rp)) ≤ 474 * (1556 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn3 : 9658368 * (q ^ 5 * rp ^ 2) ≤ 61129 * (q ^ 6 * rp ^ 2) := by
    have hbase : 158 * (q ^ 5 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 158 * (q ^ 5 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 9658368)
    have hslack : 9658368 * (q ^ 6 * rp ^ 2) ≤ 9658382 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 158 * (9658368 * (q ^ 5 * rp ^ 2)) ≤ 158 * (61129 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 158)
  have hn4 : 17694720 * (q ^ 4 * rp ^ 3) ≤ 168522 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 17694720)
    have hslack : 17694720 * (q ^ 6 * rp ^ 2) ≤ 17694810 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (17694720 * (q ^ 4 * rp ^ 3)) ≤ 105 * (168522 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn5 : 2285568 * (q ^ 4 * rp ^ 2) ≤ 92 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 2285568)
    have hslack : 2285568 * (q ^ 6 * rp ^ 2) ≤ 2296688 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (2285568 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (92 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn6 : 69009408 * (q ^ 3 * rp ^ 4) ≤ 985849 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 69009408)
    have hslack : 69009408 * (q ^ 6 * rp ^ 2) ≤ 69009430 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (69009408 * (q ^ 3 * rp ^ 4)) ≤ 70 * (985849 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn7 : 207028224 * (q ^ 2 * rp ^ 3) ≤ 79 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 207028224)
    have hslack : 207028224 * (q ^ 6 * rp ^ 2) ≤ 207076380 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (207028224 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (79 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have heq : -24576*q^8 - 221184*q^7*rp + 1695744*q^6*rp^2 - 368640*q^6*rp - 9658368*q^5*rp^2 - 17694720*q^4*rp^3 - 2285568*q^4*rp^2 - 69009408*q^3*rp^4 + 28753920*q^3*rp^3 + 102850560*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2 =
      320138 * (q ^ 6 * rp ^ 2) + 28753920 * (q ^ 3 * rp ^ 3) + 102850560 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + (10923 * (q ^ 6 * rp ^ 2) - 24576 * (q ^ 8)) + (147456 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 7 * rp)) + (1556 * (q ^ 6 * rp ^ 2) - 368640 * (q ^ 6 * rp)) + (61129 * (q ^ 6 * rp ^ 2) - 9658368 * (q ^ 5 * rp ^ 2)) + (168522 * (q ^ 6 * rp ^ 2) - 17694720 * (q ^ 4 * rp ^ 3)) + (92 * (q ^ 6 * rp ^ 2) - 2285568 * (q ^ 4 * rp ^ 2)) + (985849 * (q ^ 6 * rp ^ 2) - 69009408 * (q ^ 3 * rp ^ 4)) + (79 * (q ^ 6 * rp ^ 2) - 207028224 * (q ^ 2 * rp ^ 3)) := by ring
  rw [heq]
  have hpos : 0 < 320138 * (q ^ 6 * rp ^ 2) + 28753920 * (q ^ 3 * rp ^ 3) + 102850560 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]

private theorem w70_C_R2_c1 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -24576*q^8 - 221184*q^7*rp + 1695744*q^6*rp^2 - 221184*q^6*rp - 9068544*q^5*rp^2 - 20643840*q^4*rp^3 - 811008*q^4*rp^2 - 69009408*q^3*rp^4 + 49397760*q^3*rp^3 + 127623168*q^2*rp^4 - 202457088*q^2*rp^3 + 63700992*q^2*rp^2 + 42467328*q*rp^5 + 38043648*q*rp^4 + 80953344*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 24576 * (q ^ 8) ≤ 10923 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 24576)
    have hslack : 98304 * (q ^ 6 * rp ^ 2) ≤ 98307 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (24576 * (q ^ 8)) ≤ 9 * (10923 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 221184 * (q ^ 7 * rp) ≤ 147456 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442368 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (221184 * (q ^ 7 * rp)) ≤ 3 * (147456 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 221184 * (q ^ 6 * rp) ≤ 934 * (q ^ 6 * rp ^ 2) := by
    have hbase : 474 * (q ^ 6 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 474 * (q ^ 6 * rp)
        _ ≤ 316 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 5 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 6 * rp) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (3 * q) := by ring
            have hr : 316 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 5 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442716 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (221184 * (q ^ 6 * rp)) ≤ 474 * (934 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn3 : 9068544 * (q ^ 5 * rp ^ 2) ≤ 57396 * (q ^ 6 * rp ^ 2) := by
    have hbase : 158 * (q ^ 5 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 158 * (q ^ 5 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 9068544)
    have hslack : 9068544 * (q ^ 6 * rp ^ 2) ≤ 9068568 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 158 * (9068544 * (q ^ 5 * rp ^ 2)) ≤ 158 * (57396 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 158)
  have hn4 : 20643840 * (q ^ 4 * rp ^ 3) ≤ 196608 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 20643840)
    have hslack : 20643840 * (q ^ 6 * rp ^ 2) ≤ 20643840 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (20643840 * (q ^ 4 * rp ^ 3)) ≤ 105 * (196608 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn5 : 811008 * (q ^ 4 * rp ^ 2) ≤ 33 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 811008)
    have hslack : 811008 * (q ^ 6 * rp ^ 2) ≤ 823812 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (811008 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (33 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn6 : 69009408 * (q ^ 3 * rp ^ 4) ≤ 985849 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 69009408)
    have hslack : 69009408 * (q ^ 6 * rp ^ 2) ≤ 69009430 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (69009408 * (q ^ 3 * rp ^ 4)) ≤ 70 * (985849 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn7 : 202457088 * (q ^ 2 * rp ^ 3) ≤ 78 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 202457088)
    have hslack : 202457088 * (q ^ 6 * rp ^ 2) ≤ 204455160 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (202457088 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (78 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have heq : -24576*q^8 - 221184*q^7*rp + 1695744*q^6*rp^2 - 221184*q^6*rp - 9068544*q^5*rp^2 - 20643840*q^4*rp^3 - 811008*q^4*rp^2 - 69009408*q^3*rp^4 + 49397760*q^3*rp^3 + 127623168*q^2*rp^4 - 202457088*q^2*rp^3 + 63700992*q^2*rp^2 + 42467328*q*rp^5 + 38043648*q*rp^4 + 80953344*rp^5 =
      296467 * (q ^ 6 * rp ^ 2) + 49397760 * (q ^ 3 * rp ^ 3) + 127623168 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 42467328 * (q * rp ^ 5) + 38043648 * (q * rp ^ 4) + 80953344 * (rp ^ 5) + (10923 * (q ^ 6 * rp ^ 2) - 24576 * (q ^ 8)) + (147456 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 7 * rp)) + (934 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 6 * rp)) + (57396 * (q ^ 6 * rp ^ 2) - 9068544 * (q ^ 5 * rp ^ 2)) + (196608 * (q ^ 6 * rp ^ 2) - 20643840 * (q ^ 4 * rp ^ 3)) + (33 * (q ^ 6 * rp ^ 2) - 811008 * (q ^ 4 * rp ^ 2)) + (985849 * (q ^ 6 * rp ^ 2) - 69009408 * (q ^ 3 * rp ^ 4)) + (78 * (q ^ 6 * rp ^ 2) - 202457088 * (q ^ 2 * rp ^ 3)) := by ring
  rw [heq]
  have hpos : 0 < 296467 * (q ^ 6 * rp ^ 2) + 49397760 * (q ^ 3 * rp ^ 3) + 127623168 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 42467328 * (q * rp ^ 5) + 38043648 * (q * rp ^ 4) + 80953344 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]

private theorem w70_C_R2_c2 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -24576*q^8 - 221184*q^7*rp + 1695744*q^6*rp^2 - 73728*q^6*rp - 8478720*q^5*rp^2 - 23592960*q^4*rp^3 - 221184*q^4*rp^2 - 69009408*q^3*rp^4 + 70926336*q^3*rp^3 + 147087360*q^2*rp^4 - 202309632*q^2*rp^3 + 63700992*q^2*rp^2 + 84934656*q*rp^5 + 68124672*q*rp^4 + 225607680*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 24576 * (q ^ 8) ≤ 10923 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 24576)
    have hslack : 98304 * (q ^ 6 * rp ^ 2) ≤ 98307 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (24576 * (q ^ 8)) ≤ 9 * (10923 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 221184 * (q ^ 7 * rp) ≤ 147456 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442368 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (221184 * (q ^ 7 * rp)) ≤ 3 * (147456 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 73728 * (q ^ 6 * rp) ≤ 312 * (q ^ 6 * rp ^ 2) := by
    have hbase : 474 * (q ^ 6 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 474 * (q ^ 6 * rp)
        _ ≤ 316 * (q ^ 5 * rp ^ 2) := by
            have h1 : 0 ≤ (158 : ℤ) * q ^ 5 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 474 * (q ^ 6 * rp) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (3 * q) := by ring
            have hr : 316 * (q ^ 5 * rp ^ 2) = (158 : ℤ) * q ^ 5 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (2 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 316 * (q ^ 5 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 73728)
    have hslack : 147456 * (q ^ 6 * rp ^ 2) ≤ 147888 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 474 * (73728 * (q ^ 6 * rp)) ≤ 474 * (312 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 474)
  have hn3 : 8478720 * (q ^ 5 * rp ^ 2) ≤ 53663 * (q ^ 6 * rp ^ 2) := by
    have hbase : 158 * (q ^ 5 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 158 * (q ^ 5 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 8478720)
    have hslack : 8478720 * (q ^ 6 * rp ^ 2) ≤ 8478754 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 158 * (8478720 * (q ^ 5 * rp ^ 2)) ≤ 158 * (53663 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 158)
  have hn4 : 23592960 * (q ^ 4 * rp ^ 3) ≤ 224695 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 23592960)
    have hslack : 23592960 * (q ^ 6 * rp ^ 2) ≤ 23592975 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (23592960 * (q ^ 4 * rp ^ 3)) ≤ 105 * (224695 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn5 : 221184 * (q ^ 4 * rp ^ 2) ≤ 9 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 221184 * (q ^ 6 * rp ^ 2) ≤ 224676 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (221184 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (9 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn6 : 69009408 * (q ^ 3 * rp ^ 4) ≤ 985849 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 69009408)
    have hslack : 69009408 * (q ^ 6 * rp ^ 2) ≤ 69009430 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (69009408 * (q ^ 3 * rp ^ 4)) ≤ 70 * (985849 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn7 : 202309632 * (q ^ 2 * rp ^ 3) ≤ 78 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 202309632)
    have hslack : 202309632 * (q ^ 6 * rp ^ 2) ≤ 204455160 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (202309632 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (78 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have heq : -24576*q^8 - 221184*q^7*rp + 1695744*q^6*rp^2 - 73728*q^6*rp - 8478720*q^5*rp^2 - 23592960*q^4*rp^3 - 221184*q^4*rp^2 - 69009408*q^3*rp^4 + 70926336*q^3*rp^3 + 147087360*q^2*rp^4 - 202309632*q^2*rp^3 + 63700992*q^2*rp^2 + 84934656*q*rp^5 + 68124672*q*rp^4 + 225607680*rp^5 =
      272759 * (q ^ 6 * rp ^ 2) + 70926336 * (q ^ 3 * rp ^ 3) + 147087360 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 84934656 * (q * rp ^ 5) + 68124672 * (q * rp ^ 4) + 225607680 * (rp ^ 5) + (10923 * (q ^ 6 * rp ^ 2) - 24576 * (q ^ 8)) + (147456 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 7 * rp)) + (312 * (q ^ 6 * rp ^ 2) - 73728 * (q ^ 6 * rp)) + (53663 * (q ^ 6 * rp ^ 2) - 8478720 * (q ^ 5 * rp ^ 2)) + (224695 * (q ^ 6 * rp ^ 2) - 23592960 * (q ^ 4 * rp ^ 3)) + (9 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 4 * rp ^ 2)) + (985849 * (q ^ 6 * rp ^ 2) - 69009408 * (q ^ 3 * rp ^ 4)) + (78 * (q ^ 6 * rp ^ 2) - 202309632 * (q ^ 2 * rp ^ 3)) := by ring
  rw [heq]
  have hpos : 0 < 272759 * (q ^ 6 * rp ^ 2) + 70926336 * (q ^ 3 * rp ^ 3) + 147087360 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 84934656 * (q * rp ^ 5) + 68124672 * (q * rp ^ 4) + 225607680 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]

private theorem w70_C_R2_c3 {q rp : ℤ} (hq : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2) :
    0 < -24576*q^8 - 221184*q^7*rp + 1695744*q^6*rp^2 + 73728*q^6*rp - 7888896*q^5*rp^2 - 26542080*q^4*rp^3 - 516096*q^4*rp^2 - 69009408*q^3*rp^4 + 93339648*q^3*rp^3 + 161243136*q^2*rp^4 - 201277440*q^2*rp^3 + 63700992*q^2*rp^2 + 127401984*q*rp^5 + 58392576*q*rp^4 + 481738752*rp^5 := by
  have hq0 : 0 < q := by omega
  have hrp0 : 0 < rp := by omega
  have hn0 : 24576 * (q ^ 8) ≤ 10923 * (q ^ 6 * rp ^ 2) := by
    have hbase : 9 * (q ^ 8) ≤ 4 * (q ^ 6 * rp ^ 2) := by
      calc 9 * (q ^ 8)
        _ ≤ 6 * (q ^ 7 * rp) := by
            have h1 : 0 ≤ (3 : ℤ) * q ^ 7 * rp ^ 0 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 9 * (q ^ 8) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (3 * q) := by ring
            have hr : 6 * (q ^ 7 * rp) = (3 : ℤ) * q ^ 7 * rp ^ 0 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 4 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (2 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 6 * (q ^ 7 * rp) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 4 * (q ^ 6 * rp ^ 2) = (2 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 24576)
    have hslack : 98304 * (q ^ 6 * rp ^ 2) ≤ 98307 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 9 * (24576 * (q ^ 8)) ≤ 9 * (10923 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 9)
  have hn1 : 221184 * (q ^ 7 * rp) ≤ 147456 * (q ^ 6 * rp ^ 2) := by
    have hbase : 3 * (q ^ 7 * rp) ≤ 2 * (q ^ 6 * rp ^ 2) := by
      calc 3 * (q ^ 7 * rp)
        _ ≤ 2 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 6 * rp ^ 1 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h32 h1
            have hl : 3 * (q ^ 7 * rp) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (3 * q) := by ring
            have hr : 2 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 6 * rp ^ 1 * (2 * rp) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 221184)
    have hslack : 442368 * (q ^ 6 * rp ^ 2) ≤ 442368 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 3 * (221184 * (q ^ 7 * rp)) ≤ 3 * (147456 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 3)
  have hn2 : 7888896 * (q ^ 5 * rp ^ 2) ≤ 49930 * (q ^ 6 * rp ^ 2) := by
    have hbase : 158 * (q ^ 5 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 158 * (q ^ 5 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (158 : ℤ) ≤ q ^ 1 := by
              have : (158 : ℤ) ^ 1 ≤ q ^ 1 := pow_le_pow_left₀ (by omega) hq 1
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 5 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 158 * (q ^ 5 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (158 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 5 * rp ^ 2 * (q ^ 1) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 7888896)
    have hslack : 7888896 * (q ^ 6 * rp ^ 2) ≤ 7888940 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 158 * (7888896 * (q ^ 5 * rp ^ 2)) ≤ 158 * (49930 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 158)
  have hn3 : 26542080 * (q ^ 4 * rp ^ 3) ≤ 252782 * (q ^ 6 * rp ^ 2) := by
    have hbase : 105 * (q ^ 4 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 105 * (q ^ 4 * rp ^ 3)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 105 * (q ^ 4 * rp ^ 3) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (105 * rp) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 26542080)
    have hslack : 26542080 * (q ^ 6 * rp ^ 2) ≤ 26542110 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 105 * (26542080 * (q ^ 4 * rp ^ 3)) ≤ 105 * (252782 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 105)
  have hn4 : 516096 * (q ^ 4 * rp ^ 2) ≤ 21 * (q ^ 6 * rp ^ 2) := by
    have hbase : 24964 * (q ^ 4 * rp ^ 2) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 24964 * (q ^ 4 * rp ^ 2)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 516096)
    have hslack : 516096 * (q ^ 6 * rp ^ 2) ≤ 524244 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 24964 * (516096 * (q ^ 4 * rp ^ 2)) ≤ 24964 * (21 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 24964)
  have hn5 : 69009408 * (q ^ 3 * rp ^ 4) ≤ 985849 * (q ^ 6 * rp ^ 2) := by
    have hbase : 70 * (q ^ 3 * rp ^ 4) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 70 * (q ^ 3 * rp ^ 4)
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have h1 : 0 ≤ (1 : ℤ) * q ^ 3 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h70 h1
            have hl : 70 * (q ^ 3 * rp ^ 4) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (70 * rp ^ 2) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 3 * rp ^ 2 * (q ^ 3) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 69009408)
    have hslack : 69009408 * (q ^ 6 * rp ^ 2) ≤ 69009430 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 70 * (69009408 * (q ^ 3 * rp ^ 4)) ≤ 70 * (985849 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 70)
  have hn6 : 201277440 * (q ^ 2 * rp ^ 3) ≤ 77 * (q ^ 6 * rp ^ 2) := by
    have hbase : 2621220 * (q ^ 2 * rp ^ 3) ≤ 1 * (q ^ 6 * rp ^ 2) := by
      calc 2621220 * (q ^ 2 * rp ^ 3)
        _ ≤ 24964 * (q ^ 4 * rp ^ 2) := by
            have h1 : 0 ≤ (24964 : ℤ) * q ^ 2 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left h105 h1
            have hl : 2621220 * (q ^ 2 * rp ^ 3) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (105 * rp) := by ring
            have hr : 24964 * (q ^ 4 * rp ^ 2) = (24964 : ℤ) * q ^ 2 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
        _ ≤ 1 * (q ^ 6 * rp ^ 2) := by
            have hp : (24964 : ℤ) ≤ q ^ 2 := by
              have : (158 : ℤ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by omega) hq 2
              simpa using this
            have h1 : 0 ≤ (1 : ℤ) * q ^ 4 * rp ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hp h1
            have hl : 24964 * (q ^ 4 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (24964 : ℤ) := by ring
            have hr : 1 * (q ^ 6 * rp ^ 2) = (1 : ℤ) * q ^ 4 * rp ^ 2 * (q ^ 2) := by ring
            linarith only [h2, hl, hr]
    have hqpow : 0 ≤ q ^ 6 * rp ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbase (by omega : (0 : ℤ) ≤ 201277440)
    have hslack : 201277440 * (q ^ 6 * rp ^ 2) ≤ 201833940 * (q ^ 6 * rp ^ 2) := mul_le_mul_of_nonneg_right (by omega) hqpow
    have hcomb : 2621220 * (201277440 * (q ^ 2 * rp ^ 3)) ≤ 2621220 * (77 * (q ^ 6 * rp ^ 2)) := by linarith only [hmul, hslack]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < 2621220)
  have heq : -24576*q^8 - 221184*q^7*rp + 1695744*q^6*rp^2 + 73728*q^6*rp - 7888896*q^5*rp^2 - 26542080*q^4*rp^3 - 516096*q^4*rp^2 - 69009408*q^3*rp^4 + 93339648*q^3*rp^3 + 161243136*q^2*rp^4 - 201277440*q^2*rp^3 + 63700992*q^2*rp^2 + 127401984*q*rp^5 + 58392576*q*rp^4 + 481738752*rp^5 =
      248706 * (q ^ 6 * rp ^ 2) + 73728 * (q ^ 6 * rp) + 93339648 * (q ^ 3 * rp ^ 3) + 161243136 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 127401984 * (q * rp ^ 5) + 58392576 * (q * rp ^ 4) + 481738752 * (rp ^ 5) + (10923 * (q ^ 6 * rp ^ 2) - 24576 * (q ^ 8)) + (147456 * (q ^ 6 * rp ^ 2) - 221184 * (q ^ 7 * rp)) + (49930 * (q ^ 6 * rp ^ 2) - 7888896 * (q ^ 5 * rp ^ 2)) + (252782 * (q ^ 6 * rp ^ 2) - 26542080 * (q ^ 4 * rp ^ 3)) + (21 * (q ^ 6 * rp ^ 2) - 516096 * (q ^ 4 * rp ^ 2)) + (985849 * (q ^ 6 * rp ^ 2) - 69009408 * (q ^ 3 * rp ^ 4)) + (77 * (q ^ 6 * rp ^ 2) - 201277440 * (q ^ 2 * rp ^ 3)) := by ring
  rw [heq]
  have hpos : 0 < 248706 * (q ^ 6 * rp ^ 2) + 73728 * (q ^ 6 * rp) + 93339648 * (q ^ 3 * rp ^ 3) + 161243136 * (q ^ 2 * rp ^ 4) + 63700992 * (q ^ 2 * rp ^ 2) + 127401984 * (q * rp ^ 5) + 58392576 * (q * rp ^ 4) + 481738752 * (rp ^ 5) := by positivity
  linarith only [hpos, hn0, hn1, hn2, hn3, hn4, hn5, hn6]

private theorem gq2_B1_g0 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 ≤ 20736*q^7 + 964224*q^6 + 13584672*q^5 + 46865952*q^4 + 71663616*q^3 + 55728000*q^2 + 21648384*q + 3359232 := by
  have heq : 20736*q^7 + 964224*q^6 + 13584672*q^5 + 46865952*q^4 + 71663616*q^3 + 55728000*q^2 + 21648384*q + 3359232 =
      20736 * w ^ 7 +
      10399104 * w ^ 6 +
      2229433632 * w ^ 5 +
      264881420352 * w ^ 4 +
      18837479123136 * w ^ 3 +
      801944517496320 * w ^ 2 +
      18924755496593184 * w +
      190991973515568192 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B1_g1 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 ≤ 13824*q^7 + 622080*q^6 + 10176192*q^5 + 37143360*q^4 + 59491584*q^3 + 48401280*q^2 + 19657728*q + 3172608 := by
  have heq : 13824*q^7 + 622080*q^6 + 10176192*q^5 + 37143360*q^4 + 59491584*q^3 + 48401280*q^2 + 19657728*q + 3172608 =
      13824 * w ^ 7 +
      6912000 * w ^ 6 +
      1479321792 * w ^ 5 +
      175643285760 * w ^ 4 +
      12493281677184 * w ^ 3 +
      532304362316160 * w ^ 2 +
      12578716045211328 * w +
      127171897858988928 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B1_g2 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 ≤ 6912*q^7 + 300672*q^6 + 5813856*q^5 + 22516704*q^4 + 37967616*q^3 + 32603904*q^2 + 14059008*q + 2426112 := by
  have heq : 6912*q^7 + 300672*q^6 + 5813856*q^5 + 22516704*q^4 + 37967616*q^3 + 32603904*q^2 + 14059008*q + 2426112 =
      6912 * w ^ 7 +
      3445632 * w ^ 6 +
      736343136 * w ^ 5 +
      87404387904 * w ^ 4 +
      6221391886656 * w ^ 3 +
      265470788375424 * w ^ 2 +
      6286393928543328 * w +
      63718813237540032 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B1_h0 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 7920*q^8 - 463104*q^7 - 2636280*q^6 - 19114272*q^5 - 57643920*q^4 - 81072576*q^3 - 58667328*q^2 - 21648384*q - 3359232 := by
  have heq : 7920*q^8 - 463104*q^7 - 2636280*q^6 - 19114272*q^5 - 57643920*q^4 - 81072576*q^3 - 58667328*q^2 - 21648384*q - 3359232 =
      7920 * w ^ 8 +
      3655296 * w ^ 7 +
      723587400 * w ^ 6 +
      79665514128 * w ^ 5 +
      5271744712680 * w ^ 4 +
      209975329216224 * w ^ 3 +
      4680994967603352 * w ^ 2 +
      45994158271228176 * w +
      31370655615976008 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B1_h1 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 7920*q^8 - 459648*q^7 - 2432376*q^6 - 14206752*q^5 - 42596496*q^4 - 63281088*q^3 - 49412160*q^2 - 19657728*q - 3172608 := by
  have heq : 7920*q^8 - 459648*q^7 - 2432376*q^6 - 14206752*q^5 - 42596496*q^4 - 63281088*q^3 - 49412160*q^2 - 19657728*q - 3172608 =
      7920 * w ^ 8 +
      3658752 * w ^ 7 +
      725363784 * w ^ 6 +
      80056577808 * w ^ 5 +
      5319495760104 * w ^ 4 +
      213465756377952 * w ^ 3 +
      4833663635197080 * w ^ 2 +
      49692987274365072 * w +
      69658649271072072 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B1_h2 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 7920*q^8 - 456192*q^7 - 2352888*q^6 - 8739360*q^5 - 23215248*q^4 - 36510912*q^3 - 31779648*q^2 - 14059008*q - 2426112 := by
  have heq : 7920*q^8 - 456192*q^7 - 2352888*q^6 - 8739360*q^5 - 23215248*q^4 - 36510912*q^3 - 31779648*q^2 - 14059008*q - 2426112 =
      7920 * w ^ 8 +
      3662208 * w ^ 7 +
      727015752 * w ^ 6 +
      80399679120 * w ^ 5 +
      5359548235752 * w ^ 4 +
      216297619024608 * w ^ 3 +
      4954667922530712 * w ^ 2 +
      52580509895899152 * w +
      99292803331562568 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B1_h3 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 7920*q^8 - 452736*q^7 - 2397816*q^6 - 2214432*q^5 + 3485808*q^4 + 6329664*q^3 + 2566080*q^2 := by
  have heq : 7920*q^8 - 452736*q^7 - 2397816*q^6 - 2214432*q^5 + 3485808*q^4 + 6329664*q^3 + 2566080*q^2 =
      7920 * w ^ 8 +
      3665664 * w ^ 7 +
      728543304 * w ^ 6 +
      80695315728 * w ^ 5 +
      5392066866408 * w ^ 4 +
      218492726907744 * w ^ 3 +
      5045451625278360 * w ^ 2 +
      54704515282419600 * w +
      120905837448669000 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B2_c0 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 35352*q^8 - 1680696*q^7 - 5762448*q^6 - 14472000*q^5 - 25785000*q^4 - 22647600*q^3 - 7290000*q^2 := by
  have heq : 35352*q^8 - 1680696*q^7 - 5762448*q^6 - 14472000*q^5 - 25785000*q^4 - 22647600*q^3 - 7290000*q^2 =
      35352 * w ^ 8 +
      16702344 * w ^ 7 +
      3411662472 * w ^ 6 +
      392296828680 * w ^ 5 +
      27649306458000 * w ^ 4 +
      1214721268187400 * w ^ 3 +
      32118478062453000 * w ^ 2 +
      457697918127645000 * w +
      2573720928315225000 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B2_c1 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 35352*q^8 - 1701000*q^7 - 5218560*q^6 + 770688*q^5 + 21207096*q^4 + 32950800*q^3 + 21632400*q^2 + 6220800*q + 583200 := by
  have heq : 35352*q^8 - 1701000*q^7 - 5218560*q^6 + 770688*q^5 + 21207096*q^4 + 32950800*q^3 + 21632400*q^2 + 6220800*q + 583200 =
      35352 * w ^ 8 +
      16682040 * w ^ 7 +
      3402968040 * w ^ 6 +
      390722715288 * w ^ 5 +
      27493616715696 * w ^ 4 +
      1205679481988760 * w ^ 3 +
      31812442167717000 * w ^ 2 +
      452177977756303800 * w +
      2533745700390760200 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B2_c2 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 35352*q^8 - 1721304*q^7 - 5063472*q^6 + 17762976*q^5 + 81742392*q^4 + 116607600*q^3 + 76734000*q^2 + 23716800*q + 2916000 := by
  have heq : 35352*q^8 - 1721304*q^7 - 5063472*q^6 + 17762976*q^5 + 81742392*q^4 + 116607600*q^3 + 76734000*q^2 + 23716800*q + 2916000 =
      35352 * w ^ 8 +
      16661736 * w ^ 7 +
      3393884808 * w ^ 6 +
      388998719496 * w ^ 5 +
      27313868936592 * w ^ 4 +
      1194579681680520 * w ^ 3 +
      31407455084668200 * w ^ 2 +
      444122704942453800 * w +
      2466727223733153000 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_B2_c3 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 35352*q^8 - 1741608*q^7 - 5297184*q^6 + 38060064*q^5 + 165152088*q^4 + 250484400*q^3 + 184064400*q^2 + 67651200*q + 10497600 := by
  have heq : 35352*q^8 - 1741608*q^7 - 5297184*q^6 + 38060064*q^5 + 165152088*q^4 + 250484400*q^3 + 184064400*q^2 + 67651200*q + 10497600 =
      35352 * w ^ 8 +
      16641432 * w ^ 7 +
      3384412776 * w ^ 6 +
      387126396504 * w ^ 5 +
      27110577891888 * w ^ 4 +
      1181490022736280 * w ^ 3 +
      30908028674788200 * w ^ 2 +
      433681440769186200 * w +
      2374642747252470600 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_C_c0 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 4248*q^8 - 251640*q^7 - 459216*q^6 - 5184*q^5 + 330264*q^4 + 120528*q^3 - 11664*q^2 := by
  have heq : 4248*q^8 - 251640*q^7 - 459216*q^6 - 5184*q^5 + 330264*q^4 + 120528*q^3 - 11664*q^2 =
      4248 * w ^ 8 +
      1957320 * w ^ 7 +
      387582984 * w ^ 6 +
      42824133576 * w ^ 5 +
      2860225456464 * w ^ 4 +
      116279244660168 * w ^ 3 +
      2716173106098696 * w ^ 2 +
      30551402691955080 * w +
      85372891008186600 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_C_c1 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 4248*q^8 - 258120*q^7 - 260928*q^6 + 1057536*q^5 + 2453112*q^4 + 2206224*q^3 + 1034640*q^2 + 248832*q + 23328 := by
  have heq : 4248*q^8 - 258120*q^7 - 260928*q^6 + 1057536*q^5 + 2453112*q^4 + 2206224*q^3 + 1034640*q^2 + 248832*q + 23328 =
      4248 * w ^ 8 +
      1950840 * w ^ 7 +
      384832872 * w ^ 6 +
      42327590616 * w ^ 5 +
      2810854515312 * w ^ 4 +
      113365273696344 * w ^ 3 +
      2614346945552520 * w ^ 2 +
      28608041659898232 * w +
      69832650698862408 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_C_c2 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 4248*q^8 - 264600*q^7 - 78192*q^6 + 2190240*q^5 + 5117688*q^4 + 5414256*q^3 + 3128112*q^2 + 948672*q + 116640 := by
  have heq : 4248*q^8 - 264600*q^7 - 78192*q^6 + 2190240*q^5 + 5117688*q^4 + 5414256*q^3 + 3128112*q^2 + 948672*q + 116640 =
      4248 * w ^ 8 +
      1944360 * w ^ 7 +
      382067208 * w ^ 6 +
      41825052360 * w ^ 5 +
      2760521252688 * w ^ 4 +
      110368982168136 * w ^ 3 +
      2508562737473832 * w ^ 2 +
      26563267330141032 * w +
      53210680440212520 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem gq2_C_c3 {q w : ℤ} (hw : 0 ≤ w) (hq : q = 65 + w) :
    0 < 4248*q^8 - 271080*q^7 + 88992*q^6 + 3455136*q^5 + 8697240*q^4 + 10631088*q^3 + 7310736*q^2 + 2706048*q + 419904 := by
  have heq : 4248*q^8 - 271080*q^7 + 88992*q^6 + 3455136*q^5 + 8697240*q^4 + 10631088*q^3 + 7310736*q^2 + 2706048*q + 419904 =
      4248 * w ^ 8 +
      1937880 * w ^ 7 +
      379285992 * w ^ 6 +
      41316581016 * w ^ 5 +
      2709246259440 * w ^ 4 +
      107293096294488 * w ^ 3 +
      2399000956321896 * w ^ 2 +
      24423053346007128 * w +
      35586070188639624 := by
    rw [hq]; ring
  rw [heq]; positivity

private theorem bernstein3_sep_pos {D1 D2 raw g0 g1 g2 h0 h1 h2 h3 r1 f1 r2 f2 : ℤ}
    (hD1 : 0 < D1) (hD2 : 0 < D2) (hr1 : 0 ≤ r1) (hf1 : 0 ≤ f1) (hr2 : 0 ≤ r2) (hf2 : 0 ≤ f2)
    (hfr2 : f2 + r2 = D2)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2)
    (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3)
    (hid : D1 ^ 3 * D2 ^ 3 * raw =
      D2 ^ 3 * (g0 * f1 ^ 3 + 3 * g1 * r1 * f1 ^ 2 + 3 * g2 * r1 ^ 2 * f1) +
      D1 ^ 3 * (h0 * f2 ^ 3 + 3 * h1 * r2 * f2 ^ 2 + 3 * h2 * r2 ^ 2 * f2 + h3 * r2 ^ 3)) :
    0 < raw := by
  have hGnn : 0 ≤ D2 ^ 3 * (g0 * f1 ^ 3 + 3 * g1 * r1 * f1 ^ 2 + 3 * g2 * r1 ^ 2 * f1) := by positivity
  have hHge : f2 ^ 3 + 3 * r2 * f2 ^ 2 + 3 * r2 ^ 2 * f2 + r2 ^ 3 ≤
      h0 * f2 ^ 3 + 3 * h1 * r2 * f2 ^ 2 + 3 * h2 * r2 ^ 2 * f2 + h3 * r2 ^ 3 := by
    have t0 : f2 ^ 3 ≤ h0 * f2 ^ 3 := le_mul_of_one_le_left (by positivity) (by omega)
    have t1 : 3 * r2 * f2 ^ 2 ≤ h1 * (3 * r2 * f2 ^ 2) := le_mul_of_one_le_left (by positivity) (by omega)
    have t2 : 3 * r2 ^ 2 * f2 ≤ h2 * (3 * r2 ^ 2 * f2) := le_mul_of_one_le_left (by positivity) (by omega)
    have t3 : r2 ^ 3 ≤ h3 * r2 ^ 3 := le_mul_of_one_le_left (by positivity) (by omega)
    have e1 : 3 * h1 * r2 * f2 ^ 2 = h1 * (3 * r2 * f2 ^ 2) := by ring
    have e2 : 3 * h2 * r2 ^ 2 * f2 = h2 * (3 * r2 ^ 2 * f2) := by ring
    linarith only [t0, t1, t2, t3, e1, e2]
  have hsumD2 : f2 ^ 3 + 3 * r2 * f2 ^ 2 + 3 * r2 ^ 2 * f2 + r2 ^ 3 = D2 ^ 3 := by
    rw [← hfr2]; ring
  have hD2p : 0 < D2 ^ 3 := by positivity
  have hD1p : 0 < D1 ^ 3 := by positivity
  have hHpos : 0 < D1 ^ 3 * (h0 * f2 ^ 3 + 3 * h1 * r2 * f2 ^ 2 + 3 * h2 * r2 ^ 2 * f2 + h3 * r2 ^ 3) :=
    mul_pos hD1p (by linarith only [hHge, hsumD2, hD2p])
  have hnn : 0 < D1 ^ 3 * D2 ^ 3 * raw := by rw [hid]; linarith only [hGnn, hHpos]
  exact pos_of_mul_pos_right hnn (mul_pos hD1p hD2p).le

private theorem bernstein3_1m_pos {D2 raw c0 c1 c2 c3 r2 f2 : ℤ}
    (hD2 : 0 < D2) (hr2 : 0 ≤ r2) (hf2 : 0 ≤ f2) (hfr2 : f2 + r2 = D2)
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hid : D2 ^ 3 * raw = c0 * f2 ^ 3 + 3 * c1 * r2 * f2 ^ 2 + 3 * c2 * r2 ^ 2 * f2 + c3 * r2 ^ 3) :
    0 < raw := by
  have hHge : f2 ^ 3 + 3 * r2 * f2 ^ 2 + 3 * r2 ^ 2 * f2 + r2 ^ 3 ≤
      c0 * f2 ^ 3 + 3 * c1 * r2 * f2 ^ 2 + 3 * c2 * r2 ^ 2 * f2 + c3 * r2 ^ 3 := by
    have t0 : f2 ^ 3 ≤ c0 * f2 ^ 3 := le_mul_of_one_le_left (by positivity) (by omega)
    have t1 : 3 * r2 * f2 ^ 2 ≤ c1 * (3 * r2 * f2 ^ 2) := le_mul_of_one_le_left (by positivity) (by omega)
    have t2 : 3 * r2 ^ 2 * f2 ≤ c2 * (3 * r2 ^ 2 * f2) := le_mul_of_one_le_left (by positivity) (by omega)
    have t3 : r2 ^ 3 ≤ c3 * r2 ^ 3 := le_mul_of_one_le_left (by positivity) (by omega)
    have e1 : 3 * c1 * r2 * f2 ^ 2 = c1 * (3 * r2 * f2 ^ 2) := by ring
    have e2 : 3 * c2 * r2 ^ 2 * f2 = c2 * (3 * r2 ^ 2 * f2) := by ring
    linarith only [t0, t1, t2, t3, e1, e2]
  have hsumD2 : f2 ^ 3 + 3 * r2 * f2 ^ 2 + 3 * r2 ^ 2 * f2 + r2 ^ 3 = D2 ^ 3 := by
    rw [← hfr2]; ring
  have hD2p : 0 < D2 ^ 3 := by positivity
  have hnn : 0 < D2 ^ 3 * raw := by rw [hid]; linarith only [hHge, hsumD2, hD2p]
  exact pos_of_mul_pos_right hnn hD2p.le

set_option maxHeartbeats 600000 in
private theorem wedge70_B1_R1_cert {q rp m1 m2 : ℤ} (_hq74 : 74 ≤ q) (hrp_lo : q + 1 ≤ rp) (hrp_hi : rp + 73 ≤ 2 * q)
    (hm1_lo : q ^ 2 - (16 * rp) ≤ (16 * rp) * m1) (hm1_hi : (16 * rp) * m1 ≤ q ^ 2)
    (hm2_lo : q ^ 2 - (6 * rp) ≤ (6 * rp) * m2) (hm2_hi : (6 * rp) * m2 ≤ q ^ 2) :
    0 < 331776*m1^3*q^2*rp^3 - 1990656*m1^3*q*rp^4 + 2985984*m1^3*rp^5 + 331776*m1^2*q^3*rp^3 - 497664*m1^2*q^2*rp^4 + 2654208*m1^2*q^2*rp^3 - 6469632*m1^2*q*rp^4 - 4478976*m1^2*rp^5 + 55296*m1*q^4*rp^3 + 3248640*m1*q^3*rp^3 + 829440*m1*q^2*rp^4 + 10091520*m1*q^2*rp^3 + 8460288*m1*q*rp^4 + 1492992*m1*rp^5 - 331776*m2^3*q^2*rp^3 + 1990656*m2^3*q*rp^4 - 2985984*m2^3*rp^5 - 829440*m2^2*q^3*rp^3 + 497664*m2^2*q^2*rp^4 - 2654208*m2^2*q^2*rp^3 + 6469632*m2^2*q*rp^4 + 4478976*m2^2*rp^5 + 193536*m2*q^4*rp^3 - 884736*m2*q^3*rp^3 - 1824768*m2*q^2*rp^4 - 22284288*m2*q^2*rp^3 - 1990656*m2*q*rp^5 - 8460288*m2*q*rp^4 - 1492992*m2*rp^5 - 995328*q^3*rp^4 + 2985984*q^3*rp^3 + 1327104*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2 := by
  have hu : 0 ≤ rp - q - 1 := by omega
  have hw : 0 ≤ 2 * q - rp - 73 := by omega
  have hqeq : q = 74 + (rp - q - 1) + (2 * q - rp - 73) := by ring
  have hrpeq : rp = q + 1 + (rp - q - 1) := by ring
  have hg0 := w70_B1_R1_g0 hu hw hqeq hrpeq; have hg1 := w70_B1_R1_g1 hu hw hqeq hrpeq; have hg2 := w70_B1_R1_g2 hu hw hqeq hrpeq
  have hh0 := w70_B1_R1_h0 hu hw hqeq hrpeq; have hh1 := w70_B1_R1_h1 hu hw hqeq hrpeq
  have hh2 := w70_B1_R1_h2 hu hw hqeq hrpeq; have hh3 := w70_B1_R1_h3 hu hw hqeq hrpeq
  obtain ⟨X1, hX1⟩ : ∃ X1 : ℤ, X1 = (16 * rp) * m1 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℤ, X2 = (6 * rp) * m2 := ⟨_, rfl⟩
  obtain ⟨r1, hr1_eq⟩ : ∃ r1 : ℤ, r1 = q ^ 2 - X1 := ⟨_, rfl⟩
  obtain ⟨f1, hf1_eq⟩ : ∃ f1 : ℤ, f1 = (16 * rp) - r1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : ℤ, r2 = q ^ 2 - X2 := ⟨_, rfl⟩
  obtain ⟨f2, hf2_eq⟩ : ∃ f2 : ℤ, f2 = (6 * rp) - r2 := ⟨_, rfl⟩
  refine bernstein3_sep_pos (D1 := (16 * rp)) (D2 := (6 * rp)) (r1 := r1) (f1 := f1) (r2 := r2) (f2 := f2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hf2_eq]; ring)
    hg0 hg1 hg2 hh0 hh1 hh2 hh3 ?_
  have hstep1 : (16 * rp) ^ 3 * (6 * rp) ^ 3 * (331776*m1^3*q^2*rp^3 - 1990656*m1^3*q*rp^4 + 2985984*m1^3*rp^5 + 331776*m1^2*q^3*rp^3 - 497664*m1^2*q^2*rp^4 + 2654208*m1^2*q^2*rp^3 - 6469632*m1^2*q*rp^4 - 4478976*m1^2*rp^5 + 55296*m1*q^4*rp^3 + 3248640*m1*q^3*rp^3 + 829440*m1*q^2*rp^4 + 10091520*m1*q^2*rp^3 + 8460288*m1*q*rp^4 + 1492992*m1*rp^5 - 331776*m2^3*q^2*rp^3 + 1990656*m2^3*q*rp^4 - 2985984*m2^3*rp^5 - 829440*m2^2*q^3*rp^3 + 497664*m2^2*q^2*rp^4 - 2654208*m2^2*q^2*rp^3 + 6469632*m2^2*q*rp^4 + 4478976*m2^2*rp^5 + 193536*m2*q^4*rp^3 - 884736*m2*q^3*rp^3 - 1824768*m2*q^2*rp^4 - 22284288*m2*q^2*rp^3 - 1990656*m2*q*rp^5 - 8460288*m2*q*rp^4 - 1492992*m2*rp^5 - 995328*q^3*rp^4 + 2985984*q^3*rp^3 + 1327104*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2) = 71663616*X1^3*q^2*rp^6 - 429981696*X1^3*q*rp^7 + 644972544*X1^3*rp^8 + 1146617856*X1^2*q^3*rp^7 - 1719926784*X1^2*q^2*rp^8 + 9172942848*X1^2*q^2*rp^7 - 22359048192*X1^2*q*rp^8 - 15479341056*X1^2*rp^9 + 3057647616*X1*q^4*rp^8 + 179636797440*X1*q^3*rp^8 + 45864714240*X1*q^2*rp^9 + 558020689920*X1*q^2*rp^8 + 467820085248*X1*q*rp^9 + 82556485632*X1*rp^10 - 1358954496*X2^3*q^2*rp^6 + 8153726976*X2^3*q*rp^7 - 12230590464*X2^3*rp^8 - 20384317440*X2^2*q^3*rp^7 + 12230590464*X2^2*q^2*rp^8 - 65229815808*X2^2*q^2*rp^7 + 158997676032*X2^2*q*rp^8 + 110075314176*X2^2*rp^9 + 28538044416*X2*q^4*rp^8 - 130459631616*X2*q^3*rp^8 - 269072990208*X2*q^2*rp^9 - 3285951971328*X2*q^2*rp^8 - 293534171136*X2*q*rp^10 - 1247520227328*X2*q*rp^9 - 220150628352*X2*rp^10 - 880602513408*q^3*rp^10 + 2641807540224*q^3*rp^9 + 1174136684544*q^2*rp^10 - 11447832674304*q^2*rp^9 + 3522410053632*q^2*rp^8 := by rw [hX1, hX2]; ring
  rw [hstep1]
  have hX1' : X1 = q ^ 2 - r1 := by linarith only [hr1_eq]
  have hX2' : X2 = q ^ 2 - r2 := by linarith only [hr2_eq]
  rw [hX1', hX2', hf1_eq, hf2_eq]; ring

set_option maxHeartbeats 600000 in
private theorem wedge70_B2_R1_cert {q rp m2 : ℤ} (_hq74 : 74 ≤ q) (hrp_lo : q + 1 ≤ rp) (hrp_hi : rp + 73 ≤ 2 * q)
    (hm2_lo : q ^ 2 - (6 * rp) ≤ (6 * rp) * m2) (hm2_hi : (6 * rp) * m2 ≤ q ^ 2) :
    0 < -331776*m2^3*q^2*rp^3 + 1990656*m2^3*q*rp^4 - 2985984*m2^3*rp^5 - 829440*m2^2*q^3*rp^3 + 497664*m2^2*q^2*rp^4 - 2654208*m2^2*q^2*rp^3 + 6469632*m2^2*q*rp^4 + 4478976*m2^2*rp^5 + 224640*m2*q^4*rp^3 - 884736*m2*q^3*rp^3 - 1824768*m2*q^2*rp^4 - 22284288*m2*q^2*rp^3 - 1990656*m2*q*rp^5 - 8460288*m2*q*rp^4 - 1492992*m2*rp^5 - 995328*q^3*rp^4 + 2985984*q^3*rp^3 + 2985984*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2 := by
  have hu : 0 ≤ rp - q - 1 := by omega
  have hw : 0 ≤ 2 * q - rp - 73 := by omega
  have hqeq : q = 74 + (rp - q - 1) + (2 * q - rp - 73) := by ring
  have hrpeq : rp = q + 1 + (rp - q - 1) := by ring
  have hc0 := w70_B2_R1_c0 hu hw hqeq hrpeq; have hc1 := w70_B2_R1_c1 hu hw hqeq hrpeq
  have hc2 := w70_B2_R1_c2 hu hw hqeq hrpeq; have hc3 := w70_B2_R1_c3 hu hw hqeq hrpeq
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℤ, X2 = (6 * rp) * m2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : ℤ, r2 = q ^ 2 - X2 := ⟨_, rfl⟩
  obtain ⟨f2, hf2_eq⟩ : ∃ f2 : ℤ, f2 = (6 * rp) - r2 := ⟨_, rfl⟩
  refine bernstein3_1m_pos (D2 := (6 * rp)) (r2 := r2) (f2 := f2)
    (by omega) (by omega) (by omega) (by rw [hf2_eq]; ring)
    hc0 hc1 hc2 hc3 ?_
  have hstep1 : (6 * rp) ^ 3 * (-331776*m2^3*q^2*rp^3 + 1990656*m2^3*q*rp^4 - 2985984*m2^3*rp^5 - 829440*m2^2*q^3*rp^3 + 497664*m2^2*q^2*rp^4 - 2654208*m2^2*q^2*rp^3 + 6469632*m2^2*q*rp^4 + 4478976*m2^2*rp^5 + 224640*m2*q^4*rp^3 - 884736*m2*q^3*rp^3 - 1824768*m2*q^2*rp^4 - 22284288*m2*q^2*rp^3 - 1990656*m2*q*rp^5 - 8460288*m2*q*rp^4 - 1492992*m2*rp^5 - 995328*q^3*rp^4 + 2985984*q^3*rp^3 + 2985984*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2) = -331776*X2^3*q^2*rp^3 + 1990656*X2^3*q*rp^4 - 2985984*X2^3*rp^5 - 4976640*X2^2*q^3*rp^4 + 2985984*X2^2*q^2*rp^5 - 15925248*X2^2*q^2*rp^4 + 38817792*X2^2*q*rp^5 + 26873856*X2^2*rp^6 + 8087040*X2*q^4*rp^5 - 31850496*X2*q^3*rp^5 - 65691648*X2*q^2*rp^6 - 802234368*X2*q^2*rp^5 - 71663616*X2*q*rp^7 - 304570368*X2*q*rp^6 - 53747712*X2*rp^7 - 214990848*q^3*rp^7 + 644972544*q^3*rp^6 + 644972544*q^2*rp^7 - 2794881024*q^2*rp^6 + 859963392*q^2*rp^5 := by rw [hX2]; ring
  rw [hstep1]
  have hX2' : X2 = q ^ 2 - r2 := by linarith only [hr2_eq]
  rw [hX2', hf2_eq]; ring

set_option maxHeartbeats 600000 in
private theorem wedge70_C_R1_cert {q rp m2 : ℤ} (_hq74 : 74 ≤ q) (hrp_lo : q + 1 ≤ rp) (hrp_hi : rp + 73 ≤ 2 * q)
    (hm2_lo : q ^ 2 - (6 * rp) ≤ (6 * rp) * m2) (hm2_hi : (6 * rp) * m2 ≤ q ^ 2) :
    0 < -331776*m2^3*q^2*rp^3 + 1990656*m2^3*q*rp^4 - 2985984*m2^3*rp^5 - 829440*m2^2*q^3*rp^3 + 497664*m2^2*q^2*rp^4 - 2654208*m2^2*q^2*rp^3 + 6469632*m2^2*q*rp^4 + 4478976*m2^2*rp^5 + 635904*m2*q^4*rp^3 - 6414336*m2*q^3*rp^3 - 4478976*m2*q^2*rp^4 - 7243776*m2*q^2*rp^3 - 7962624*m2*q*rp^5 - 8460288*m2*q*rp^4 - 1492992*m2*rp^5 - 2985984*q^3*rp^4 + 2985984*q^3*rp^3 + 8957952*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2 := by
  have hu : 0 ≤ rp - q - 1 := by omega
  have hw : 0 ≤ 2 * q - rp - 73 := by omega
  have hqeq : q = 74 + (rp - q - 1) + (2 * q - rp - 73) := by ring
  have hrpeq : rp = q + 1 + (rp - q - 1) := by ring
  have hc0 := w70_C_R1_c0 hu hw hqeq hrpeq; have hc1 := w70_C_R1_c1 hu hw hqeq hrpeq
  have hc2 := w70_C_R1_c2 hu hw hqeq hrpeq; have hc3 := w70_C_R1_c3 hu hw hqeq hrpeq
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℤ, X2 = (6 * rp) * m2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : ℤ, r2 = q ^ 2 - X2 := ⟨_, rfl⟩
  obtain ⟨f2, hf2_eq⟩ : ∃ f2 : ℤ, f2 = (6 * rp) - r2 := ⟨_, rfl⟩
  refine bernstein3_1m_pos (D2 := (6 * rp)) (r2 := r2) (f2 := f2)
    (by omega) (by omega) (by omega) (by rw [hf2_eq]; ring)
    hc0 hc1 hc2 hc3 ?_
  have hstep1 : (6 * rp) ^ 3 * (-331776*m2^3*q^2*rp^3 + 1990656*m2^3*q*rp^4 - 2985984*m2^3*rp^5 - 829440*m2^2*q^3*rp^3 + 497664*m2^2*q^2*rp^4 - 2654208*m2^2*q^2*rp^3 + 6469632*m2^2*q*rp^4 + 4478976*m2^2*rp^5 + 635904*m2*q^4*rp^3 - 6414336*m2*q^3*rp^3 - 4478976*m2*q^2*rp^4 - 7243776*m2*q^2*rp^3 - 7962624*m2*q*rp^5 - 8460288*m2*q*rp^4 - 1492992*m2*rp^5 - 2985984*q^3*rp^4 + 2985984*q^3*rp^3 + 8957952*q^2*rp^4 - 12939264*q^2*rp^3 + 3981312*q^2*rp^2) = -331776*X2^3*q^2*rp^3 + 1990656*X2^3*q*rp^4 - 2985984*X2^3*rp^5 - 4976640*X2^2*q^3*rp^4 + 2985984*X2^2*q^2*rp^5 - 15925248*X2^2*q^2*rp^4 + 38817792*X2^2*q*rp^5 + 26873856*X2^2*rp^6 + 22892544*X2*q^4*rp^5 - 230916096*X2*q^3*rp^5 - 161243136*X2*q^2*rp^6 - 260775936*X2*q^2*rp^5 - 286654464*X2*q*rp^7 - 304570368*X2*q*rp^6 - 53747712*X2*rp^7 - 644972544*q^3*rp^7 + 644972544*q^3*rp^6 + 1934917632*q^2*rp^7 - 2794881024*q^2*rp^6 + 859963392*q^2*rp^5 := by rw [hX2]; ring
  rw [hstep1]
  have hX2' : X2 = q ^ 2 - r2 := by linarith only [hr2_eq]
  rw [hX2', hf2_eq]; ring

set_option maxHeartbeats 600000 in
private theorem wedge70_B1_R2_cert {q rp m1 m2 : ℤ} (hq158 : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2)
    (hm1_lo : q ^ 2 - (16 * rp) ≤ (16 * rp) * m1) (hm1_hi : (16 * rp) * m1 ≤ q ^ 2)
    (hm2_lo : q ^ 2 - (6 * rp) ≤ (6 * rp) * m2) (hm2_hi : (6 * rp) * m2 ≤ q ^ 2) :
    0 < 5308416*m1^3*q^2*rp^3 - 31850496*m1^3*q*rp^4 + 47775744*m1^3*rp^5 + 5308416*m1^2*q^3*rp^3 - 7962624*m1^2*q^2*rp^4 + 13271040*m1^2*q^2*rp^3 + 23887872*m1^2*q*rp^4 - 191102976*m1^2*rp^5 + 884736*m1*q^4*rp^3 + 3317760*m1*q^3*rp^3 + 79626240*m1*q^2*rp^4 + 218529792*m1*q^2*rp^3 - 5308416*m1*q*rp^4 + 143327232*m1*rp^5 - 5308416*m2^3*q^2*rp^3 + 31850496*m2^3*q*rp^4 - 47775744*m2^3*rp^5 - 13271040*m2^2*q^3*rp^3 + 7962624*m2^2*q^2*rp^4 - 13271040*m2^2*q^2*rp^3 - 23887872*m2^2*q*rp^4 + 191102976*m2^2*rp^5 + 3096576*m2*q^4*rp^3 + 34504704*m2*q^3*rp^3 - 95551488*m2*q^2*rp^4 - 254361600*m2*q^2*rp^3 - 31850496*m2*q*rp^5 - 114130944*m2*q*rp^4 - 242860032*m2*rp^5 - 15925248*q^3*rp^4 + 47775744*q^3*rp^3 + 21233664*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2 := by
  have hg0 := w70_B1_R2_g0 hq158 h32 h70 h105; have hg1 := w70_B1_R2_g1 hq158 h32 h70 h105; have hg2 := w70_B1_R2_g2 hq158 h32 h70 h105
  have hh0 := w70_B1_R2_h0 hq158 h32 h70 h105; have hh1 := w70_B1_R2_h1 hq158 h32 h70 h105
  have hh2 := w70_B1_R2_h2 hq158 h32 h70 h105; have hh3 := w70_B1_R2_h3 hq158 h32 h70 h105
  obtain ⟨X1, hX1⟩ : ∃ X1 : ℤ, X1 = (16 * rp) * m1 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℤ, X2 = (6 * rp) * m2 := ⟨_, rfl⟩
  obtain ⟨r1, hr1_eq⟩ : ∃ r1 : ℤ, r1 = q ^ 2 - X1 := ⟨_, rfl⟩
  obtain ⟨f1, hf1_eq⟩ : ∃ f1 : ℤ, f1 = (16 * rp) - r1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : ℤ, r2 = q ^ 2 - X2 := ⟨_, rfl⟩
  obtain ⟨f2, hf2_eq⟩ : ∃ f2 : ℤ, f2 = (6 * rp) - r2 := ⟨_, rfl⟩
  refine bernstein3_sep_pos (D1 := (16 * rp)) (D2 := (6 * rp)) (r1 := r1) (f1 := f1) (r2 := r2) (f2 := f2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hf2_eq]; ring)
    hg0 hg1 hg2 hh0 hh1 hh2 hh3 ?_
  have hstep1 : (16 * rp) ^ 3 * (6 * rp) ^ 3 * (5308416*m1^3*q^2*rp^3 - 31850496*m1^3*q*rp^4 + 47775744*m1^3*rp^5 + 5308416*m1^2*q^3*rp^3 - 7962624*m1^2*q^2*rp^4 + 13271040*m1^2*q^2*rp^3 + 23887872*m1^2*q*rp^4 - 191102976*m1^2*rp^5 + 884736*m1*q^4*rp^3 + 3317760*m1*q^3*rp^3 + 79626240*m1*q^2*rp^4 + 218529792*m1*q^2*rp^3 - 5308416*m1*q*rp^4 + 143327232*m1*rp^5 - 5308416*m2^3*q^2*rp^3 + 31850496*m2^3*q*rp^4 - 47775744*m2^3*rp^5 - 13271040*m2^2*q^3*rp^3 + 7962624*m2^2*q^2*rp^4 - 13271040*m2^2*q^2*rp^3 - 23887872*m2^2*q*rp^4 + 191102976*m2^2*rp^5 + 3096576*m2*q^4*rp^3 + 34504704*m2*q^3*rp^3 - 95551488*m2*q^2*rp^4 - 254361600*m2*q^2*rp^3 - 31850496*m2*q*rp^5 - 114130944*m2*q*rp^4 - 242860032*m2*rp^5 - 15925248*q^3*rp^4 + 47775744*q^3*rp^3 + 21233664*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2) = 1146617856*X1^3*q^2*rp^6 - 6879707136*X1^3*q*rp^7 + 10319560704*X1^3*rp^8 + 18345885696*X1^2*q^3*rp^7 - 27518828544*X1^2*q^2*rp^8 + 45864714240*X1^2*q^2*rp^7 + 82556485632*X1^2*q*rp^8 - 660451885056*X1^2*rp^9 + 48922361856*X1*q^4*rp^8 + 183458856960*X1*q^3*rp^8 + 4403012567040*X1*q^2*rp^9 + 12083823378432*X1*q^2*rp^8 - 293534171136*X1*q*rp^9 + 7925422620672*X1*rp^10 - 21743271936*X2^3*q^2*rp^6 + 130459631616*X2^3*q*rp^7 - 195689447424*X2^3*rp^8 - 326149079040*X2^2*q^3*rp^7 + 195689447424*X2^2*q^2*rp^8 - 326149079040*X2^2*q^2*rp^7 - 587068342272*X2^2*q*rp^8 + 4696546738176*X2^2*rp^9 + 456608710656*X2*q^4*rp^8 + 5087925633024*X2*q^3*rp^8 - 14089640214528*X2*q^2*rp^9 - 37507144089600*X2*q^2*rp^8 - 4696546738176*X2*q*rp^10 - 16829292478464*X2*q*rp^9 - 35811168878592*X2*rp^10 - 14089640214528*q^3*rp^10 + 42268920643584*q^3*rp^9 + 18786186952704*q^2*rp^10 - 183165322788864*q^2*rp^9 + 56358560858112*q^2*rp^8 := by rw [hX1, hX2]; ring
  rw [hstep1]
  have hX1' : X1 = q ^ 2 - r1 := by linarith only [hr1_eq]
  have hX2' : X2 = q ^ 2 - r2 := by linarith only [hr2_eq]
  rw [hX1', hX2', hf1_eq, hf2_eq]; ring

set_option maxHeartbeats 600000 in
private theorem wedge70_B2_R2_cert {q rp m2 : ℤ} (hq158 : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2)
    (hm2_lo : q ^ 2 - (6 * rp) ≤ (6 * rp) * m2) (hm2_hi : (6 * rp) * m2 ≤ q ^ 2) :
    0 < -5308416*m2^3*q^2*rp^3 + 31850496*m2^3*q*rp^4 - 47775744*m2^3*rp^5 - 13271040*m2^2*q^3*rp^3 + 7962624*m2^2*q^2*rp^4 - 13271040*m2^2*q^2*rp^3 - 23887872*m2^2*q*rp^4 + 191102976*m2^2*rp^5 + 3594240*m2*q^4*rp^3 + 34504704*m2*q^3*rp^3 - 95551488*m2*q^2*rp^4 - 254361600*m2*q^2*rp^3 - 31850496*m2*q*rp^5 - 114130944*m2*q*rp^4 - 242860032*m2*rp^5 - 15925248*q^3*rp^4 + 47775744*q^3*rp^3 + 47775744*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2 := by
  have hc0 := w70_B2_R2_c0 hq158 h32 h70 h105; have hc1 := w70_B2_R2_c1 hq158 h32 h70 h105
  have hc2 := w70_B2_R2_c2 hq158 h32 h70 h105; have hc3 := w70_B2_R2_c3 hq158 h32 h70 h105
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℤ, X2 = (6 * rp) * m2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : ℤ, r2 = q ^ 2 - X2 := ⟨_, rfl⟩
  obtain ⟨f2, hf2_eq⟩ : ∃ f2 : ℤ, f2 = (6 * rp) - r2 := ⟨_, rfl⟩
  refine bernstein3_1m_pos (D2 := (6 * rp)) (r2 := r2) (f2 := f2)
    (by omega) (by omega) (by omega) (by rw [hf2_eq]; ring)
    hc0 hc1 hc2 hc3 ?_
  have hstep1 : (6 * rp) ^ 3 * (-5308416*m2^3*q^2*rp^3 + 31850496*m2^3*q*rp^4 - 47775744*m2^3*rp^5 - 13271040*m2^2*q^3*rp^3 + 7962624*m2^2*q^2*rp^4 - 13271040*m2^2*q^2*rp^3 - 23887872*m2^2*q*rp^4 + 191102976*m2^2*rp^5 + 3594240*m2*q^4*rp^3 + 34504704*m2*q^3*rp^3 - 95551488*m2*q^2*rp^4 - 254361600*m2*q^2*rp^3 - 31850496*m2*q*rp^5 - 114130944*m2*q*rp^4 - 242860032*m2*rp^5 - 15925248*q^3*rp^4 + 47775744*q^3*rp^3 + 47775744*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2) = -5308416*X2^3*q^2*rp^3 + 31850496*X2^3*q*rp^4 - 47775744*X2^3*rp^5 - 79626240*X2^2*q^3*rp^4 + 47775744*X2^2*q^2*rp^5 - 79626240*X2^2*q^2*rp^4 - 143327232*X2^2*q*rp^5 + 1146617856*X2^2*rp^6 + 129392640*X2*q^4*rp^5 + 1242169344*X2*q^3*rp^5 - 3439853568*X2*q^2*rp^6 - 9157017600*X2*q^2*rp^5 - 1146617856*X2*q*rp^7 - 4108713984*X2*q*rp^6 - 8742961152*X2*rp^7 - 3439853568*q^3*rp^7 + 10319560704*q^3*rp^6 + 10319560704*q^2*rp^7 - 44718096384*q^2*rp^6 + 13759414272*q^2*rp^5 := by rw [hX2]; ring
  rw [hstep1]
  have hX2' : X2 = q ^ 2 - r2 := by linarith only [hr2_eq]
  rw [hX2', hf2_eq]; ring

set_option maxHeartbeats 600000 in
private theorem wedge70_C_R2_cert {q rp m2 : ℤ} (hq158 : 158 ≤ q) (h32 : 3 * q ≤ 2 * rp)
    (h70 : 70 * rp ^ 2 ≤ q ^ 3) (h105 : 105 * rp ≤ q ^ 2)
    (hm2_lo : q ^ 2 - (6 * rp) ≤ (6 * rp) * m2) (hm2_hi : (6 * rp) * m2 ≤ q ^ 2) :
    0 < -5308416*m2^3*q^2*rp^3 + 31850496*m2^3*q*rp^4 - 47775744*m2^3*rp^5 - 13271040*m2^2*q^3*rp^3 + 7962624*m2^2*q^2*rp^4 - 13271040*m2^2*q^2*rp^3 - 23887872*m2^2*q*rp^4 + 191102976*m2^2*rp^5 + 10174464*m2*q^4*rp^3 - 53968896*m2*q^3*rp^3 - 138018816*m2*q^2*rp^4 - 13713408*m2*q^2*rp^3 - 127401984*m2*q*rp^5 - 114130944*m2*q*rp^4 - 242860032*m2*rp^5 - 47775744*q^3*rp^4 + 47775744*q^3*rp^3 + 143327232*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2 := by
  have hc0 := w70_C_R2_c0 hq158 h32 h70 h105; have hc1 := w70_C_R2_c1 hq158 h32 h70 h105
  have hc2 := w70_C_R2_c2 hq158 h32 h70 h105; have hc3 := w70_C_R2_c3 hq158 h32 h70 h105
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℤ, X2 = (6 * rp) * m2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : ℤ, r2 = q ^ 2 - X2 := ⟨_, rfl⟩
  obtain ⟨f2, hf2_eq⟩ : ∃ f2 : ℤ, f2 = (6 * rp) - r2 := ⟨_, rfl⟩
  refine bernstein3_1m_pos (D2 := (6 * rp)) (r2 := r2) (f2 := f2)
    (by omega) (by omega) (by omega) (by rw [hf2_eq]; ring)
    hc0 hc1 hc2 hc3 ?_
  have hstep1 : (6 * rp) ^ 3 * (-5308416*m2^3*q^2*rp^3 + 31850496*m2^3*q*rp^4 - 47775744*m2^3*rp^5 - 13271040*m2^2*q^3*rp^3 + 7962624*m2^2*q^2*rp^4 - 13271040*m2^2*q^2*rp^3 - 23887872*m2^2*q*rp^4 + 191102976*m2^2*rp^5 + 10174464*m2*q^4*rp^3 - 53968896*m2*q^3*rp^3 - 138018816*m2*q^2*rp^4 - 13713408*m2*q^2*rp^3 - 127401984*m2*q*rp^5 - 114130944*m2*q*rp^4 - 242860032*m2*rp^5 - 47775744*q^3*rp^4 + 47775744*q^3*rp^3 + 143327232*q^2*rp^4 - 207028224*q^2*rp^3 + 63700992*q^2*rp^2) = -5308416*X2^3*q^2*rp^3 + 31850496*X2^3*q*rp^4 - 47775744*X2^3*rp^5 - 79626240*X2^2*q^3*rp^4 + 47775744*X2^2*q^2*rp^5 - 79626240*X2^2*q^2*rp^4 - 143327232*X2^2*q*rp^5 + 1146617856*X2^2*rp^6 + 366280704*X2*q^4*rp^5 - 1942880256*X2*q^3*rp^5 - 4968677376*X2*q^2*rp^6 - 493682688*X2*q^2*rp^5 - 4586471424*X2*q*rp^7 - 4108713984*X2*q*rp^6 - 8742961152*X2*rp^7 - 10319560704*q^3*rp^7 + 10319560704*q^3*rp^6 + 30958682112*q^2*rp^7 - 44718096384*q^2*rp^6 + 13759414272*q^2*rp^5 := by rw [hX2]; ring
  rw [hstep1]
  have hX2' : X2 = q ^ 2 - r2 := by linarith only [hr2_eq]
  rw [hX2', hf2_eq]; ring

set_option maxHeartbeats 600000 in
private theorem global_q2_B1_cert {q m1 m2 : ℤ} (hq65 : 65 ≤ q)
    (hm1_lo : q ^ 2 - (12 * q + 12) ≤ (12 * q + 12) * m1) (hm1_hi : (12 * q + 12) * m1 ≤ q ^ 2)
    (hm2_lo : q ^ 2 - (6 * q + 6) ≤ (6 * q + 6) * m2) (hm2_hi : (6 * q + 6) * m2 ≤ q ^ 2) :
    0 < 497664*m1^3*q^5 + 2985984*m1^3*q^4 + 7091712*m1^3*q^3 + 8335872*m1^3*q^2 + 4852224*m1^3*q + 1119744*m1^3 - 62208*m1^2*q^6 - 3483648*m1^2*q^5 - 15863040*m1^2*q^4 - 28988928*m1^2*q^3 - 25691904*m1^2*q^2 - 10824192*m1^2*q - 1679616*m1^2 + 20736*m1*q^7 + 1555200*m1*q^6 + 12244608*m1*q^5 + 31902336*m1*q^4 + 38040192*m1*q^3 + 22260096*m1*q^2 + 5971968*m1*q + 559872*m1 - 497664*m2^3*q^5 - 2985984*m2^3*q^4 - 7091712*m2^3*q^3 - 8335872*m2^3*q^2 - 4852224*m2^3*q - 1119744*m2^3 - 124416*m2^2*q^6 + 2923776*m2^2*q^5 + 15303168*m2^2*q^4 + 28802304*m2^2*q^3 + 25691904*m2^2*q^2 + 10824192*m2^2*q + 1679616*m2^2 + 72576*m2*q^7 - 1461888*m2*q^6 - 18589824*m2*q^5 - 50564736*m2*q^4 - 56422656*m2*q^3 - 28325376*m2*q^2 - 5971968*m2*q - 559872*m2 - 373248*q^7 + 93312*q^6 - 1866240*q^5 - 8398080*q^4 - 8957952*q^3 - 2892672*q^2 := by
  have hw : 0 ≤ q - 65 := by omega
  have hqeq : q = 65 + (q - 65) := by ring
  have hg0 := gq2_B1_g0 hw hqeq; have hg1 := gq2_B1_g1 hw hqeq; have hg2 := gq2_B1_g2 hw hqeq
  have hh0 := gq2_B1_h0 hw hqeq; have hh1 := gq2_B1_h1 hw hqeq
  have hh2 := gq2_B1_h2 hw hqeq; have hh3 := gq2_B1_h3 hw hqeq
  obtain ⟨X1, hX1⟩ : ∃ X1 : ℤ, X1 = (12 * q + 12) * m1 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℤ, X2 = (6 * q + 6) * m2 := ⟨_, rfl⟩
  obtain ⟨r1, hr1_eq⟩ : ∃ r1 : ℤ, r1 = q ^ 2 - X1 := ⟨_, rfl⟩
  obtain ⟨f1, hf1_eq⟩ : ∃ f1 : ℤ, f1 = (12 * q + 12) - r1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : ℤ, r2 = q ^ 2 - X2 := ⟨_, rfl⟩
  obtain ⟨f2, hf2_eq⟩ : ∃ f2 : ℤ, f2 = (6 * q + 6) - r2 := ⟨_, rfl⟩
  refine bernstein3_sep_pos (D1 := (12 * q + 12)) (D2 := (6 * q + 6)) (r1 := r1) (f1 := f1) (r2 := r2) (f2 := f2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hf2_eq]; ring)
    hg0 hg1 hg2 hh0 hh1 hh2 hh3 ?_
  have hstep1 : (12 * q + 12) ^ 3 * (6 * q + 6) ^ 3 * (497664*m1^3*q^5 + 2985984*m1^3*q^4 + 7091712*m1^3*q^3 + 8335872*m1^3*q^2 + 4852224*m1^3*q + 1119744*m1^3 - 62208*m1^2*q^6 - 3483648*m1^2*q^5 - 15863040*m1^2*q^4 - 28988928*m1^2*q^3 - 25691904*m1^2*q^2 - 10824192*m1^2*q - 1679616*m1^2 + 20736*m1*q^7 + 1555200*m1*q^6 + 12244608*m1*q^5 + 31902336*m1*q^4 + 38040192*m1*q^3 + 22260096*m1*q^2 + 5971968*m1*q + 559872*m1 - 497664*m2^3*q^5 - 2985984*m2^3*q^4 - 7091712*m2^3*q^3 - 8335872*m2^3*q^2 - 4852224*m2^3*q - 1119744*m2^3 - 124416*m2^2*q^6 + 2923776*m2^2*q^5 + 15303168*m2^2*q^4 + 28802304*m2^2*q^3 + 25691904*m2^2*q^2 + 10824192*m2^2*q + 1679616*m2^2 + 72576*m2*q^7 - 1461888*m2*q^6 - 18589824*m2*q^5 - 50564736*m2*q^4 - 56422656*m2*q^3 - 28325376*m2*q^2 - 5971968*m2*q - 559872*m2 - 373248*q^7 + 93312*q^6 - 1866240*q^5 - 8398080*q^4 - 8957952*q^3 - 2892672*q^2) = 107495424*X1^3*q^8 + 967458816*X1^3*q^7 + 3789213696*X1^3*q^6 + 8438390784*X1^3*q^5 + 11690127360*X1^3*q^4 + 10319560704*X1^3*q^3 + 5670383616*X1^3*q^2 + 1773674496*X1^3*q + 241864704*X1^3 - 161243136*X1^2*q^10 - 9674588160*X1^2*q^9 - 78202920960*X1^2*q^8 - 294429966336*X1^2*q^7 - 650132324352*X1^2*q^6 - 918763388928*X1^2*q^5 - 857813483520*X1^2*q^4 - 527265054720*X1^2*q^3 - 204940025856*X1^2*q^2 - 45470564352*X1^2*q - 4353564672*X1^2 + 644972544*X1*q^12 + 51597803520*X1*q^11 + 629170716672*X1*q^10 + 3386750828544*X1*q^9 + 10440170569728*X1*q^8 + 20582363824128*X1*q^7 + 27355220508672*X1*q^6 + 25044283883520*X1*q^5 + 15776673398784*X1*q^4 + 6676755775488*X1*q^3 + 1795281076224*X1*q^2 + 272823386112*X1*q + 17414258688*X1 - 859963392*X2^3*q^8 - 7739670528*X2^3*q^7 - 30313709568*X2^3*q^6 - 67507126272*X2^3*q^5 - 93521018880*X2^3*q^4 - 82556485632*X2^3*q^3 - 45363068928*X2^3*q^2 - 14189395968*X2^3*q - 1934917632*X2^3 - 1289945088*X2^2*q^10 + 25153929216*X2^2*q^9 + 272178413568*X2^2*q^8 + 1109997748224*X2^2*q^7 + 2532807180288*X2^2*q^6 + 3634420285440*X2^2*q^5 + 3417709510656*X2^2*q^4 + 2107125301248*X2^2*q^3 + 819760103424*X2^2*q^2 + 181882257408*X2^2*q + 17414258688*X2^2 + 4514807808*X2*q^12 - 68367089664*X2*q^11 - 1565993336832*X2*q^10 - 9791973163008*X2*q^9 - 31688791031808*X2*q^8 - 62781627432960*X2*q^7 - 81609665937408*X2*q^6 - 71496496447488*X2*q^5 - 42205068361728*X2*q^4 - 16383592562688*X2*q^3 - 3967871090688*X2*q^2 - 545646772224*X2*q - 34828517376*X2 - 139314069504*q^13 - 801055899648*q^12 - 2577310285824*q^11 - 9577842278400*q^10 - 33992632958976*q^9 - 82404272111616*q^8 - 129701398708224*q^7 - 134229105967104*q^6 - 91250715525120*q^5 - 39391053152256*q^4 - 9821641900032*q^3 - 1079684038656*q^2 := by rw [hX1, hX2]; ring
  rw [hstep1]
  have hX1' : X1 = q ^ 2 - r1 := by linarith only [hr1_eq]
  have hX2' : X2 = q ^ 2 - r2 := by linarith only [hr2_eq]
  rw [hX1', hX2', hf1_eq, hf2_eq]; ring

set_option maxHeartbeats 600000 in
private theorem global_q2_B2_cert {q m2 : ℤ} (hq65 : 65 ≤ q)
    (hm2_lo : q ^ 2 - (6 * q + 6) ≤ (6 * q + 6) * m2) (hm2_hi : (6 * q + 6) * m2 ≤ q ^ 2) :
    0 < -1555200*m2^3*q^5 - 9331200*m2^3*q^4 - 22161600*m2^3*q^3 - 26049600*m2^3*q^2 - 15163200*m2^3*q - 3499200*m2^3 - 388800*m2^2*q^6 + 9136800*m2^2*q^5 + 47822400*m2^2*q^4 + 90007200*m2^2*q^3 + 80287200*m2^2*q^2 + 33825600*m2^2*q + 5248800*m2^2 + 320112*m2*q^7 - 4288464*m2*q^6 - 57813264*m2*q^5 - 157921488*m2*q^4 - 176320800*m2*q^3 - 88516800*m2*q^2 - 18662400*m2*q - 1749600*m2 - 1166400*q^7 + 2332800*q^6 + 2332800*q^5 - 13996800*q^4 - 19828800*q^3 - 6998400*q^2 := by
  have hw : 0 ≤ q - 65 := by omega
  have hqeq : q = 65 + (q - 65) := by ring
  have hc0 := gq2_B2_c0 hw hqeq; have hc1 := gq2_B2_c1 hw hqeq
  have hc2 := gq2_B2_c2 hw hqeq; have hc3 := gq2_B2_c3 hw hqeq
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℤ, X2 = (6 * q + 6) * m2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : ℤ, r2 = q ^ 2 - X2 := ⟨_, rfl⟩
  obtain ⟨f2, hf2_eq⟩ : ∃ f2 : ℤ, f2 = (6 * q + 6) - r2 := ⟨_, rfl⟩
  refine bernstein3_1m_pos (D2 := (6 * q + 6)) (r2 := r2) (f2 := f2)
    (by omega) (by omega) (by omega) (by rw [hf2_eq]; ring)
    hc0 hc1 hc2 hc3 ?_
  have hstep1 : (6 * q + 6) ^ 3 * (-1555200*m2^3*q^5 - 9331200*m2^3*q^4 - 22161600*m2^3*q^3 - 26049600*m2^3*q^2 - 15163200*m2^3*q - 3499200*m2^3 - 388800*m2^2*q^6 + 9136800*m2^2*q^5 + 47822400*m2^2*q^4 + 90007200*m2^2*q^3 + 80287200*m2^2*q^2 + 33825600*m2^2*q + 5248800*m2^2 + 320112*m2*q^7 - 4288464*m2*q^6 - 57813264*m2*q^5 - 157921488*m2*q^4 - 176320800*m2*q^3 - 88516800*m2*q^2 - 18662400*m2*q - 1749600*m2 - 1166400*q^7 + 2332800*q^6 + 2332800*q^5 - 13996800*q^4 - 19828800*q^3 - 6998400*q^2) = -1555200*X2^3*q^5 - 9331200*X2^3*q^4 - 22161600*X2^3*q^3 - 26049600*X2^3*q^2 - 15163200*X2^3*q - 3499200*X2^3 - 2332800*X2^2*q^7 + 52488000*X2^2*q^6 + 341755200*X2^2*q^5 + 826977600*X2^2*q^4 + 1021766400*X2^2*q^3 + 684676800*X2^2*q^2 + 234446400*X2^2*q + 31492800*X2^2 + 11524032*X2*q^9 - 131336640*X2*q^8 - 2378522880*X2*q^7 - 10002113280*X2*q^6 - 19799173440*X2*q^5 - 21566875968*X2*q^4 - 13392604800*X2*q^3 - 4593283200*X2*q^2 - 797817600*X2*q - 62985600*X2 - 251942400*q^10 - 251942400*q^9 + 1259712000*q^8 - 251942400*q^7 - 11337408000*q^6 - 22926758400*q^5 - 20407334400*q^4 - 8817984000*q^3 - 1511654400*q^2 := by rw [hX2]; ring
  rw [hstep1]
  have hX2' : X2 = q ^ 2 - r2 := by linarith only [hr2_eq]
  rw [hX2', hf2_eq]; ring

set_option maxHeartbeats 600000 in
private theorem global_q2_C_cert {q m2 : ℤ} (hq65 : 65 ≤ q)
    (hm2_lo : q ^ 2 - (6 * q + 6) ≤ (6 * q + 6) * m2) (hm2_hi : (6 * q + 6) * m2 ≤ q ^ 2) :
    0 < -62208*m2^3*q^5 - 373248*m2^3*q^4 - 886464*m2^3*q^3 - 1041984*m2^3*q^2 - 606528*m2^3*q - 139968*m2^3 - 15552*m2^2*q^6 + 365472*m2^2*q^5 + 1912896*m2^2*q^4 + 3600288*m2^2*q^3 + 3211488*m2^2*q^2 + 1353024*m2^2*q + 209952*m2^2 + 29808*m2*q^7 - 701136*m2*q^6 - 3671568*m2*q^5 - 7046352*m2*q^4 - 6638112*m2*q^3 - 3208896*m2*q^2 - 746496*m2*q - 69984*m2 - 139968*q^7 + 653184*q^5 + 746496*q^4 + 233280*q^3 := by
  have hw : 0 ≤ q - 65 := by omega
  have hqeq : q = 65 + (q - 65) := by ring
  have hc0 := gq2_C_c0 hw hqeq; have hc1 := gq2_C_c1 hw hqeq
  have hc2 := gq2_C_c2 hw hqeq; have hc3 := gq2_C_c3 hw hqeq
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℤ, X2 = (6 * q + 6) * m2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : ℤ, r2 = q ^ 2 - X2 := ⟨_, rfl⟩
  obtain ⟨f2, hf2_eq⟩ : ∃ f2 : ℤ, f2 = (6 * q + 6) - r2 := ⟨_, rfl⟩
  refine bernstein3_1m_pos (D2 := (6 * q + 6)) (r2 := r2) (f2 := f2)
    (by omega) (by omega) (by omega) (by rw [hf2_eq]; ring)
    hc0 hc1 hc2 hc3 ?_
  have hstep1 : (6 * q + 6) ^ 3 * (-62208*m2^3*q^5 - 373248*m2^3*q^4 - 886464*m2^3*q^3 - 1041984*m2^3*q^2 - 606528*m2^3*q - 139968*m2^3 - 15552*m2^2*q^6 + 365472*m2^2*q^5 + 1912896*m2^2*q^4 + 3600288*m2^2*q^3 + 3211488*m2^2*q^2 + 1353024*m2^2*q + 209952*m2^2 + 29808*m2*q^7 - 701136*m2*q^6 - 3671568*m2*q^5 - 7046352*m2*q^4 - 6638112*m2*q^3 - 3208896*m2*q^2 - 746496*m2*q - 69984*m2 - 139968*q^7 + 653184*q^5 + 746496*q^4 + 233280*q^3) = -62208*X2^3*q^5 - 373248*X2^3*q^4 - 886464*X2^3*q^3 - 1041984*X2^3*q^2 - 606528*X2^3*q - 139968*X2^3 - 93312*X2^2*q^7 + 2099520*X2^2*q^6 + 13670208*X2^2*q^5 + 33079104*X2^2*q^4 + 40870656*X2^2*q^3 + 27387072*X2^2*q^2 + 9377856*X2^2*q + 1259712*X2^2 + 1073088*X2*q^9 - 23094720*X2*q^8 - 181585152*X2*q^7 - 543262464*X2*q^6 - 878485824*X2*q^5 - 847132992*X2*q^4 - 496886400*X2*q^3 - 171787392*X2*q^2 - 31912704*X2*q - 2519424*X2 - 30233088*q^10 - 90699264*q^9 + 50388480*q^8 + 554273280*q^7 + 957381120*q^6 + 775982592*q^5 + 312408576*q^4 + 50388480*q^3 := by rw [hX2]; ring
  rw [hstep1]
  have hX2' : X2 = q ^ 2 - r2 := by linarith only [hr2_eq]
  rw [hX2', hf2_eq]; ring

/-! ### 6. Headline Uniform Subdiagonal Collar Theorems (`70 r² < q³` & Global `q ≥ 65` for `r = q + 2`) -/

private theorem pLinC_low_depth_kill {D : CH.Digraph} {V : Finset ℕ} {u q r c k e x : ℕ}
    (hq4 : 4 ≤ q) (hqr : q + 2 ≤ r) (hc_eq : c = (r - 1) / q) (hc1 : 1 ≤ c) (hcr : c < r)
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q) (he : e < r - c)
    (hUcard : (puncture D V u k).card = pLinC r c k + x)
    (hNcard : (bfs D V u (k + 1)).card + x = (r - c) + e)
    (hNpos : 1 ≤ (bfs D V u (k + 1)).card) (hnq : (bfs D V u (k + 1)).card ≤ q * q)
    (hshort : (bfs D V u (k + 2)).card + (e + c) < r)
    (hbud_B : (r - c) * k + c + (q / 2 - c) * (q / 2 - c) + peelCap q ((r - c) + q / 2) ≤ q * (q / 2))
    (hbud_C : (r - c) * k + 2 * (r - c) + q / 2 + peelCap q (2 * (r - c) - 1) ≤ q * (q / 2))
    (h2cdL : 2 * c < q / 2) :
    False := by
  set dL := q / 2
  set rp := r - c
  set N := bfs D V u (k + 1)
  have hsafe : (N.card - 1) / q ≤ e + c := by
    rw [hc_eq]; exact pLinC_safe (by omega) hqr (by rw [← hc_eq]; exact hNcard)
  have hPk : pLinC r c k = rp * k + c := by unfold pLinC; rw [ite_eq_right (by omega)]
  have hbud : ((Icc 1 k).biUnion (bfs D V u)).card + billSubdiag q r (e + c) N.card dL ≤ q * dL := by
    have hUeq : ((Icc 1 k).biUnion (bfs D V u)).card = rp * k + c + x := by
      rw [← hPk]; exact hUcard
    rw [hUeq]
    by_cases hC_or : dL ≤ e + c + 1 ∨ N.card + dL ≤ r
    · have hC := billSubdiag_pLinC_C_le (q := q) (r := r) (c := c) (d := dL) (e := e)
        (nCard := N.card) (x := x) hc_eq hc1 hcr (by omega) hC_or he hNcard hNpos
      have : (rp : ℤ) * (k : ℤ) + (c : ℤ) + (x : ℤ) + (billSubdiag q r (e + c) N.card dL : ℤ) ≤
          (q : ℤ) * (dL : ℤ) := by
        have hbudZ : ((rp * k + 2 * rp + dL + peelCap q (2 * rp - 1) : ℕ) : ℤ) ≤ ((q * dL : ℕ) : ℤ) := by
          exact_mod_cast hbud_C
        push_cast at hbudZ; linarith only [hC, hbudZ, show (e : ℤ) ≤ (rp : ℤ) by omega]
      exact_mod_cast this
    · push Not at hC_or
      have hB := billSubdiag_pLinC_B_le (q := q) (r := r) (c := c) (d := dL) (d_hi := dL)
        (e := e) (nCard := N.card) (x := x) hc_eq hc1 hcr (by omega) hNcard hNpos hC_or.2 (by omega)
      have he_le_sq : (e : ℤ) ≤ (e : ℤ) ^ 2 := by
        rcases Nat.eq_zero_or_pos e with rfl | hpos
        · simp
        · have : (e : ℤ) * 1 ≤ (e : ℤ) * (e : ℤ) := mul_le_mul_of_nonneg_left (by omega) (by omega)
          linarith only [this, show (e : ℤ) ^ 2 = (e : ℤ) * (e : ℤ) by ring]
      have hbudZ : ((rp * k + c + (dL - c) * (dL - c) + peelCap q (rp + dL) : ℕ) : ℤ) ≤ ((q * dL : ℕ) : ℤ) := by
        exact_mod_cast hbud_B
      have hsub_eq : (((dL - c) * (dL - c) : ℕ) : ℤ) = ((dL - c : ℕ) : ℤ) ^ 2 := by push_cast; ring
      have : (rp : ℤ) * (k : ℤ) + (c : ℤ) + (x : ℤ) + (billSubdiag q r (e + c) N.card dL : ℤ) ≤
          (q : ℤ) * (dL : ℤ) := by
        push_cast at hbudZ; linarith only [hB, he_le_sq, hbudZ, hsub_eq]
      exact_mod_cast this
  have hge := low_depth_subdiag_layer_step (L := bfs D V u) (q := q) (r := r) (k := k)
    (loss := e + c) (dL := dL) free (by omega) hk1
    (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    (fun i hi1 _ v hv y hy => puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
    (fun v hv => (reg v hv).ge) (by omega) (by omega) (by omega) hNpos hnq hsafe hbud
  omega

/-- Reusable `SuperRelV` reduction for `pLinC r c`: reduces contradiction at level `k + 2` (`m2 ≤ k`)
to the single reindexed sum `(rp : ℤ) * ∑ t ∈ range m2, f (k - t) ≤ rp * k * (rp - 3 + 2 * e) + 2 * rp + 2 * e - 2`! -/
private theorem pLinC_super_relV_sum_bound {D : CH.Digraph} {V : Finset ℕ} {u q r c k e x m2 : ℕ}
    (hq8 : 8 ≤ q) (hqr : q + 2 ≤ r) (hc_eq : c = (r - 1) / q) (hc1 : 1 ≤ c) (hcr : c < r)
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (hk2 : 2 ≤ k) (hkq : k + 2 ≤ q - q / 2) (hm2k : m2 ≤ k) (he : e < r - c)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLinC r c j ≤ (puncture D V v j).card)
    (hUcard : (puncture D V u k).card = pLinC r c k + x)
    (hNcard : (bfs D V u (k + 1)).card + x = (r - c) + e)
    (hNpos : 1 ≤ (bfs D V u (k + 1)).card) (hnq : (bfs D V u (k + 1)).card ≤ q * q)
    (hshort : (bfs D V u (k + 2)).card + (e + c) < r)
    (hfk_ge : 2 * ((r - c : ℕ) : ℤ) ≤
      (gSuperSubdiag q r k (q / 2) (bfs D V u (k + 1)).card (e + c) (pLinC r c) [q / 4, q / 3] k : ℤ) -
        2 * ((pLinC r c 1 : ℤ) - ((bfs D V u (k + 1)).card : ℤ))) :
    let rp : ℤ := ((r - c : ℕ) : ℤ)
    let N := bfs D V u (k + 1)
    let f : ℕ → ℤ := fun j =>
      (gSuperSubdiag q r k (q / 2) N.card (e + c) (pLinC r c) [q / 4, q / 3] j : ℤ) -
        2 * ((pLinC r c (k - j + 1) : ℤ) - (N.card : ℤ))
    rp * (∑ t ∈ range m2, f (k - t)) ≤
      rp * (k : ℤ) * (rp - 3 + 2 * (e : ℤ)) + 2 * rp + 2 * (e : ℤ) - 2 := by
  intro rp N f
  set b := q / 2
  set d1 := q / 4
  set d2 := q / 3
  have hsafe : (N.card - 1) / q ≤ e + c := by
    rw [hc_eq]; exact pLinC_safe (by omega) hqr (by rw [← hc_eq]; exact hNcard)
  have hrel_nat := closed_layer_super_relV_sum_subdiag (L := bfs D V u) (q := q) (r := r) (k := k)
    (b := b) (loss := e + c) (P := pLinC r c) (ds := [d1, d2])
    free (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    (fun i hi1 _ v hv y hy => puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
    (fun v hv => (reg v hv).ge) (pLinC_mono r c) (fun v hv s hs => low v hv s (by omega))
    hshort hNpos hnq hsafe (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> omega)
  have hrel : ∑ j ∈ Icc 1 k, ((bfs D V u j).card : ℤ) *
        (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] j : ℤ) ≤
      (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) * ((((Icc 1 k).biUnion (bfs D V u)).card : ℤ) - 1) := by
    have h1 : 1 ≤ ((Icc 1 k).biUnion (bfs D V u)).card := by
      have : pLinC r c k ≤ (puncture D V u k).card := low u hu k (by omega)
      have : 1 ≤ pLinC r c k := by unfold pLinC; rw [ite_eq_right (by omega)]; omega
      exact this.trans ‹_›
    have hZ : ((∑ j ∈ Icc 1 k, (bfs D V u j).card *
        gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] j : ℕ) : ℤ) ≤
        ((((Icc 1 k).biUnion (bfs D V u)).card * (((Icc 1 k).biUnion (bfs D V u)).card - 1) : ℕ) : ℤ) := by
      exact_mod_cast hrel_nat
    push_cast [Nat.cast_sub h1] at hZ
    exact hZ
  have habel := abel_antitone_lower (L := bfs D V u) (P := pLinC r c)
    (g := fun j => (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] j : ℤ))
    (k := k) (x := x) (by omega) (pLinC_zero r c) (fun a _ b' _ hne => bfs_disj a b' hne)
    (fun j _ hjk => low u hu j (by omega)) hUcard
    (fun j _ hjk => by exact_mod_cast gSuperSubdiag_antitone_j (pLinC_mono r c) (by omega) (Nat.le_succ j))
  have hrhs := pLinC_abel_rhs (r := r) (c := c) (k := k) (e := e) (x := x) (nCard := N.card)
    (by omega) (by omega) hNcard
  dsimp only at hrhs
  have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = (pLinC r c k : ℤ) + (x : ℤ) := by
    exact_mod_cast hUcard
  rw [hUZ] at hrel
  -- Split `g` into `f + 2 * (P(k - j + 1) - N.card)`!
  have hsplit : (∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) *
        (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] j : ℤ)) +
      (x : ℤ) * (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] k : ℤ) =
      ((∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * f j) + (x : ℤ) * f k) +
      ((∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) *
        (2 * ((pLinC r c (k - j + 1) : ℤ) - (N.card : ℤ)))) +
        (x : ℤ) * (2 * ((pLinC r c 1 : ℤ) - (N.card : ℤ)))) := by
    have h1 : ∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) *
        (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] j : ℤ) =
        (∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * f j) +
        ∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) *
          (2 * ((pLinC r c (k - j + 1) : ℤ) - (N.card : ℤ))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => by dsimp only [f]; ring
    have h2 : (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] k : ℤ) =
        f k + 2 * ((pLinC r c 1 : ℤ) - (N.card : ℤ)) := by
      dsimp only [f]; rw [Nat.sub_self, Nat.zero_add]; ring
    rw [h1, h2]; ring
  -- Absorb `x * (x - 1) + 2 * (N - r) * x ≤ x * f k` and drop `- (c - 1) * (...) ≤ 0`!
  have hc_drop : 0 ≤ ((c : ℤ) - 1) * (2 * rp * ((k : ℤ) - 1) - 2 * (e : ℤ) + (c : ℤ) + 2) := by
    have h1 : (0 : ℤ) ≤ (c : ℤ) - 1 := by omega
    have h2 : (0 : ℤ) ≤ 2 * rp * ((k : ℤ) - 1) - 2 * (e : ℤ) + (c : ℤ) + 2 := by
      have : (2 : ℤ) * rp ≤ 2 * rp * ((k : ℤ) - 1) := by nlinarith [show (1 : ℤ) ≤ (k : ℤ) - 1 by omega]
      dsimp only [rp] at *; omega
    exact mul_nonneg h1 h2
  have hx_absorb : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - (r : ℤ)) * (x : ℤ) ≤ (x : ℤ) * f k := by
    have hfk_eq : f k = (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] k : ℤ) -
        2 * ((pLinC r c 1 : ℤ) - (N.card : ℤ)) := by
      dsimp only [f]; rw [Nat.sub_self, Nat.zero_add]
    have hlin : ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - (r : ℤ)) ≤ 2 * rp := by
      have hNxZ : (N.card : ℤ) + (x : ℤ) = rp + (e : ℤ) := by dsimp only [N, rp]; exact_mod_cast hNcard
      have hrZ : (r : ℤ) = rp + (c : ℤ) := by dsimp only [rp]; rw [Nat.cast_sub (by omega)]; ring
      dsimp only [rp] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (hlin.trans (hfk_eq ▸ hfk_ge)) (Nat.cast_nonneg x)
    linarith
  have hsum_all : ∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * f j ≤
      rp * (k : ℤ) * (rp - 3 + 2 * (e : ℤ)) + 2 * rp + 2 * (e : ℤ) - 2 := by
    linarith only [hrel, habel, hsplit, hrhs, hc_drop, hx_absorb]
  -- Nonnegativity of `f j` on all `j ∈ Icc 1 k` (since `t + 1 ≤ k < b ≤ q - b`)!
  have hf_nn : ∀ j ∈ Icc 1 k, 0 ≤ f j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hell_ge : ∀ R, k - j + 1 ≤ R →
        ((pLinC r c (k - j + 1) : ℤ) - (N.card : ℤ)) ≤ (ellTrue r k R N.card (e + c) (pLinC r c) j : ℤ) := by
      intro R hR
      unfold ellTrue; dsimp only
      have hnot : ¬ R ≤ k - j := by omega
      rw [ite_eq_right hnot, ite_eq_left hR]
      have h1 : pLinC r c (k - j + 1) - N.card ≤
          if k - j + 2 ≤ R then
            max (max (pLinC r c (k - j)) (pLinC r c (k - j + 1) - N.card))
              (pLinC r c (k - j + 2) + (e + c) + 1 - r - N.card)
          else max (pLinC r c (k - j)) (pLinC r c (k - j + 1) - N.card) := by
        split_ifs
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _
      have hsub : (pLinC r c (k - j + 1) : ℤ) - (N.card : ℤ) ≤ ((pLinC r c (k - j + 1) - N.card : ℕ) : ℤ) := by
        by_cases hle : N.card ≤ pLinC r c (k - j + 1)
        · rw [Nat.cast_sub hle]
        · omega
      exact hsub.trans (by exact_mod_cast h1)
    have hqb := hell_ge (q - b) (by omega)
    have hb  := hell_ge b (by omega)
    dsimp only [f]; unfold gSuperSubdiag
    have hm1 : (ellTrue r k (q - b) N.card (e + c) (pLinC r c) j : ℤ) ≤
        (max (ellTrue r k (q - b) N.card (e + c) (pLinC r c) j)
             (deltaMaxSubdiagR q r k (q - b) N.card (e + c) (pLinC r c) [d1, d2] j) : ℤ) := by
      exact_mod_cast le_max_left _ _
    have hm2 : (ellTrue r k b N.card (e + c) (pLinC r c) j : ℤ) ≤
        (max (ellTrue r k b N.card (e + c) (pLinC r c) j)
             (deltaMaxSubdiagR q r k b N.card (e + c) (pLinC r c) [d1, d2] j) : ℤ) := by
      exact_mod_cast le_max_left _ _
    push_cast; linarith
  -- Restrict `Icc 1 k` to `Icc (k + 1 - m2) k` and reindex `t = k - j ∈ range m2`!
  have hsub_sum : rp * (∑ t ∈ range m2, f (k - t)) ≤
      ∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * f j := by
    have hreindex : ∑ t ∈ range m2, rp * f (k - t) = ∑ j ∈ Icc (k + 1 - m2) k, rp * f j := by
      refine sum_nbij (fun t => k - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_range] at ht; simp only [mem_Icc]; omega
      · intro t1 ht1 t2 ht2 heq; simp only [mem_coe, mem_range] at ht1 ht2; dsimp only at heq; omega
      · intro j hj; simp only [mem_coe, mem_Icc] at hj
        exact ⟨k - j, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro _ _; rfl
    rw [mul_sum, hreindex]
    have hsub_set : Icc (k + 1 - m2) k ⊆ Icc 1 k := fun j hj => by
      simp only [mem_Icc] at hj ⊢; omega
    calc ∑ j ∈ Icc (k + 1 - m2) k, rp * f j
        ≤ ∑ j ∈ Icc (k + 1 - m2) k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * f j := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (pLinC_diff_ge (by omega) (by have := (mem_Icc.mp (hsub_set hj)).1; omega))
            (hf_nn j (hsub_set hj))
      _ ≤ ∑ j ∈ Icc 1 k, ((pLinC r c j : ℤ) - (pLinC r c (j - 1) : ℤ)) * f j := by
          refine sum_le_sum_of_subset_of_nonneg hsub_set fun j hj _ =>
            mul_nonneg ((Nat.cast_nonneg _).trans (pLinC_diff_ge (by omega) (mem_Icc.mp hj).1))
              (hf_nn j hj)
  exact hsub_sum.trans hsum_all

/-- Pointwise `deltaSubdiagR` lower bound on `f (k - t)` for ANY `d ∈ ds`! -/
private theorem f_subdiag_ge_dp_pair {q r c k b nCard e x d t : ℕ} {ds : List ℕ}
    (_hcr : c ≤ r) (hd : d ∈ ds) (htk : t < k) (hNx : nCard + x = (r - c) + e) :
    (dpMonoSubdiag q r d (q - b) (pLinC r c) t : ℤ) + (dpMonoSubdiag q r d b (pLinC r c) t : ℤ) -
        2 * ((r - c : ℕ) : ℤ) * (t : ℤ) - 2 * (c : ℤ) -
        2 * ((billSubdiag q r (e + c) nCard d : ℤ) + (x : ℤ) - (e : ℤ)) ≤
      (gSuperSubdiag q r k b nCard (e + c) (pLinC r c) ds (k - t) : ℤ) -
        2 * ((pLinC r c (k - (k - t) + 1) : ℤ) - (nCard : ℤ)) := by
  have hksub : k - (k - t) = t := by omega
  have h1 : (dpMonoSubdiag q r d (q - b) (pLinC r c) t : ℤ) - (billSubdiag q r (e + c) nCard d : ℤ) ≤
      (max (ellTrue r k (q - b) nCard (e + c) (pLinC r c) (k - t))
           (deltaMaxSubdiagR q r k (q - b) nCard (e + c) (pLinC r c) ds (k - t)) : ℤ) := by
    have hdm := (deltaMaxSubdiagR_ge_mem (q := q) (r := r) (k := k) (R := q - b) (nCard := nCard)
      (loss := e + c) (P := pLinC r c) (j := k - t) hd).trans
      (le_max_right (ellTrue r k (q - b) nCard (e + c) (pLinC r c) (k - t)) _)
    unfold deltaSubdiagR at hdm; rw [hksub] at hdm
    have hdmZ : ((dpMonoSubdiag q r d (q - b) (pLinC r c) t - billSubdiag q r (e + c) nCard d : ℕ) : ℤ) ≤
        (max (ellTrue r k (q - b) nCard (e + c) (pLinC r c) (k - t))
             (deltaMaxSubdiagR q r k (q - b) nCard (e + c) (pLinC r c) ds (k - t)) : ℤ) := by
      exact_mod_cast hdm
    omega
  have h2 : (dpMonoSubdiag q r d b (pLinC r c) t : ℤ) - (billSubdiag q r (e + c) nCard d : ℤ) ≤
      (max (ellTrue r k b nCard (e + c) (pLinC r c) (k - t))
           (deltaMaxSubdiagR q r k b nCard (e + c) (pLinC r c) ds (k - t)) : ℤ) := by
    have hdm := (deltaMaxSubdiagR_ge_mem (q := q) (r := r) (k := k) (R := b) (nCard := nCard)
      (loss := e + c) (P := pLinC r c) (j := k - t) hd).trans
      (le_max_right (ellTrue r k b nCard (e + c) (pLinC r c) (k - t)) _)
    unfold deltaSubdiagR at hdm; rw [hksub] at hdm
    have hdmZ : ((dpMonoSubdiag q r d b (pLinC r c) t - billSubdiag q r (e + c) nCard d : ℕ) : ℤ) ≤
        (max (ellTrue r k b nCard (e + c) (pLinC r c) (k - t))
             (deltaMaxSubdiagR q r k b nCard (e + c) (pLinC r c) ds (k - t)) : ℤ) := by
      exact_mod_cast hdm
    omega
  have hp_eq : (pLinC r c (k - (k - t) + 1) : ℤ) = ((r - c : ℕ) : ℤ) * ((t : ℤ) + 1) + (c : ℤ) := by
    rw [hksub]; unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring
  have hNxZ : (nCard : ℤ) + (x : ℤ) = ((r - c : ℕ) : ℤ) + (e : ℤ) := by exact_mod_cast hNx
  unfold gSuperSubdiag; push_cast
  linarith

/-- Helper: `3 * (A_a + A_b) ≤ (5 * q + 19) * s` for `c = 1, d2 = q / 3, s = d2 - 1, 39 ≤ q`. -/
private theorem phi_X19_bound {q : ℕ} (hq39 : 39 ≤ q) :
    let d2 := q / 3
    let s : ℤ := ((d2 - 1 : ℕ) : ℤ)
    (6 * (q : ℤ)) * (2 * s ^ 2 + (4 - (q : ℤ)) * s + 2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ)) ≤
      2 * s * ((q : ℤ) * (5 * (q : ℤ) + 19)) := by
  intro d2 s
  set r3 : ℤ := (q : ℤ) - 3 * (d2 : ℤ)
  have hr3 : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by dsimp only [r3, d2]; omega
  have hs_eq : 3 * s = (q : ℤ) - r3 - 3 := by dsimp only [s, r3, d2]; omega
  have hd2_eq : 3 * (d2 : ℤ) = (q : ℤ) - r3 := by dsimp only [r3]; ring
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hmul3 : 3 * (2 * s * ((q : ℤ) * (5 * (q : ℤ) + 19)) -
      (6 * (q : ℤ)) * (2 * s ^ 2 + (4 - (q : ℤ)) * s + 2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ))) =
      2 * (q : ℤ) * ((1 + 2 * r3) * (q : ℤ) - (19 + 2 * r3) * (r3 + 3) + 18) := by
    rw [hq1]
    have h1 : 9 * s ^ 2 = ((q : ℤ) - r3 - 3) ^ 2 := by
      linear_combination (3 * s + (q : ℤ) - r3 - 3) * hs_eq
    linear_combination 2 * (q : ℤ) * (5 * (q : ℤ) + 19) * hs_eq -
      4 * (q : ℤ) * h1 - 6 * (q : ℤ) * (4 - (q : ℤ)) * hs_eq -
      12 * (q : ℤ) * ((q : ℤ) - 1) * hd2_eq
  have hnn : 0 ≤ (1 + 2 * r3) * (q : ℤ) - (19 + 2 * r3) * (r3 + 3) + 18 := by
    rcases hr3 with h | h | h <;> rw [h] <;> omega
  have hpos : 0 ≤ 2 * (q : ℤ) * ((1 + 2 * r3) * (q : ℤ) - (19 + 2 * r3) * (r3 + 3) + 18) :=
    mul_nonneg (by omega) hnn
  linarith

/-- Helper: general-`c` `Φ`-parabola upper bound `X_gen = (5*q^2 + 8*q + 15*rp) / (6*q)` on Region 2
(`158 ≤ q`, `1 ≤ c`, `c * (q - 1) ≤ rp - 1`, `70 * c ≤ q`). -/
private theorem phi_Xgen_bound {q c rp : ℕ} (hq158 : 158 ≤ q) (hc1 : 1 ≤ c)
    (hcrp : c * (q - 1) ≤ rp - 1) (hcq : 70 * c ≤ q) :
    let d2 := q / 3
    let s : ℤ := ((d2 - c : ℕ) : ℤ)
    (6 * (q : ℤ)) * (2 * s ^ 2 + (4 - (q : ℤ)) * s + 2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ)) ≤
      2 * s * (5 * (q : ℤ) ^ 2 + 8 * (q : ℤ) + 15 * (rp : ℤ)) := by
  intro d2 s
  set r3 : ℤ := (q : ℤ) - 3 * (d2 : ℤ)
  have hr3 : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by dsimp only [r3, d2]; omega
  have hs_eq : 3 * s = (q : ℤ) - r3 - 3 * (c : ℤ) := by dsimp only [s, r3, d2]; omega
  have hd2_eq : 3 * (d2 : ℤ) = (q : ℤ) - r3 := by dsimp only [r3]; ring
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hsrp : (c : ℤ) * ((q : ℤ) - 1) ≤ (rp : ℤ) := by
    have : ((c * (q - 1) : ℕ) : ℤ) ≤ (rp : ℤ) := by exact_mod_cast (hcrp.trans (Nat.sub_le rp 1))
    rw [Nat.cast_mul, hq1] at this; exact this
  have hs_nn : 0 ≤ s := by dsimp only [s, d2]; omega
  have hstep1 : 2 * s * (5 * (q : ℤ) ^ 2 + 8 * (q : ℤ) + 15 * (c : ℤ) * ((q : ℤ) - 1)) ≤
      2 * s * (5 * (q : ℤ) ^ 2 + 8 * (q : ℤ) + 15 * (rp : ℤ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  suffices h : (6 * (q : ℤ)) * (2 * s ^ 2 + (4 - (q : ℤ)) * s + 2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ)) ≤
      2 * s * (5 * (q : ℤ) ^ 2 + 8 * (q : ℤ) + 15 * (c : ℤ) * ((q : ℤ) - 1)) from h.trans hstep1
  have hmul3 : 3 * (2 * s * (5 * (q : ℤ) ^ 2 + 8 * (q : ℤ) + 15 * (c : ℤ) * ((q : ℤ) - 1)) -
      (6 * (q : ℤ)) * (2 * s ^ 2 + (4 - (q : ℤ)) * s + 2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ))) =
      2 * (3 * (c : ℤ) * (q : ℤ) * ((q : ℤ) - 21 * (c : ℤ) - 9 * r3 - 1) +
        45 * (c : ℤ) ^ 2 + 15 * (c : ℤ) * r3 +
        2 * (q : ℤ) * ((q : ℤ) * r3 + (q : ℤ) - r3 ^ 2 - r3)) := by
    rw [hq1]
    have h1 : 9 * s ^ 2 = ((q : ℤ) - r3 - 3 * (c : ℤ)) ^ 2 := by
      linear_combination (3 * s + (q : ℤ) - r3 - 3 * (c : ℤ)) * hs_eq
    linear_combination 2 * (5 * (q : ℤ) ^ 2 + 8 * (q : ℤ) + 15 * (c : ℤ) * ((q : ℤ) - 1)) * hs_eq -
      4 * (q : ℤ) * h1 - 6 * (q : ℤ) * (4 - (q : ℤ)) * hs_eq -
      12 * (q : ℤ) * ((q : ℤ) - 1) * hd2_eq
  have h1 : 0 ≤ (q : ℤ) - 21 * (c : ℤ) - 9 * r3 - 1 := by rcases hr3 with h | h | h <;> rw [h] <;> omega
  have h2 : 0 ≤ (q : ℤ) * r3 + (q : ℤ) - r3 ^ 2 - r3 := by rcases hr3 with h | h | h <;> rw [h] <;> omega
  have h3 : 0 ≤ r3 := by rcases hr3 with h | h | h <;> rw [h] <;> omega
  have hpos : 0 ≤ 2 * (3 * (c : ℤ) * (q : ℤ) * ((q : ℤ) - 21 * (c : ℤ) - 9 * r3 - 1) +
      45 * (c : ℤ) ^ 2 + 15 * (c : ℤ) * r3 +
      2 * (q : ℤ) * ((q : ℤ) * r3 + (q : ℤ) - r3 ^ 2 - r3)) := by positivity
  linarith

/-- Helper: `Y_n * s ≤ D_xy * (rp - s)` for `Y_n = 6 * (3 * rp - q)`, `D_xy = 6 * q`, `s = q / 3 - c`. -/
private theorem phi_Y_bound {q c rp : ℕ} (_hq4 : 4 ≤ q) (hc1 : 1 ≤ c) (hcq : c < q / 3) (_hqrp : q ≤ rp) :
    let s : ℤ := ((q / 3 - c : ℕ) : ℤ)
    (6 * (3 * (rp : ℤ) - (q : ℤ))) * s ≤ (6 * (q : ℤ)) * ((rp : ℤ) - s) := by
  intro s
  have hs_le : 3 * s ≤ (q : ℤ) := by dsimp only [s]; omega
  have hrp0 : 0 ≤ (rp : ℤ) := Nat.cast_nonneg rp
  nlinarith

/-- Reusable summation of `1728 * q^2 * (f (k - t) - bonus)` over `Ico m1 m2` from a pointwise
quadratic lower bound `288 * q^2 * (f (k - t) - bonus) ≥ base288 - 576 * q^2 * rp * t - 4 * (X_n - Y_n * t)^2`! -/
private theorem sum_Ico_phi288_lower {m1 m2 : ℕ} {q rp base288 X_n Y_n : ℤ} {g : ℕ → ℤ}
    (hle : m1 ≤ m2)
    (hpt : ∀ t ∈ Ico m1 m2,
      base288 - 576 * q ^ 2 * rp * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2 ≤ 288 * q ^ 2 * g t) :
    let s0 : ℤ := (m2 : ℤ) - (m1 : ℤ)
    let s1 : ℤ := (m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)
    let s2 : ℤ := (m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
                  (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)
    6 * s0 * base288 - 1728 * q ^ 2 * rp * s1 - (24 * X_n ^ 2 * s0 - 24 * X_n * Y_n * s1 + 4 * Y_n ^ 2 * s2) ≤
      1728 * q ^ 2 * (∑ t ∈ Ico m1 m2, g t) := by
  intro s0 s1 s2
  have hsum := sum_le_sum hpt
  rw [← mul_sum] at hsum
  have hmul6 := mul_le_mul_of_nonneg_left hsum (by omega : (0 : ℤ) ≤ 6)
  have hcard : ((Ico m1 m2).card : ℤ) = s0 := by
    rw [Nat.card_Ico]; dsimp only [s0]; exact Nat.cast_sub hle
  have hlhs_expand : 6 * (∑ t ∈ Ico m1 m2,
        (base288 - 576 * q ^ 2 * rp * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2)) =
      6 * s0 * base288 - 1728 * q ^ 2 * rp * s1 -
        (24 * X_n ^ 2 * s0 - 24 * X_n * Y_n * s1 + 4 * Y_n ^ 2 * s2) := by
    have hrew : ∀ t ∈ Ico m1 m2,
        base288 - 576 * q ^ 2 * rp * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2 =
        (base288 - 4 * X_n ^ 2) + (8 * X_n * Y_n - 576 * q ^ 2 * rp) * (t : ℤ) + (-4 * Y_n ^ 2) * (t : ℤ) ^ 2 := by
      intro t _; ring
    rw [sum_congr rfl hrew, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hcard,
      ← mul_sum, ← mul_sum]
    have h1 := sum_Ico_linear_Z hle
    have h2 := sum_Ico_sq_Z hle
    dsimp only [s1, s2]
    linear_combination (3 * (8 * X_n * Y_n - 576 * q ^ 2 * rp)) * h1 + (-4 * Y_n ^ 2) * h2
  linarith

/-- General layer-2 BFS lower bound `r - c ≤ (bfs D V u 2).card` for ANY `r` with `c = (r - 1) / q`
and `c + 1 ≤ q`, via `above_diagonal_all` on `L1 = outN D V u`. -/
theorem bfs_layer2_ge_subdiag_gen {D : CH.Digraph} {V : Finset ℕ} {u q r c : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hr1 : 1 ≤ r) (hc_eq : c = (r - 1) / q) (hcq : c + 1 ≤ q)
    (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r) :
    r - c ≤ (bfs D V u 2).card := by
  by_contra! hlt
  let L1 := bfs D V u 1
  have hL1_card : L1.card = r := by
    dsimp only [L1]; rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
  have hL1_ne : L1.Nonempty := card_pos.mp (by omega)
  have hdeg : ∀ v ∈ L1, c + 1 ≤ (outN D L1 v).card := by
    intro v hv
    have hv1 : v ∈ puncture D V u 1 := by
      rw [puncture_succ, puncture_zero, empty_union]; exact hv
    have hsub : outN D V v ⊆ outN D L1 v ∪ bfs D V u 2 := by
      intro x hx
      have hx2 := puncture_step free hu hq2 hv1 hx
      rw [puncture_succ, puncture_succ, puncture_zero, empty_union] at hx2
      rcases mem_union.mp hx2 with h1 | h2
      · exact mem_union_left _ (mem_outN.mpr ⟨h1, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ h2
    have hc := (reg v (bfs_sub hu 1 hv)).symm ▸ (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hbig := above_diagonal_all hcq D L1 hL1_ne hdeg (free.mono_set (bfs_sub hu 1))
  have hlt_r : r - 1 < (c + 1) * q := by
    rw [hc_eq]; exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  rw [hL1_card, Nat.mul_comm] at hbig
  omega

/-- Reusable `t = 0` check `2 * rp ≤ f k` via `d2 = q / 3` (split cleanly into Case B vs Case C
so `d2^2` and `peelC` NEVER collide!). -/
private theorem pLinC_fk_ge_two_rp {q r c k nCard e x : ℕ} {X_n : ℤ}
    (hq12 : 12 ≤ q) (hqr : q + 2 ≤ r) (hc_eq : c = (r - 1) / q) (hc1 : 1 ≤ c) (hcr : c < r)
    (h2cd2 : 2 * c < q / 3) (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2) (he : e < r - c)
    (hNx : nCard + x = (r - c) + e) (hn1 : 1 ≤ nCard)
    (hX_ub : (6 * (q : ℤ)) * (2 * ((q / 3 - c : ℕ) : ℤ) ^ 2 + (4 - (q : ℤ)) * ((q / 3 - c : ℕ) : ℤ) +
        2 * ((q - 1 : ℕ) : ℤ) * ((q / 3 : ℕ) : ℤ)) ≤ 2 * ((q / 3 - c : ℕ) : ℤ) * X_n)
    (hB_ineq : 4 * X_n ^ 2 + 36 * (q : ℤ) ^ 2 + 576 * (q : ℤ) ^ 2 * (((r - c : ℕ) : ℤ) + (peelCap q (r - c + q / 3) : ℤ)) ≤
        576 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q / 3 : ℕ) : ℤ) - ((q / 3 : ℕ) : ℤ) ^ 2 +
          (c : ℤ) * (2 * ((q / 3 : ℕ) : ℤ) - (c : ℤ) - 1)))
    (hC_ineq : 4 * X_n ^ 2 + 36 * (q : ℤ) ^ 2 + 576 * (q : ℤ) ^ 2 * (2 * ((r - c : ℕ) : ℤ) + ((q / 3 : ℕ) : ℤ) +
          (peelCap q (2 * (r - c) - 1) : ℤ)) ≤
        576 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q / 3 : ℕ) : ℤ))) :
    2 * ((r - c : ℕ) : ℤ) ≤
      (gSuperSubdiag q r k (q / 2) nCard (e + c) (pLinC r c) [q / 4, q / 3] k : ℤ) -
        2 * ((pLinC r c 1 : ℤ) - (nCard : ℤ)) := by
  set rp := r - c
  set d2 := q / 3
  set b := q / 2
  set a := q - b
  have hft0 := f_subdiag_ge_dp_pair (q := q) (r := r) (c := c) (k := k) (b := b)
    (nCard := nCard) (e := e) (x := x) (d := d2) (t := 0) (ds := [q / 4, d2])
    (by omega) (by simp) (by omega) hNx
  simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero] at hft0
  have hM0 : rp * 0 + d2 ≤ q * d2 := by
    have : 1 ≤ q := by omega
    calc rp * 0 + d2 = 1 * d2 := by ring
      _ ≤ q * d2 := Nat.mul_le_mul_right d2 this
  have hcap_s : (d2 - c) * d2 ≤ q * d2 - (rp * 0 + d2) := by
    have hle : (d2 - c) * d2 + d2 ≤ q * d2 := by
      have h1 : (d2 - c) * d2 ≤ d2 * d2 := Nat.mul_le_mul_right d2 (Nat.sub_le _ _)
      have hd2_hi : d2 + 1 ≤ q := by dsimp only [d2]; omega
      have h2 : (d2 + 1) * d2 ≤ q * d2 := Nat.mul_le_mul_right d2 hd2_hi
      have h3 : d2 * d2 + d2 = (d2 + 1) * d2 := by ring
      omega
    omega
  have hAa_nn : (0 : ℤ) ≤ ((d2 - c : ℕ) : ℤ) * (((d2 - c : ℕ) : ℤ) + 2 - (a : ℤ)) +
      ((q - 1 : ℕ) : ℤ) * (d2 : ℤ) - ((rp : ℤ) - ((d2 - c : ℕ) : ℤ)) * (0 : ℤ) := by
    have hs_eq : ((d2 - c : ℕ) : ℤ) = (d2 : ℤ) - (c : ℤ) := Nat.cast_sub (by omega)
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
    have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
    have ha_hi : 2 * (a : ℤ) ≤ (q : ℤ) + 1 := by dsimp only [a, b]; omega
    have hq12Z : (12 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq12
    have h2cZ : 2 * (c : ℤ) < (d2 : ℤ) := by exact_mod_cast h2cd2
    have hc1Z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
    rw [hs_eq, hq1]; nlinarith only [hd2_lo, hd2_hi, ha_hi, hq12Z, h2cZ, hc1Z]
  have hY_lb := phi_Y_bound (q := q) (c := c) (rp := rp) (by omega) hc1 (by omega) (by
    have h1 : c * q ≤ r - 1 := by rw [hc_eq]; exact Nat.div_mul_le_self (r - 1) q
    by_cases hc1' : c = 1
    · omega
    · have : 2 * q ≤ r - 1 := (Nat.mul_le_mul_right q (by omega : 2 ≤ c)).trans h1
      omega)
  have hdp0 := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := c) (d := d2) (a := a) (b := b) (t := 0)
    (X_n := X_n) (Y_n := 6 * (3 * (rp : ℤ) - (q : ℤ))) (D_xy := 6 * (q : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hM0 hcap_s (by omega) hAa_nn hX_ub hY_lb
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hdp0
  have hq2pos : (0 : ℤ) < 288 * (q : ℤ) ^ 2 := by positivity
  suffices hsuf : 288 * (q : ℤ) ^ 2 * (2 * (rp : ℤ)) ≤
      288 * (q : ℤ) ^ 2 * ((gSuperSubdiag q r k b nCard (e + c) (pLinC r c) [q / 4, d2] k : ℤ) -
        2 * ((pLinC r c 1 : ℤ) - (nCard : ℤ))) from le_of_mul_le_mul_left hsuf hq2pos
  have hmul_ft0 := mul_le_mul_of_nonneg_left hft0 hq2pos.le
  by_cases hC_or : d2 ≤ e + c + 1 ∨ nCard + d2 ≤ r
  · have hC := billSubdiag_pLinC_C_le hc_eq hc1 hcr (by omega) hC_or he hNx hn1
    have hmul_C := mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
    have hdp0' : 288 * (q : ℤ) ^ 2 * (2 * (q : ℤ) * (d2 : ℤ)) - 4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 ≤
        288 * (q : ℤ) ^ 2 * ((dpMonoSubdiag q r d2 a (pLinC r c) 0 : ℤ) +
          (dpMonoSubdiag q r d2 b (pLinC r c) 0 : ℤ)) := by
      have e1 : 8 * (6 * (q : ℤ)) ^ 2 = 288 * (q : ℤ) ^ 2 := by ring
      have e2 : (6 * (q : ℤ)) ^ 2 = 36 * (q : ℤ) ^ 2 := by ring
      rw [e1, e2] at hdp0; exact hdp0
    have hkk : k - k + 1 = 1 := by omega
    rw [hkk] at hmul_ft0
    linarith only [hmul_ft0, hdp0', hmul_C, hC_ineq]
  · push Not at hC_or
    have hB := billSubdiag_pLinC_B_le (d := d2) (d_hi := d2) hc_eq hc1 hcr (by omega) hNx hn1 hC_or.2 (by omega)
    have hmul_B := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
    have hsub_sq : ((d2 - c : ℕ) : ℤ) ^ 2 = (d2 : ℤ) ^ 2 - 2 * (d2 : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by
      rw [Nat.cast_sub (by omega)]; ring
    have he2 : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2 * (e : ℤ) ^ 2 := by positivity
    rw [hsub_sq] at hmul_B
    have hdp0' : 288 * (q : ℤ) ^ 2 * (2 * (q : ℤ) * (d2 : ℤ)) - 4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 ≤
        288 * (q : ℤ) ^ 2 * ((dpMonoSubdiag q r d2 a (pLinC r c) 0 : ℤ) +
          (dpMonoSubdiag q r d2 b (pLinC r c) 0 : ℤ)) := by
      have e1 : 8 * (6 * (q : ℤ)) ^ 2 = 288 * (q : ℤ) ^ 2 := by ring
      have e2 : (6 * (q : ℤ)) ^ 2 = 36 * (q : ℤ) ^ 2 := by ring
      rw [e1, e2] at hdp0; exact hdp0
    have hkk : k - k + 1 = 1 := by omega
    rw [hkk] at hmul_ft0
    linarith only [hmul_ft0, hdp0', hmul_B, he2, hB_ineq]

/-- Helper: Stage-1 linear `d1 = q / 4` quad lower bound `8 * (q * (d1 - c) - 2 * (d1 - c)^2) ≥
(q - 3) * (q + 3) - 24 * c - 16 * c^2`. -/
private theorem stage1_d1_quad_lower {q c : ℕ} (_hq12 : 12 ≤ q) (hcd1 : c ≤ q / 4) :
    let d1 := q / 4
    (q : ℤ) ^ 2 - 9 - 24 * (c : ℤ) - 16 * (c : ℤ) ^ 2 ≤
      8 * ((q : ℤ) * ((d1 - c : ℕ) : ℤ) - 2 * ((d1 - c : ℕ) : ℤ) ^ 2) := by
  intro d1
  set r4 : ℤ := (q : ℤ) - 4 * (d1 : ℤ)
  have hr4 : r4 = 0 ∨ r4 = 1 ∨ r4 = 2 ∨ r4 = 3 := by dsimp only [r4, d1]; omega
  have hsub : ((d1 - c : ℕ) : ℤ) = (d1 : ℤ) - (c : ℤ) := Nat.cast_sub hcd1
  have hid : 8 * ((q : ℤ) * ((d1 : ℤ) - (c : ℤ)) - 2 * ((d1 : ℤ) - (c : ℤ)) ^ 2) =
      (q : ℤ) ^ 2 - r4 ^ 2 - 8 * (c : ℤ) * r4 - 16 * (c : ℤ) ^ 2 := by
    have : 4 * (d1 : ℤ) = (q : ℤ) - r4 := by dsimp only [r4]; ring
    nlinarith
  rw [hsub, hid]
  rcases hr4 with h | h | h | h <;> rw [h] <;> omega

set_option maxHeartbeats 1600000 in
/-- Unified `SuperRelV` contradiction core for `70 * r ^ 2 < q ^ 3` (ALL `q + 2 ≤ r`, BOTH `r ≤ 2 * q`
and `r > 2 * q`, covering Case B1, Case B2, and Case C on Region 1 and Region 2)! -/
private theorem pLinC_wedge70_step_core {D : CH.Digraph} {V : Finset ℕ} {u q r c k e x : ℕ}
    (hq74 : 74 ≤ q) (hqr : q + 2 ≤ r) (h70 : 70 * r ^ 2 < q ^ 3)
    (hc_eq : c = (r - 1) / q) (hc1 : 1 ≤ c) (hcr : c < r)
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2) (he : e < r - c)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLinC r c j ≤ (puncture D V v j).card)
    (hUcard : (puncture D V u k).card = pLinC r c k + x)
    (hNcard : (bfs D V u (k + 1)).card + x = (r - c) + e)
    (hNpos : 1 ≤ (bfs D V u (k + 1)).card)
    (hshort : (bfs D V u (k + 2)).card + (e + c) < r) :
    False := by
  set rp := r - c
  set d1 := q / 4
  set d2 := q / 3
  set b := q / 2
  set a := q - b
  set m1 := q * q / (16 * rp)
  set m2 := q * q / (6 * rp)
  set N := bfs D V u (k + 1)
  have hcrp : c * (q - 1) ≤ rp - 1 := by
    have h1 : c * q ≤ r - 1 := by rw [hc_eq]; exact Nat.div_mul_le_self (r - 1) q
    have h2 : c * q = c * (q - 1) + c := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      ring
    omega
  have h70c : 70 * c ≤ q := by
    have h1 : c * q ≤ r - 1 := by rw [hc_eq]; exact Nat.div_mul_le_self (r - 1) q
    have h2 : 70 * r ≤ q * q := by nlinarith only [hqr, h70]
    have h3 : 70 * c * q ≤ q * q := by
      calc 70 * c * q = 70 * (c * q) := by ring
        _ ≤ 70 * r := Nat.mul_le_mul_left 70 (by omega)
        _ ≤ q * q := h2
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hrp_lo : q + 1 ≤ rp := by
    by_cases hr2q : r ≤ 2 * q
    · have : c = 1 := by rw [hc_eq]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
      omega
    · omega
  have hrp_le_r : rp ≤ r := Nat.sub_le r c
  have h70rp : 70 * rp ^ 2 < q ^ 3 := by
    have hsq : rp ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hrp_le_r 2
    nlinarith only [h70, hsq]
  have h60rp : 60 * rp ≤ q * q := by nlinarith only [hqr, hrp_lo, h70rp]
  have hnq : N.card ≤ q * q := by
    have : N.card ≤ 2 * rp := by omega
    nlinarith only [h60rp, this]
  -- Step 1: Kill low depths `k < max 2 m2` via `pLinC_low_depth_kill` (`dL = q / 2`)!
  by_cases hlow_k : k < max 2 m2
  · have hm2_ge2 : 2 ≤ m2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [h60rp])
    have hk_le : k ≤ m2 := by omega
    have h6rpk : 6 * (rp * k) ≤ q * q := by
      have hmul : 6 * rp * m2 ≤ q * q := Nat.mul_div_le (q * q) (6 * rp)
      have hle : rp * k ≤ rp * m2 := Nat.mul_le_mul_left rp hk_le
      linarith
    refine pLinC_low_depth_kill (by omega) hqr hc_eq hc1 hcr free hu reg hk1 (by omega) he hUcard hNcard hNpos hnq hshort ?_ ?_ (by omega)
    · set qh : ℕ := q / 2
      have h1 : 2 * q * peelCap q (rp + qh) ≤ (rp + qh) * (rp + qh) - q * q :=
        peelCap_le_sq_sub (by omega) (by omega)
      have hsq : (qh - c) * (qh - c) ≤ qh * qh := Nat.mul_le_mul (by omega) (by omega)
      have hsub1 : q * q ≤ (rp + qh) * (rp + qh) := Nat.mul_le_mul (by omega) (by omega)
      zify [hsub1] at h1
      have h6 : (6 : ℤ) * ((rp : ℤ) * (k : ℤ)) ≤ (q : ℤ) ^ 2 := by
        have : (6 : ℤ) * ((rp : ℤ) * (k : ℤ)) ≤ (q : ℤ) * (q : ℤ) := by exact_mod_cast h6rpk
        linarith
      have hq2_lo : (q : ℤ) - 1 ≤ 2 * (qh : ℤ) := by dsimp only [qh]; omega
      have hq2_hi : 2 * (qh : ℤ) ≤ (q : ℤ) := by dsimp only [qh]; omega
      have h70Z : 70 * (rp : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by exact_mod_cast h70rp.le
      have h60Z : 60 * (rp : ℤ) ≤ (q : ℤ) ^ 2 := by
        have : 60 * (rp : ℤ) ≤ (q : ℤ) * (q : ℤ) := by exact_mod_cast h60rp
        linarith
      have h70cZ : 70 * (c : ℤ) ≤ (q : ℤ) := by exact_mod_cast h70c
      have hsqZ : 4 * ((qh - c : ℕ) : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by
        have h1' : ((qh - c : ℕ) : ℤ) ^ 2 ≤ (qh : ℤ) ^ 2 := by
          have : ((qh - c : ℕ) : ℤ) * ((qh - c : ℕ) : ℤ) ≤ (qh : ℤ) * (qh : ℤ) := by exact_mod_cast hsq
          linarith
        nlinarith only [h1', hq2_hi, show (0 : ℤ) ≤ (qh : ℤ) from Nat.cast_nonneg _]
      have hp_ub : 840 * (q : ℤ) * (peelCap q (rp + qh) : ℤ) ≤ 13 * (q : ℤ) ^ 3 - 315 * (q : ℤ) ^ 2 := by
        have ha : 420 * (rp : ℤ) ^ 2 ≤ 6 * (q : ℤ) ^ 3 := by linarith only [h70Z]
        have hb : 420 * ((rp : ℤ) * (q : ℤ)) ≤ 7 * (q : ℤ) ^ 3 := by
          have := mul_le_mul_of_nonneg_right h60Z (by positivity : (0 : ℤ) ≤ 7 * (q : ℤ))
          linarith
        have hc' : 420 * (rp : ℤ) * (qh : ℤ) ≤ 210 * (rp : ℤ) * (q : ℤ) := by
          have := mul_le_mul_of_nonneg_left hq2_hi (by positivity : (0 : ℤ) ≤ 210 * (rp : ℤ))
          linarith
        have hd : 420 * (qh : ℤ) ^ 2 ≤ 105 * (q : ℤ) ^ 2 := by
          have : 4 * (qh : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by
            nlinarith only [hq2_hi, show (0 : ℤ) ≤ (qh : ℤ) from Nat.cast_nonneg _]
          linarith
        have hpeel420 := mul_le_mul_of_nonneg_left h1 (by omega : (0 : ℤ) ≤ 420)
        have hexp : 420 * (((rp : ℤ) + (qh : ℤ)) * ((rp : ℤ) + (qh : ℤ)) - (q : ℤ) * (q : ℤ)) =
            420 * (rp : ℤ) ^ 2 + 2 * (420 * (rp : ℤ) * (qh : ℤ)) + 420 * (qh : ℤ) ^ 2 - 420 * (q : ℤ) ^ 2 := by ring
        linarith only [hpeel420, hexp, ha, hb, hc', hd]
      have hterm1 : 840 * (q : ℤ) * ((rp : ℤ) * (k : ℤ)) ≤ 140 * (q : ℤ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℤ) ≤ 140 * (q : ℤ))
        linarith
      have hterm2 : 840 * (q : ℤ) * (c : ℤ) ≤ 12 * (q : ℤ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h70cZ (by positivity : (0 : ℤ) ≤ 12 * (q : ℤ))
        linarith
      have hterm3 : 840 * (q : ℤ) * ((qh - c : ℕ) : ℤ) ^ 2 ≤ 210 * (q : ℤ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hsqZ (by positivity : (0 : ℤ) ≤ 210 * (q : ℤ))
        linarith
      have hrhs_lb : 420 * (q : ℤ) ^ 3 - 420 * (q : ℤ) ^ 2 ≤ 840 * (q : ℤ) * ((q : ℤ) * (qh : ℤ)) := by
        have := mul_le_mul_of_nonneg_left hq2_lo (by positivity : (0 : ℤ) ≤ 420 * (q : ℤ) ^ 2)
        linarith
      have hq74_cube : 117 * (q : ℤ) ^ 2 ≤ 57 * (q : ℤ) ^ 3 := by
        have : (117 : ℤ) ≤ 57 * (q : ℤ) := by omega
        have := mul_le_mul_of_nonneg_right this (sq_nonneg (q : ℤ))
        linarith
      have hmul840 : (840 * (q : ℤ)) * ((rp : ℤ) * (k : ℤ) + (c : ℤ) + ((qh - c : ℕ) : ℤ) * ((qh - c : ℕ) : ℤ) +
          (peelCap q (rp + qh) : ℤ)) ≤ (840 * (q : ℤ)) * ((q : ℤ) * (qh : ℤ)) := by
        have hsq_eq : ((qh - c : ℕ) : ℤ) * ((qh - c : ℕ) : ℤ) = ((qh - c : ℕ) : ℤ) ^ 2 := by ring
        rw [hsq_eq]; linarith only [hterm1, hterm2, hterm3, hp_ub, hrhs_lb, hq74_cube]
      have hgoalZ := le_of_mul_le_mul_left hmul840 (by omega : (0 : ℤ) < 840 * (q : ℤ))
      exact_mod_cast hgoalZ
    · set qh : ℕ := q / 2
      have h1 : 2 * q * peelCap q (2 * rp - 1) ≤ (2 * rp) * (2 * rp) - q * q :=
        (Nat.mul_le_mul_left (2 * q) (peelCap_mono (by omega : 2 * rp - 1 ≤ 2 * rp))).trans
          (peelCap_le_sq_sub (by omega) (by omega))
      have hsub1 : q * q ≤ (2 * rp) * (2 * rp) := Nat.mul_le_mul (by omega) (by omega)
      zify [hsub1] at h1
      have h6 : (6 : ℤ) * ((rp : ℤ) * (k : ℤ)) ≤ (q : ℤ) ^ 2 := by
        have : (6 : ℤ) * ((rp : ℤ) * (k : ℤ)) ≤ (q : ℤ) * (q : ℤ) := by exact_mod_cast h6rpk
        linarith
      have hq2_lo : (q : ℤ) - 1 ≤ 2 * (qh : ℤ) := by dsimp only [qh]; omega
      have hq2_hi : 2 * (qh : ℤ) ≤ (q : ℤ) := by dsimp only [qh]; omega
      have h70Z : 70 * (rp : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by exact_mod_cast h70rp.le
      have h60Z : 60 * (rp : ℤ) ≤ (q : ℤ) ^ 2 := by
        have : 60 * (rp : ℤ) ≤ (q : ℤ) * (q : ℤ) := by exact_mod_cast h60rp
        linarith
      have hterm1 : 420 * (q : ℤ) * ((rp : ℤ) * (k : ℤ)) ≤ 70 * (q : ℤ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℤ) ≤ 70 * (q : ℤ))
        linarith
      have hterm2 : 420 * (q : ℤ) * (2 * (rp : ℤ)) ≤ 14 * (q : ℤ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left h60Z (by positivity : (0 : ℤ) ≤ 14 * (q : ℤ))
        linarith
      have hterm3 : 420 * (q : ℤ) * (qh : ℤ) ≤ 210 * (q : ℤ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hq2_hi (by positivity : (0 : ℤ) ≤ 210 * (q : ℤ))
        linarith
      have hterm4 : 420 * (q : ℤ) * (peelCap q (2 * rp - 1) : ℤ) ≤ 12 * (q : ℤ) ^ 3 - 210 * (q : ℤ) ^ 2 := by
        have hpeel210 := mul_le_mul_of_nonneg_left h1 (by omega : (0 : ℤ) ≤ 210)
        have hexp : 210 * ((2 * (rp : ℤ)) * (2 * (rp : ℤ)) - (q : ℤ) * (q : ℤ)) =
            840 * (rp : ℤ) ^ 2 - 210 * (q : ℤ) ^ 2 := by ring
        linarith only [hpeel210, hexp, h70Z]
      have hrhs_lb : 210 * (q : ℤ) ^ 3 - 210 * (q : ℤ) ^ 2 ≤ 420 * (q : ℤ) * ((q : ℤ) * (qh : ℤ)) := by
        have := mul_le_mul_of_nonneg_left hq2_lo (by positivity : (0 : ℤ) ≤ 210 * (q : ℤ) ^ 2)
        linarith
      have hq74_cube : 210 * (q : ℤ) ^ 2 ≤ 114 * (q : ℤ) ^ 3 := by
        have : (210 : ℤ) ≤ 114 * (q : ℤ) := by omega
        have := mul_le_mul_of_nonneg_right this (sq_nonneg (q : ℤ))
        linarith
      have hmul420 : (420 * (q : ℤ)) * ((rp : ℤ) * (k : ℤ) + 2 * (rp : ℤ) + (qh : ℤ) +
          (peelCap q (2 * rp - 1) : ℤ)) ≤ (420 * (q : ℤ)) * ((q : ℤ) * (qh : ℤ)) := by
        linarith only [hterm1, hterm2, hterm3, hterm4, hrhs_lb, hq74_cube]
      have hgoalZ := le_of_mul_le_mul_left hmul420 (by omega : (0 : ℤ) < 420 * (q : ℤ))
      exact_mod_cast hgoalZ
  -- Step 2: `2 ≤ k` and `m2 ≤ k`! Shared Stage-1/Stage-2 preconditions and peeling bounds!
  have hk2 : 2 ≤ k := by omega
  have hm2k : m2 ≤ k := by omega
  have hm1_le_m2 : m1 ≤ m2 := Nat.div_le_div_left (by omega) (by omega)
  have hm1_loZ : (q : ℤ) ^ 2 - (16 * (rp : ℤ)) ≤ (16 * (rp : ℤ)) * (m1 : ℤ) := by
    have hlt : q * q < (16 * rp) * (m1 + 1) := Nat.lt_mul_div_succ (q * q) (by omega : 0 < 16 * rp)
    have hltZ : (q : ℤ) ^ 2 < 16 * (rp : ℤ) * ((m1 : ℤ) + 1) := by rw [sq]; exact_mod_cast hlt
    linarith only [hltZ]
  have hm1_hiZ : (16 * (rp : ℤ)) * (m1 : ℤ) ≤ (q : ℤ) ^ 2 := by
    have hle : 16 * rp * m1 ≤ q * q := Nat.mul_div_le (q * q) (16 * rp)
    rw [sq]; exact_mod_cast hle
  have hm2_loZ : (q : ℤ) ^ 2 - (6 * (rp : ℤ)) ≤ (6 * (rp : ℤ)) * (m2 : ℤ) := by
    have hlt : q * q < (6 * rp) * (m2 + 1) := Nat.lt_mul_div_succ (q * q) (by omega : 0 < 6 * rp)
    have hltZ : (q : ℤ) ^ 2 < 6 * (rp : ℤ) * ((m2 : ℤ) + 1) := by rw [sq]; exact_mod_cast hlt
    linarith only [hltZ]
  have hm2_hiZ : (6 * (rp : ℤ)) * (m2 : ℤ) ≤ (q : ℤ) ^ 2 := by
    have hle : 6 * rp * m2 ≤ q * q := Nat.mul_div_le (q * q) (6 * rp)
    rw [sq]; exact_mod_cast hle
  have h60Z_all : 60 * (rp : ℤ) ≤ (q : ℤ) ^ 2 := by rw [sq]; exact_mod_cast h60rp
  have hm2_20 : 3 * (q : ℤ) ^ 2 ≤ 20 * (rp : ℤ) * (m2 : ℤ) := by linarith only [hm2_loZ, h60Z_all]
  have hm2_pos : 1 ≤ m2 := by
    have hq2p : (0 : ℤ) < 3 * (q : ℤ) ^ 2 := by positivity
    have hpos : (0 : ℤ) < (20 * (rp : ℤ)) * (m2 : ℤ) := by linarith only [hm2_20, hq2p]
    have := pos_of_mul_pos_right hpos (by positivity)
    omega
  have hk_ubZ : 2 * (k : ℤ) ≤ (q : ℤ) - 3 := by omega
  have hrpk_q : 2 * ((rp : ℤ) * (k : ℤ) + 1) ≤ (rp : ℤ) * (q : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left hk_ubZ (Nat.cast_nonneg rp)
    have hrp1 : (1 : ℤ) ≤ (rp : ℤ) := by omega
    linarith only [h1, hrp1]
  have he_debt_B1 : 6 * (2 * ((rp : ℤ) * (k : ℤ) + 1) * (e : ℤ) - 2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2) ≤
      5 * (rp : ℤ) ^ 2 := by
    have hsq : (0 : ℤ) ≤ (2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) - ((rp : ℤ) * (k : ℤ) + 1)) ^ 2 := sq_nonneg _
    have h1 : 2 * (rp : ℤ) * (m2 : ℤ) * (2 * ((rp : ℤ) * (k : ℤ) + 1) * (e : ℤ) -
        2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2) ≤ ((rp : ℤ) * (k : ℤ) + 1) ^ 2 := by
      have hid : ((rp : ℤ) * (k : ℤ) + 1) ^ 2 -
          2 * (rp : ℤ) * (m2 : ℤ) * (2 * ((rp : ℤ) * (k : ℤ) + 1) * (e : ℤ) -
          2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2) =
          (2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) - ((rp : ℤ) * (k : ℤ) + 1)) ^ 2 := by ring
      linarith only [hsq, hid]
    have h2 : 4 * ((rp : ℤ) * (k : ℤ) + 1) ^ 2 ≤ (rp : ℤ) ^ 2 * (q : ℤ) ^ 2 := by
      have h0 : (0 : ℤ) ≤ 2 * ((rp : ℤ) * (k : ℤ) + 1) := by positivity
      have hsq2 := mul_le_mul hrpk_q hrpk_q h0 (by positivity)
      have eL : 2 * ((rp : ℤ) * (k : ℤ) + 1) * (2 * ((rp : ℤ) * (k : ℤ) + 1)) = 4 * ((rp : ℤ) * (k : ℤ) + 1) ^ 2 := by ring
      have eR : (rp : ℤ) * (q : ℤ) * ((rp : ℤ) * (q : ℤ)) = (rp : ℤ) ^ 2 * (q : ℤ) ^ 2 := by ring
      linarith only [hsq2, eL, eR]
    have h3 : 3 * ((rp : ℤ) ^ 2 * (q : ℤ) ^ 2) ≤ 20 * (rp : ℤ) ^ 3 * (m2 : ℤ) := by
      have := mul_le_mul_of_nonneg_left hm2_20 (sq_nonneg (rp : ℤ))
      linarith
    have hcomb : (12 * (rp : ℤ) * (m2 : ℤ)) * (6 * (2 * ((rp : ℤ) * (k : ℤ) + 1) * (e : ℤ) -
        2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2)) ≤ (12 * (rp : ℤ) * (m2 : ℤ)) * (5 * (rp : ℤ) ^ 2) := by
      have eL : (12 * (rp : ℤ) * (m2 : ℤ)) * (6 * (2 * ((rp : ℤ) * (k : ℤ) + 1) * (e : ℤ) -
          2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2)) =
          36 * (2 * (rp : ℤ) * (m2 : ℤ) * (2 * ((rp : ℤ) * (k : ℤ) + 1) * (e : ℤ) -
          2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2)) := by ring
      have eR : (12 * (rp : ℤ) * (m2 : ℤ)) * (5 * (rp : ℤ) ^ 2) = 3 * (20 * (rp : ℤ) ^ 3 * (m2 : ℤ)) := by ring
      linarith only [h1, h2, h3, eL, eR]
    exact le_of_mul_le_mul_left hcomb (mul_pos (mul_pos (by omega : (0 : ℤ) < 12) (by omega)) (by omega))
  have hs1_cap : ∀ t < m1, rp * t + d1 + (a - (t + 1)) * (d1 - c) + (d1 - c - 1) * d1 ≤ q * d1 := by
    intro t ht
    have h16 : 16 * rp ≤ q * q := by linarith only [h60rp]
    have hrpt : 16 * rp * t ≤ q * q - 16 * rp := by
      have hmul : 16 * rp * (t + 1) ≤ q * q := (Nat.mul_le_mul_left (16 * rp) ht).trans (Nat.mul_div_le _ _)
      have : 16 * rp * (t + 1) = 16 * rp * t + 16 * rp := by ring
      omega
    have ht_lt : t + 1 ≤ a := by omega
    have h1_lo : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
    have h1_hi : 4 * (d1 : ℤ) ≤ (q : ℤ) := by dsimp only [d1]; omega
    have h2 : 2 * (a : ℤ) ≤ (q : ℤ) + 1 := by dsimp only [a, b]; omega
    have hhr : 16 * (rp : ℤ) * (t : ℤ) ≤ (q : ℤ) ^ 2 - 16 * (rp : ℤ) := by
      have hZ : (16 * (rp : ℤ)) * (t : ℤ) ≤ (q : ℤ) * (q : ℤ) - 16 * (rp : ℤ) := by
        zify [h16] at hrpt; exact hrpt
      linarith only [hZ, sq (q : ℤ)]
    have hgoalZ : (rp : ℤ) * (t : ℤ) + (d1 : ℤ) + ((a - (t + 1) : ℕ) : ℤ) * ((d1 - c : ℕ) : ℤ) +
        ((d1 - c - 1 : ℕ) : ℤ) * (d1 : ℤ) ≤ (q : ℤ) * (d1 : ℤ) := by
      rw [Nat.cast_sub ht_lt, Nat.cast_sub (by omega : c ≤ d1), Nat.cast_sub (by omega : 1 ≤ d1 - c),
        Nat.cast_sub (by omega : c ≤ d1)]
      push_cast
      have h70cZ : 70 * (c : ℤ) ≤ (q : ℤ) := by exact_mod_cast h70c
      have hct : (0 : ℤ) ≤ (c : ℤ) * (t : ℤ) := by positivity
      have hd1t : (0 : ℤ) ≤ (d1 : ℤ) * (t : ℤ) := by positivity
      have hq74Z : (74 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq74
      have hrpZ : (q : ℤ) + 1 ≤ (rp : ℤ) := by exact_mod_cast hrp_lo
      have hc1Z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
      nlinarith only [h1_lo, h1_hi, h2, hhr, h70cZ, hct, hd1t, hq74Z, hrpZ, hc1Z]
    exact_mod_cast hgoalZ
  have hphi_M0 : ∀ t < m2, rp * t + d2 ≤ q * d2 := by
    intro t ht
    have h6t : 6 * (rp * t) ≤ q * q := by
      have := (Nat.mul_le_mul_left (6 * rp) (by omega : t ≤ m2)).trans (Nat.mul_div_le _ _)
      linarith
    have hd2_lo : q ≤ 3 * d2 + 2 := by dsimp only [d2]; omega
    have hd2_hi : 3 * d2 ≤ q := by dsimp only [d2]; omega
    nlinarith only [h6t, hd2_lo, hd2_hi, hq74]
  have hphi_cap_s : ∀ t < m2, (d2 - c) * d2 ≤ q * d2 - (rp * t + d2) := by
    intro t ht
    have h6t : 6 * (rp * t) ≤ q * q := by
      have := (Nat.mul_le_mul_left (6 * rp) (by omega : t ≤ m2)).trans (Nat.mul_div_le _ _)
      linarith
    have hd2_lo : q ≤ 3 * d2 + 2 := by dsimp only [d2]; omega
    have hd2_hi : 3 * d2 ≤ q := by dsimp only [d2]; omega
    have hle : (d2 - c) * d2 + (rp * t + d2) ≤ q * d2 := by
      have hsub : (d2 - c) * d2 ≤ d2 * d2 := Nat.mul_le_mul_right d2 (Nat.sub_le _ _)
      nlinarith only [h6t, hd2_lo, hd2_hi, hsub, hq74]
    omega
  have hphi_Aa_nn : ∀ t < m2, (0 : ℤ) ≤ ((d2 - c : ℕ) : ℤ) * (((d2 - c : ℕ) : ℤ) + 2 - (a : ℤ)) +
      ((q - 1 : ℕ) : ℤ) * (d2 : ℤ) - ((rp : ℤ) - ((d2 - c : ℕ) : ℤ)) * (t : ℤ) := by
    intro t ht
    have h6t : 6 * (rp : ℤ) * (t : ℤ) ≤ (q : ℤ) ^ 2 := by
      have : 6 * rp * t ≤ q * q := (Nat.mul_le_mul_left (6 * rp) (by omega : t ≤ m2)).trans (Nat.mul_div_le _ _)
      rw [sq]; exact_mod_cast this
    have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
    have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
    have ha_hi : 2 * (a : ℤ) ≤ (q : ℤ) + 1 := by dsimp only [a, b]; omega
    have hs_eq : ((d2 - c : ℕ) : ℤ) = (d2 : ℤ) - (c : ℤ) := Nat.cast_sub (by omega)
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have h70cZ : 70 * (c : ℤ) ≤ (q : ℤ) := by exact_mod_cast h70c
    have hst : (0 : ℤ) ≤ ((d2 : ℤ) - (c : ℤ)) * (t : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg t)
    have hq74Z : (74 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq74
    have hc1Z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
    rw [hs_eq, hq1]; nlinarith only [h6t, hd2_lo, hd2_hi, ha_hi, h70cZ, hst, hq74Z, hc1Z]
  have hY_lb : (6 * (3 * (rp : ℤ) - (q : ℤ))) * ((d2 - c : ℕ) : ℤ) ≤
      (6 * (q : ℤ)) * ((rp : ℤ) - ((d2 - c : ℕ) : ℤ)) :=
    phi_Y_bound (by omega) hc1 (by omega) (by omega)
  have hpeel1_Z : 32 * (q : ℤ) * (peelCap q (rp + d1) : ℤ) ≤ (4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2 := by
    have h1 := peelCap_le_sq_sub (q := q) (M := rp + d1) (by omega) (by omega)
    have hsub : q * q ≤ (rp + d1) * (rp + d1) := Nat.mul_le_mul (by omega) (by omega)
    zify [hsub] at h1
    have hd1_hi : 4 * (d1 : ℤ) ≤ (q : ℤ) := by dsimp only [d1]; omega
    have hsq : 16 * ((rp : ℤ) + (d1 : ℤ)) ^ 2 ≤ (4 * (rp : ℤ) + (q : ℤ)) ^ 2 := by
      have hlin : 4 * ((rp : ℤ) + (d1 : ℤ)) ≤ 4 * (rp : ℤ) + (q : ℤ) := by linarith only [hd1_hi]
      have hnn : (0 : ℤ) ≤ 4 * ((rp : ℤ) + (d1 : ℤ)) := by positivity
      have := mul_le_mul hlin hlin hnn (by positivity)
      linarith
    have h1' : 32 * (q : ℤ) * (peelCap q (rp + d1) : ℤ) ≤ 16 * ((rp : ℤ) + (d1 : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2 := by
      linarith only [h1, show ((rp : ℤ) + (d1 : ℤ)) ^ 2 = ((rp : ℤ) + (d1 : ℤ)) * ((rp : ℤ) + (d1 : ℤ)) by ring,
        sq (q : ℤ)]
    linarith only [h1', hsq]
  have hpeel2_Z : 18 * (q : ℤ) * (peelCap q (rp + d2) : ℤ) ≤ (3 * (rp : ℤ) + (q : ℤ)) ^ 2 - 9 * (q : ℤ) ^ 2 := by
    have h1 := peelCap_le_sq_sub (q := q) (M := rp + d2) (by omega) (by omega)
    have hsub : q * q ≤ (rp + d2) * (rp + d2) := Nat.mul_le_mul (by omega) (by omega)
    zify [hsub] at h1
    have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
    have hsq : 9 * ((rp : ℤ) + (d2 : ℤ)) ^ 2 ≤ (3 * (rp : ℤ) + (q : ℤ)) ^ 2 := by
      have hlin : 3 * ((rp : ℤ) + (d2 : ℤ)) ≤ 3 * (rp : ℤ) + (q : ℤ) := by linarith only [hd2_hi]
      have hnn : (0 : ℤ) ≤ 3 * ((rp : ℤ) + (d2 : ℤ)) := by positivity
      have := mul_le_mul hlin hlin hnn (by positivity)
      linarith
    have h1' : 18 * (q : ℤ) * (peelCap q (rp + d2) : ℤ) ≤ 9 * ((rp : ℤ) + (d2 : ℤ)) ^ 2 - 9 * (q : ℤ) ^ 2 := by
      linarith only [h1, show ((rp : ℤ) + (d2 : ℤ)) ^ 2 = ((rp : ℤ) + (d2 : ℤ)) * ((rp : ℤ) + (d2 : ℤ)) by ring,
        sq (q : ℤ)]
    linarith only [h1', hsq]
  have hpeelC_Z : 2 * (q : ℤ) * (peelCap q (2 * rp - 1) : ℤ) ≤ 4 * (rp : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
    have h1 := (Nat.mul_le_mul_left (2 * q) (peelCap_mono (by omega : 2 * rp - 1 ≤ 2 * rp))).trans
      (peelCap_le_sq_sub (q := q) (M := 2 * rp) (by omega) (by omega))
    have hsub : q * q ≤ (2 * rp) * (2 * rp) := Nat.mul_le_mul (by omega) (by omega)
    zify [hsub] at h1; linarith
  have hqd_d2 : ((q : ℤ) - 2) * (2 * (q : ℤ) + 2) ≤ 9 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2) := by
    set r3 : ℤ := (q : ℤ) - 3 * (d2 : ℤ)
    have hr3 : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by dsimp only [r3, d2]; omega
    have h1 : 9 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2) = 2 * (q : ℤ) ^ 2 - r3 * (q : ℤ) - r3 ^ 2 := by
      have hd : 3 * (d2 : ℤ) = (q : ℤ) - r3 := by dsimp only [r3]; ring
      linear_combination (3 * (q : ℤ) - 3 * (d2 : ℤ) - ((q : ℤ) - r3)) * hd
    rcases hr3 with h | h | h <;> rw [h] at h1 <;> linarith only [h1, show (74 : ℤ) ≤ (q : ℤ) by omega]
  have hc_gain_d2 : 2 * (q : ℤ) - 10 ≤ 3 * ((c : ℤ) * (2 * (d2 : ℤ) - (c : ℤ) - 1)) := by
    have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
    have h70cZ : 70 * (c : ℤ) ≤ (q : ℤ) := by exact_mod_cast h70c
    have h1 : (0 : ℤ) ≤ ((c : ℤ) - 1) * (2 * (d2 : ℤ) - 2 - (c : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have h2 : (c : ℤ) * (2 * (d2 : ℤ) - (c : ℤ) - 1) - (2 * (d2 : ℤ) - 2) =
        ((c : ℤ) - 1) * (2 * (d2 : ℤ) - 2 - (c : ℤ)) := by ring
    linarith only [hd2_lo, h1, h2]
  set f : ℕ → ℤ := fun j =>
    (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] j : ℤ) -
      2 * ((pLinC r c (k - j + 1) : ℤ) - (N.card : ℤ))
  set Y_n : ℤ := 6 * (3 * (rp : ℤ) - (q : ℤ))
  set base288_W : ℤ := 64 * (q : ℤ) ^ 2 * (((q : ℤ) - 2) * (2 * (q : ℤ) + 2) + 3 * (2 * (q : ℤ) - 10)) -
      32 * (q : ℤ) * ((3 * (rp : ℤ) + (q : ℤ)) ^ 2 - 9 * (q : ℤ) ^ 2) - 36 * (q : ℤ) ^ 2
  set base288_CW : ℤ := 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - 3 * (rp : ℤ) - (q : ℤ)) -
      288 * (q : ℤ) * (4 * (rp : ℤ) ^ 2 - (q : ℤ) ^ 2) - 36 * (q : ℤ) ^ 2
  -- Shared pointwise `Ico m1 m2` bound for Case B (`e + c + 2 ≤ d2 ∧ r < N.card + d2`) given ANY `hX_ub`!
  have hpt_B_of : ∀ {X_n : ℤ},
      (6 * (q : ℤ)) * (2 * ((d2 - c : ℕ) : ℤ) ^ 2 + (4 - (q : ℤ)) * ((d2 - c : ℕ) : ℤ) +
          2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ)) ≤ 2 * ((d2 - c : ℕ) : ℤ) * X_n →
      e + c + 2 ≤ d2 → r < N.card + d2 →
      ∀ t < m2,
        base288_W - 576 * (q : ℤ) ^ 2 * (rp : ℤ) * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2 ≤
          288 * (q : ℤ) ^ 2 * (f (k - t) - 2 * (e : ℤ) ^ 2) := by
    intro X_n hX_ub hed2 hNd2 t htm2
    have hft := f_subdiag_ge_dp_pair (q := q) (r := r) (c := c) (k := k) (b := b)
      (nCard := N.card) (e := e) (x := x) (d := d2) (t := t) (ds := [d1, d2])
      (by omega) (by simp) (by omega) hNcard
    have hdp := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := c) (d := d2) (a := a) (b := b) (t := t)
      (X_n := X_n) (Y_n := Y_n) (D_xy := 6 * (q : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hphi_M0 t htm2) (hphi_cap_s t htm2) (by omega) (hphi_Aa_nn t htm2) hX_ub hY_lb
    have hbillB := billSubdiag_pLinC_B_le hc_eq hc1 hcr hed2 hNcard hNpos hNd2 (by omega)
    have hmul_ft := mul_le_mul_of_nonneg_left hft (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ) ^ 2)
    have hmul_bB := mul_le_mul_of_nonneg_left hbillB (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
    have hsub_sq : ((d2 - c : ℕ) : ℤ) ^ 2 = (d2 : ℤ) ^ 2 - 2 * (d2 : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by
      rw [Nat.cast_sub (by omega)]; ring
    rw [hsub_sq] at hmul_bB
    have hmul_qd := mul_le_mul_of_nonneg_left hqd_d2 (by positivity : (0 : ℤ) ≤ 64 * (q : ℤ) ^ 2)
    have hmul_cg := mul_le_mul_of_nonneg_left hc_gain_d2 (by positivity : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2)
    have hmul_p2 := mul_le_mul_of_nonneg_left hpeel2_Z (by positivity : (0 : ℤ) ≤ 32 * (q : ℤ))
    dsimp only [f, base288_W]; linarith
  -- Shared pointwise `Ico 0 m2` bound for Case C (`d2 ≤ e + c + 1 ∨ N.card + d2 ≤ r`) given ANY `hX_ub`!
  have hpt_C_of : ∀ {X_n : ℤ},
      (6 * (q : ℤ)) * (2 * ((d2 - c : ℕ) : ℤ) ^ 2 + (4 - (q : ℤ)) * ((d2 - c : ℕ) : ℤ) +
          2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ)) ≤ 2 * ((d2 - c : ℕ) : ℤ) * X_n →
      (d2 ≤ e + c + 1 ∨ N.card + d2 ≤ r) →
      ∀ t < m2,
        base288_CW - 576 * (q : ℤ) ^ 2 * (rp : ℤ) * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2 ≤
          288 * (q : ℤ) ^ 2 * f (k - t) := by
    intro X_n hX_ub hC_or t htm2
    have hft := f_subdiag_ge_dp_pair (q := q) (r := r) (c := c) (k := k) (b := b)
      (nCard := N.card) (e := e) (x := x) (d := d2) (t := t) (ds := [d1, d2])
      (by omega) (by simp) (by omega) hNcard
    have hdp := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := c) (d := d2) (a := a) (b := b) (t := t)
      (X_n := X_n) (Y_n := Y_n) (D_xy := 6 * (q : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hphi_M0 t htm2) (hphi_cap_s t htm2) (by omega) (hphi_Aa_nn t htm2) hX_ub hY_lb
    have hbillC := billSubdiag_pLinC_C_le hc_eq hc1 hcr (by omega) hC_or he hNcard hNpos
    have hmul_ft := mul_le_mul_of_nonneg_left hft (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ) ^ 2)
    have hmul_bC := mul_le_mul_of_nonneg_left hbillC (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
    have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
    have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
    have hmul_d2 : 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) ≤
        576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) := by
      have h1 : 192 * (q : ℤ) ^ 3 * ((q : ℤ) - 2) ≤ 192 * (q : ℤ) ^ 3 * (3 * (d2 : ℤ)) :=
        mul_le_mul_of_nonneg_left hd2_lo (by positivity)
      have h2 : 192 * (q : ℤ) ^ 2 * (3 * (d2 : ℤ)) ≤ 192 * (q : ℤ) ^ 2 * (q : ℤ) :=
        mul_le_mul_of_nonneg_left hd2_hi (by positivity)
      linarith
    have hmul_peel := mul_le_mul_of_nonneg_left hpeelC_Z (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ))
    dsimp only [f, base288_CW]; linarith
  -- Shared Case-B2 `e ≥ q / 8` and `rp * m2 * e ≥ 2 * (rp * k + 1)` helper!
  have hB2_e_bounds : d1 ≤ e + c + 1 →
      (q : ℤ) ^ 2 ≤ 64 * (e : ℤ) ^ 2 ∧ 2 * ((rp : ℤ) * (k : ℤ) + 1) * (e : ℤ) ≤ (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2 := by
    intro hed1
    have h8e : (q : ℤ) ≤ 8 * (e : ℤ) := by
      have hd1_lo : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
      have h70cZ : 70 * (c : ℤ) ≤ (q : ℤ) := by exact_mod_cast h70c
      omega
    have h64 : (q : ℤ) ^ 2 ≤ 64 * (e : ℤ) ^ 2 := by
      have hsq := mul_le_mul h8e h8e (by omega) (by omega)
      linarith only [hsq, sq (q : ℤ), sq (e : ℤ)]
    have hmul : 160 * ((rp : ℤ) * (m2 : ℤ) * (e : ℤ)) ≥ 160 * (2 * ((rp : ℤ) * (k : ℤ) + 1)) := by
      have h1 : (3 * (q : ℤ) ^ 2) * (q : ℤ) ≤ (20 * (rp : ℤ) * (m2 : ℤ)) * (8 * (e : ℤ)) :=
        mul_le_mul hm2_20 h8e (by positivity) (by positivity)
      have h2 : 180 * (rp : ℤ) * (q : ℤ) ≤ 3 * (q : ℤ) ^ 2 * (q : ℤ) := by
        have := mul_le_mul_of_nonneg_right h60Z_all (by positivity : (0 : ℤ) ≤ 3 * (q : ℤ))
        linarith
      have hrpq_nn : (0 : ℤ) ≤ (rp : ℤ) * (q : ℤ) := by positivity
      have h3 := mul_le_mul_of_nonneg_left hrpk_q (by omega : (0 : ℤ) ≤ 160)
      have e1 : 160 * ((rp : ℤ) * (m2 : ℤ) * (e : ℤ)) = 20 * (rp : ℤ) * (m2 : ℤ) * (8 * (e : ℤ)) := by ring
      linarith only [h1, h2, h3, hrpq_nn, e1]
    have hlin : 2 * ((rp : ℤ) * (k : ℤ) + 1) ≤ (rp : ℤ) * (m2 : ℤ) * (e : ℤ) := by linarith
    have habs := mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg e)
    exact ⟨h64, by linarith⟩
  -- Shared Case-C RHS upper bound `2 * (rhs_C) ≤ rp * (q - 3) * (3 * rp - 3) + 4 * rp - 4`!
  have hrhs_C2 : 2 * ((rp : ℤ) * (k : ℤ) * ((rp : ℤ) - 3 + 2 * (e : ℤ)) + 2 * (rp : ℤ) + 2 * (e : ℤ) - 2) ≤
      (rp : ℤ) * ((q : ℤ) - 3) * (3 * (rp : ℤ) - 3) + 4 * (rp : ℤ) - 4 := by
    have he_C : 2 * ((rp : ℤ) * (k : ℤ) + 1) * (e : ℤ) ≤ 2 * (rp : ℤ) ^ 2 * (k : ℤ) := by
      have he1 : (e : ℤ) ≤ (rp : ℤ) - 1 := by omega
      have h1 := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℤ) ≤ 2 * ((rp : ℤ) * (k : ℤ) + 1))
      have h2 : (0 : ℤ) ≤ 2 * (rp : ℤ) * ((k : ℤ) - 1) + 2 := by
        have : (0 : ℤ) ≤ (rp : ℤ) * ((k : ℤ) - 1) := mul_nonneg (by omega) (by omega)
        linarith only [this]
      linarith
    have hk_C : 2 * ((rp : ℤ) * (k : ℤ) * (3 * (rp : ℤ) - 3)) ≤ (rp : ℤ) * ((q : ℤ) - 3) * (3 * (rp : ℤ) - 3) := by
      have h1 := mul_le_mul_of_nonneg_right hk_ubZ (mul_nonneg (by omega : (0 : ℤ) ≤ (rp : ℤ)) (by omega : (0 : ℤ) ≤ 3 * (rp : ℤ) - 3))
      linarith
    linarith
  -- Shared Case-B2 RHS upper bound `2 * (rhs_B2) ≤ rp * (q - 3) * (rp - 3) + 4 * rp - 4`!
  have hrhs_B2 : 2 * ((rp : ℤ) * (k : ℤ) * ((rp : ℤ) - 3) + 2 * (rp : ℤ) - 2) ≤
      (rp : ℤ) * ((q : ℤ) - 3) * ((rp : ℤ) - 3) + 4 * (rp : ℤ) - 4 := by
    have h1 := mul_le_mul_of_nonneg_right hk_ubZ (mul_nonneg (by omega : (0 : ℤ) ≤ (rp : ℤ)) (by omega : (0 : ℤ) ≤ (rp : ℤ) - 3))
    linarith
  -- Step 3: Split into Region 1 (`2 * rp ≤ 3 * q`) vs Region 2 (`3 * q < 2 * rp`)!
  by_cases hreg1 : 2 * rp ≤ 3 * q
  · -- ==================== REGION 1: `2 * rp ≤ 3 * q`, `c = 1`, `X19` ====================
    have hr2q : r ≤ 2 * q := by omega
    have hc_is_1 : c = 1 := by rw [hc_eq]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have hrp_hi : (rp : ℤ) + 73 ≤ 2 * (q : ℤ) := by
      by_contra hgt
      have hq145 : q ≤ 145 := by omega
      have hr_ge : 2 * q - 71 ≤ r := by omega
      have hbad : q ^ 3 ≤ 70 * (2 * q - 71) ^ 2 := by
        zify [show 71 ≤ 2 * q by omega]
        have h1 : (0 : ℤ) ≤ ((q : ℤ) - 74) * (145 - (q : ℤ)) := mul_nonneg (by omega) (by omega)
        have hq74Z : (74 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq74
        have hq145Z : (q : ℤ) ≤ 145 := by exact_mod_cast hq145
        nlinarith only [h1, hq74Z, hq145Z]
      have hsq : (2 * q - 71) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr_ge 2
      omega
    have hX19_raw := phi_X19_bound (by omega : 39 ≤ q)
    have hX19 : (6 * (q : ℤ)) * (2 * ((d2 - c : ℕ) : ℤ) ^ 2 + (4 - (q : ℤ)) * ((d2 - c : ℕ) : ℤ) +
        2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ)) ≤ 2 * ((d2 - c : ℕ) : ℤ) * ((q : ℤ) * (5 * (q : ℤ) + 19)) := by
      simpa only [hc_is_1] using hX19_raw
    set X_n : ℤ := (q : ℤ) * (5 * (q : ℤ) + 19)
    have hfk_ge : 2 * (rp : ℤ) ≤
        (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] k : ℤ) -
          2 * ((pLinC r c 1 : ℤ) - (N.card : ℤ)) := by
      refine pLinC_fk_ge_two_rp (X_n := X_n) (by omega) hqr hc_eq hc1 hcr (by omega) hk1 hkq he hNcard hNpos hX19 ?_ ?_
      · have hmul_qd := mul_le_mul_of_nonneg_left hqd_d2 (by positivity : (0 : ℤ) ≤ 64 * (q : ℤ) ^ 2)
        have hmul_cg := mul_le_mul_of_nonneg_left hc_gain_d2 (by positivity : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2)
        have hmul_p2 := mul_le_mul_of_nonneg_left hpeel2_Z (by positivity : (0 : ℤ) ≤ 32 * (q : ℤ))
        set u : ℤ := (rp : ℤ) - (q : ℤ) - 1
        set w : ℤ := 2 * (q : ℤ) - (rp : ℤ) - 73
        have hu0 : 0 ≤ u := by dsimp only [u]; omega
        have hw0 : 0 ≤ w := by dsimp only [w]; omega
        have hqeq : (q : ℤ) = 74 + u + w := by dsimp only [u, w]; ring
        have hrpeq : (rp : ℤ) = (q : ℤ) + 1 + u := by dsimp only [u]; ring
        have hpos_r1B : (0 : ℤ) ≤ 64 * (q : ℤ) ^ 2 * (((q : ℤ) - 2) * (2 * (q : ℤ) + 2) + 3 * (2 * (q : ℤ) - 10)) -
            576 * (q : ℤ) ^ 2 * (rp : ℤ) - 32 * (q : ℤ) * ((3 * (rp : ℤ) + (q : ℤ)) ^ 2 - 9 * (q : ℤ) ^ 2) -
            4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 := by
          have heq : 64 * (q : ℤ) ^ 2 * (((q : ℤ) - 2) * (2 * (q : ℤ) + 2) + 3 * (2 * (q : ℤ) - 10)) -
              576 * (q : ℤ) ^ 2 * (rp : ℤ) - 32 * (q : ℤ) * ((3 * (rp : ℤ) + (q : ℤ)) ^ 2 - 9 * (q : ℤ) ^ 2) -
              4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 =
              28 * u ^ 4 + 112 * u ^ 3 * w + 5352 * u ^ 3 + 168 * u ^ 2 * w ^ 2 + 17976 * u ^ 2 * w +
              404680 * u ^ 2 + 112 * u * w ^ 3 + 19608 * u * w ^ 2 + 1051472 * u * w + 15820320 * u +
              28 * w ^ 4 + 6984 * w ^ 3 + 625480 * w ^ 2 + 23222688 * w + 283810720 := by
            dsimp only [X_n]; rw [hrpeq, hqeq]; ring
          rw [heq]; positivity
        linarith
      · have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
        have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
        have hmul_d2 : 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) ≤
            576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) := by
          have h1 : 192 * (q : ℤ) ^ 3 * ((q : ℤ) - 2) ≤ 192 * (q : ℤ) ^ 3 * (3 * (d2 : ℤ)) :=
            mul_le_mul_of_nonneg_left hd2_lo (by positivity)
          have h2 : 192 * (q : ℤ) ^ 2 * (3 * (d2 : ℤ)) ≤ 192 * (q : ℤ) ^ 2 * (q : ℤ) :=
            mul_le_mul_of_nonneg_left hd2_hi (by positivity)
          linarith
        have hmul_peel := mul_le_mul_of_nonneg_left hpeelC_Z (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ))
        set u : ℤ := (rp : ℤ) - (q : ℤ) - 1
        set w : ℤ := 2 * (q : ℤ) - (rp : ℤ) - 73
        have hu0 : 0 ≤ u := by dsimp only [u]; omega
        have hw0 : 0 ≤ w := by dsimp only [w]; omega
        have hqeq : (q : ℤ) = 74 + u + w := by dsimp only [u, w]; ring
        have hrpeq : (rp : ℤ) = (q : ℤ) + 1 + u := by dsimp only [u]; ring
        have hpos_r1C : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) -
            1152 * (q : ℤ) ^ 2 * (rp : ℤ) - 288 * (q : ℤ) * (4 * (rp : ℤ) ^ 2 - (q : ℤ) ^ 2) -
            4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 := by
          have heq : 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) -
              1152 * (q : ℤ) ^ 2 * (rp : ℤ) - 288 * (q : ℤ) * (4 * (rp : ℤ) ^ 2 - (q : ℤ) ^ 2) -
              4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 =
              92 * u ^ 4 + 368 * u ^ 3 * w + 19272 * u ^ 3 + 552 * u ^ 2 * w ^ 2 + 63576 * u ^ 2 * w +
              1674632 * u ^ 2 + 368 * u * w ^ 3 + 68184 * u * w ^ 2 + 4033552 * u * w + 74228544 * u +
              92 * w ^ 4 + 23880 * w ^ 3 + 2273672 * w ^ 2 + 93324096 * w + 1373339360 := by
            dsimp only [X_n]; rw [hrpeq, hqeq]; ring
          rw [heq]; positivity
        linarith
    have hmaster := pLinC_super_relV_sum_bound (by omega) hqr hc_eq hc1 hcr free hu reg hk2 hkq hm2k he
      low hUcard hNcard hNpos hnq hshort hfk_ge
    change (rp : ℤ) * (∑ t ∈ range m2, f (k - t)) ≤
      (rp : ℤ) * (k : ℤ) * ((rp : ℤ) - 3 + 2 * (e : ℤ)) + 2 * (rp : ℤ) + 2 * (e : ℤ) - 2 at hmaster
    -- 3-way split: Case C, Case B2, Case B1!
    by_cases hC_or : d2 ≤ e + c + 1 ∨ N.card + d2 ≤ r
    · -- Case C on Region 1!
      have hsum := sum_Ico_phi288_lower (Nat.zero_le m2) (fun t ht => hpt_C_of hX19 hC_or t (mem_Ico.mp ht).2)
      rw [Nat.Ico_zero_eq_range] at hsum
      simp only [Nat.cast_zero] at hsum
      have hcert := wedge70_C_R1_cert (q := q) (rp := rp) (m2 := m2) (by omega) (by omega) hrp_hi hm2_loZ hm2_hiZ
      have hmul_sum := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℤ) ≤ 1152 * (rp : ℤ) ^ 3)
      have hmul_mas := mul_le_mul_of_nonneg_left hmaster (by positivity : (0 : ℤ) ≤ 1990656 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
      have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_C2 (by positivity : (0 : ℤ) ≤ 995328 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
      have hpos : (0 : ℤ) < 1152 * (rp : ℤ) ^ 3 * (6 * ((m2 : ℤ) - 0) * base288_CW -
            1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) -
            (24 * X_n ^ 2 * ((m2 : ℤ) - 0) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) +
              4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - 0 * (0 - 1) * (2 * 0 - 1)))) -
          995328 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2 * ((rp : ℤ) * ((q : ℤ) - 3) * (3 * (rp : ℤ) - 3) + 4 * (rp : ℤ) - 4) := by
        convert hcert using 1; dsimp only [base288_CW, X_n, Y_n]; ring
      linarith
    · push Not at hC_or
      by_cases hB2 : d1 ≤ e + c + 1
      · -- Case B2 on Region 1!
        obtain ⟨h64e, he_abs⟩ := hB2_e_bounds hB2
        have hsum := sum_Ico_phi288_lower (Nat.zero_le m2)
          (fun t ht => hpt_B_of hX19 (by omega) hC_or.2 t (mem_Ico.mp ht).2)
        rw [Nat.Ico_zero_eq_range] at hsum
        simp only [Nat.cast_zero] at hsum
        have hsum_shift : ∑ t ∈ range m2, (f (k - t) - 2 * (e : ℤ) ^ 2) =
            (∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2 := by
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
        rw [hsum_shift] at hsum
        have h27 : 27 * (q : ℤ) ^ 4 * (m2 : ℤ) ≤ 1728 * (q : ℤ) ^ 2 * ((m2 : ℤ) * (e : ℤ) ^ 2) := by
          have := mul_le_mul_of_nonneg_left h64e (by positivity : (0 : ℤ) ≤ 27 * (q : ℤ) ^ 2 * (m2 : ℤ))
          linarith
        have hsum' : 6 * ((m2 : ℤ) - 0) * base288_W + 27 * (q : ℤ) ^ 4 * (m2 : ℤ) -
            1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) -
            (24 * X_n ^ 2 * ((m2 : ℤ) - 0) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) +
              4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - 0 * (0 - 1) * (2 * 0 - 1))) ≤
            1728 * (q : ℤ) ^ 2 * ((∑ t ∈ range m2, f (k - t)) - (m2 : ℤ) * (e : ℤ) ^ 2) := by
          have eS : 1728 * (q : ℤ) ^ 2 * ((∑ t ∈ range m2, f (k - t)) - (m2 : ℤ) * (e : ℤ) ^ 2) =
              1728 * (q : ℤ) ^ 2 * ((∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2) +
                1728 * (q : ℤ) ^ 2 * ((m2 : ℤ) * (e : ℤ) ^ 2) := by ring
          linarith only [hsum, h27, eS]
        have hmaster' : (rp : ℤ) * ((∑ t ∈ range m2, f (k - t)) - (m2 : ℤ) * (e : ℤ) ^ 2) ≤
            (rp : ℤ) * (k : ℤ) * ((rp : ℤ) - 3) + 2 * (rp : ℤ) - 2 := by linarith
        have hcert := wedge70_B2_R1_cert (q := q) (rp := rp) (m2 := m2) (by omega) (by omega) hrp_hi hm2_loZ hm2_hiZ
        have hmul_sum := mul_le_mul_of_nonneg_left hsum' (by positivity : (0 : ℤ) ≤ 1152 * (rp : ℤ) ^ 3)
        have hmul_mas := mul_le_mul_of_nonneg_left hmaster' (by positivity : (0 : ℤ) ≤ 1990656 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
        have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_B2 (by positivity : (0 : ℤ) ≤ 995328 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
        have hpos : (0 : ℤ) < 1152 * (rp : ℤ) ^ 3 * (6 * ((m2 : ℤ) - 0) * base288_W + 27 * (q : ℤ) ^ 4 * (m2 : ℤ) -
              1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) -
              (24 * X_n ^ 2 * ((m2 : ℤ) - 0) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) +
                4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - 0 * (0 - 1) * (2 * 0 - 1)))) -
            995328 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2 * ((rp : ℤ) * ((q : ℤ) - 3) * ((rp : ℤ) - 3) + 4 * (rp : ℤ) - 4) := by
          convert hcert using 1; dsimp only [base288_W, X_n, Y_n]; ring
        linarith
      · -- Case B1 on Region 1!
        have hed1 : e + c + 2 ≤ d1 := by omega
        -- Stage 1 on `range m1` (`d1 = q / 4`, `c = 1`)!
        have hpt1 : ∀ t ∈ range m1,
            2 * (q : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3) - 40) -
              ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) - 8 * (q : ℤ) ^ 2 * (t : ℤ) ≤
              16 * (q : ℤ) * (f (k - t) - 2 * (e : ℤ) ^ 2) := by
          intro t ht
          have htm1 : t < m1 := mem_range.mp ht
          have hft := f_subdiag_ge_dp_pair (q := q) (r := r) (c := c) (k := k) (b := b)
            (nCard := N.card) (e := e) (x := x) (d := d1) (t := t) (ds := [d1, d2])
            (by omega) (by simp) (by omega) hNcard
          have hdp1 := dpMonoSubdiag_pLinC_pair_stage1 (q := q) (r := r) (c := c) (d := d1) (a := a) (b := b) (t := t)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hs1_cap t htm1)
          have hbill1 := billSubdiag_pLinC_B_le (d_hi := d2) hc_eq hc1 hcr hed1 hNcard hNpos hC_or.2 (by omega)
          have hquad1 := stage1_d1_quad_lower (q := q) (c := c) (by omega) (by omega)
          have hmul_ft := mul_le_mul_of_nonneg_left hft (by positivity : (0 : ℤ) ≤ 16 * (q : ℤ))
          have hmul_dp1 := mul_le_mul_of_nonneg_left hdp1 (by positivity : (0 : ℤ) ≤ 16 * (q : ℤ))
          have hmul_b1 := mul_le_mul_of_nonneg_left hbill1 (by positivity : (0 : ℤ) ≤ 32 * (q : ℤ))
          have hmul_q1 := mul_le_mul_of_nonneg_left hquad1 (by positivity : (0 : ℤ) ≤ 2 * (q : ℤ))
          have hd1t' : 4 * ((d1 - c : ℕ) : ℤ) * (t : ℤ) ≤ (q : ℤ) * (t : ℤ) :=
            mul_le_mul_of_nonneg_right (by dsimp only [d1]; omega) (Nat.cast_nonneg t)
          have hmul_dt := mul_le_mul_of_nonneg_left hd1t' (by positivity : (0 : ℤ) ≤ 8 * (q : ℤ))
          have hc1Z : (c : ℤ) = 1 := by exact_mod_cast hc_is_1
          push_cast at hmul_dp1
          dsimp only [a, f] at hmul_dp1 ⊢
          rw [hc1Z] at hmul_q1
          linarith only [hmul_ft, hmul_dp1, hmul_b1, hmul_q1, hmul_dt, hpeel1_Z]
        have hsum1 : 4 * (q : ℤ) * (m1 : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3) - 40) -
            2 * (m1 : ℤ) * ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) -
            8 * (q : ℤ) ^ 2 * (m1 : ℤ) * ((m1 : ℤ) - 1) ≤
            32 * (q : ℤ) * (∑ t ∈ range m1, (f (k - t) - 2 * (e : ℤ) ^ 2)) := by
          have hs := sum_le_sum hpt1
          rw [← mul_sum] at hs
          have hs2 := mul_le_mul_of_nonneg_left hs (by omega : (0 : ℤ) ≤ 2)
          have hexp : 2 * (∑ t ∈ range m1, (2 * (q : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3) - 40) -
                ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) - 8 * (q : ℤ) ^ 2 * (t : ℤ))) =
              4 * (q : ℤ) * (m1 : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3) - 40) -
                2 * (m1 : ℤ) * ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) -
                8 * (q : ℤ) ^ 2 * (m1 : ℤ) * ((m1 : ℤ) - 1) := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
            have hlin := sum_range_linear_Z m1
            linear_combination -8 * (q : ℤ) ^ 2 * hlin
          linarith
        -- Stage 2 on `Ico m1 m2`!
        have hsum2 := sum_Ico_phi288_lower hm1_le_m2
          (fun t ht => hpt_B_of hX19 (by omega) hC_or.2 t (mem_Ico.mp ht).2)
        have hsplit_sum : (∑ t ∈ range m1, (f (k - t) - 2 * (e : ℤ) ^ 2)) +
            (∑ t ∈ Ico m1 m2, (f (k - t) - 2 * (e : ℤ) ^ 2)) =
            (∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2 := by
          rw [sum_range_add_sum_Ico _ hm1_le_m2, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
        have hmaster_B1 : 6 * ((rp : ℤ) * ((∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2)) ≤
            3 * (rp : ℤ) * ((q : ℤ) - 3) * ((rp : ℤ) - 3) + 12 * (rp : ℤ) - 12 + 5 * (rp : ℤ) ^ 2 := by
          linarith
        have hcert := wedge70_B1_R1_cert (q := q) (rp := rp) (m1 := m1) (m2 := m2)
          (by omega) (by omega) hrp_hi hm1_loZ hm1_hiZ hm2_loZ hm2_hiZ
        have hmul1 := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℤ) ≤ 62208 * (q : ℤ) * (rp : ℤ) ^ 3)
        have hmul2 := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℤ) ≤ 1152 * (rp : ℤ) ^ 3)
        have hmulr := mul_le_mul_of_nonneg_left hmaster_B1 (by positivity : (0 : ℤ) ≤ 331776 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
        have hmul_sp := congrArg (fun z => 1990656 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 3 * z) hsplit_sum
        have hpos : (0 : ℤ) < 62208 * (q : ℤ) * (rp : ℤ) ^ 3 * (4 * (q : ℤ) * (m1 : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3) - 40) -
              2 * (m1 : ℤ) * ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) -
              8 * (q : ℤ) ^ 2 * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
            1152 * (rp : ℤ) ^ 3 * (6 * ((m2 : ℤ) - (m1 : ℤ)) * base288_W -
              1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
              (24 * X_n ^ 2 * ((m2 : ℤ) - (m1 : ℤ)) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) +
                4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)))) -
            331776 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2 * (3 * (rp : ℤ) * ((q : ℤ) - 3) * ((rp : ℤ) - 3) + 12 * (rp : ℤ) - 12 + 5 * (rp : ℤ) ^ 2) := by
          convert hcert using 1; dsimp only [base288_W, X_n, Y_n]; ring
        linarith
  · -- ==================== REGION 2: `3 * q < 2 * rp`, `158 ≤ q`, `X_gen` ====================
    have h32 : 3 * (q : ℤ) ≤ 2 * (rp : ℤ) := by omega
    have hq158 : 158 ≤ q := by
      have hsq : (3 * q) ^ 2 ≤ (2 * rp) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h1 : 70 * (3 * q) ^ 2 < 4 * q ^ 3 := by
        have : 4 * (70 * rp ^ 2) = 70 * (2 * rp) ^ 2 := by ring
        nlinarith only [h70rp, hsq, this]
      have hq2p : 0 < q ^ 2 := by positivity
      have h2 : 630 * q ^ 2 < 4 * q * q ^ 2 := by nlinarith only [h1]
      have h3 : 630 < 4 * q := Nat.lt_of_mul_lt_mul_right h2
      omega
    have h70Z : 70 * (rp : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by exact_mod_cast h70rp.le
    have h105Z : 105 * (rp : ℤ) ≤ (q : ℤ) ^ 2 := by
      have hsq : (105 * (rp : ℤ)) ^ 2 ≤ ((q : ℤ) ^ 2) ^ 2 := by
        have h1 : 11025 * (rp : ℤ) ^ 2 ≤ 70 * (q : ℤ) * (rp : ℤ) ^ 2 := by
          have : (11025 : ℤ) ≤ 70 * (q : ℤ) := by omega
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        have h2 : 70 * (q : ℤ) * (rp : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left h70Z (by omega : (0 : ℤ) ≤ (q : ℤ))
          linarith
        linarith
      nlinarith only [hsq, show (0 : ℤ) ≤ 105 * (rp : ℤ) by positivity, show (0 : ℤ) ≤ (q : ℤ) ^ 2 by positivity]
    have h4qc : 4 * (q : ℤ) * (c : ℤ) ≤ 5 * (rp : ℤ) := by
      have h1 : (c : ℤ) * ((q : ℤ) - 1) ≤ (rp : ℤ) - 1 := by
        have : ((c * (q - 1) : ℕ) : ℤ) ≤ ((rp - 1 : ℕ) : ℤ) := by exact_mod_cast hcrp
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
        push_cast at this; exact this
      have h70cZ : 70 * (c : ℤ) ≤ (q : ℤ) := by exact_mod_cast h70c
      have hrpZ : (q : ℤ) + 1 ≤ (rp : ℤ) := by exact_mod_cast hrp_lo
      linarith only [h1, h70cZ, hrpZ, show (0 : ℤ) ≤ (c : ℤ) by omega]
    have hXgen := phi_Xgen_bound hq158 hc1 hcrp h70c
    set X_n : ℤ := 5 * (q : ℤ) ^ 2 + 8 * (q : ℤ) + 15 * (rp : ℤ)
    have hfk_ge : 2 * (rp : ℤ) ≤
        (gSuperSubdiag q r k b N.card (e + c) (pLinC r c) [d1, d2] k : ℤ) -
          2 * ((pLinC r c 1 : ℤ) - (N.card : ℤ)) := by
      refine pLinC_fk_ge_two_rp (X_n := X_n) (by omega) hqr hc_eq hc1 hcr (by omega) hk1 hkq he hNcard hNpos hXgen ?_ ?_
      · have hmul_qd := mul_le_mul_of_nonneg_left hqd_d2 (by positivity : (0 : ℤ) ≤ 64 * (q : ℤ) ^ 2)
        have hmul_cg := mul_le_mul_of_nonneg_left hc_gain_d2 (by positivity : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2)
        have hmul_p2 := mul_le_mul_of_nonneg_left hpeel2_Z (by positivity : (0 : ℤ) ≤ 32 * (q : ℤ))
        have heq : 64 * (q : ℤ) ^ 2 * (((q : ℤ) - 2) * (2 * (q : ℤ) + 2) + 3 * (2 * (q : ℤ) - 10)) -
            576 * (q : ℤ) ^ 2 * (rp : ℤ) - 32 * (q : ℤ) * ((3 * (rp : ℤ) + (q : ℤ)) ^ 2 - 9 * (q : ℤ) ^ 2) -
            4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 =
            28 * (q : ℤ) ^ 4 + 192 * (q : ℤ) ^ 3 - 1368 * (q : ℤ) ^ 2 * (rp : ℤ) -
            2468 * (q : ℤ) ^ 2 - 288 * (q : ℤ) * (rp : ℤ) ^ 2 - 960 * (q : ℤ) * (rp : ℤ) - 900 * (rp : ℤ) ^ 2 := by
          dsimp only [X_n]; ring
        have h1 : 1368 * (q : ℤ) ^ 2 * (rp : ℤ) ≤ 14 * (q : ℤ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left h105Z (by positivity : (0 : ℤ) ≤ 14 * (q : ℤ) ^ 2)
          have : (0 : ℤ) ≤ 102 * (q : ℤ) ^ 2 * (rp : ℤ) := by positivity
          linarith
        have h2 : 288 * (q : ℤ) * (rp : ℤ) ^ 2 ≤ 5 * (q : ℤ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left h70Z (by positivity : (0 : ℤ) ≤ 5 * (q : ℤ))
          have : (0 : ℤ) ≤ 62 * (q : ℤ) * (rp : ℤ) ^ 2 := by positivity
          linarith
        have h3 : 2468 * (q : ℤ) ^ 2 + 960 * (q : ℤ) * (rp : ℤ) + 900 * (rp : ℤ) ^ 2 ≤ 9 * (q : ℤ) ^ 4 := by
          have ha : 2468 * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by
            have : (2468 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith only [show (158 : ℤ) ≤ (q : ℤ) by omega]
            have h := mul_le_mul_of_nonneg_right this (sq_nonneg (q : ℤ))
            linarith only [h, show (q : ℤ) ^ 2 * (q : ℤ) ^ 2 = (q : ℤ) ^ 4 by ring]
          have hb : 960 * (q : ℤ) * (rp : ℤ) ≤ (q : ℤ) ^ 4 := by
            have h1' := mul_le_mul_of_nonneg_left h105Z (by positivity : (0 : ℤ) ≤ 10 * (q : ℤ))
            have h2' : 10 * (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 4 := by
              have := mul_le_mul_of_nonneg_right (show (10 : ℤ) ≤ (q : ℤ) by omega) (by positivity : (0 : ℤ) ≤ (q : ℤ) ^ 3)
              linarith
            have : (0 : ℤ) ≤ 90 * (q : ℤ) * (rp : ℤ) := by positivity
            linarith
          have hc' : 900 * (rp : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by
            have h1' := mul_le_mul_of_nonneg_left h70Z (by omega : (0 : ℤ) ≤ 13)
            have h2' : 13 * (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 4 := by
              have := mul_le_mul_of_nonneg_right (show (13 : ℤ) ≤ (q : ℤ) by omega) (by positivity : (0 : ℤ) ≤ (q : ℤ) ^ 3)
              linarith
            have : (0 : ℤ) ≤ 10 * (rp : ℤ) ^ 2 := by positivity
            linarith
          have : (0 : ℤ) ≤ 6 * (q : ℤ) ^ 4 := by positivity
          linarith
        have hq3 : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 3 := by positivity
        linarith
      · have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
        have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
        have hmul_d2 : 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) ≤
            576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) := by
          have h1 : 192 * (q : ℤ) ^ 3 * ((q : ℤ) - 2) ≤ 192 * (q : ℤ) ^ 3 * (3 * (d2 : ℤ)) :=
            mul_le_mul_of_nonneg_left hd2_lo (by positivity)
          have h2 : 192 * (q : ℤ) ^ 2 * (3 * (d2 : ℤ)) ≤ 192 * (q : ℤ) ^ 2 * (q : ℤ) :=
            mul_le_mul_of_nonneg_left hd2_hi (by positivity)
          linarith
        have hmul_peel := mul_le_mul_of_nonneg_left hpeelC_Z (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ))
        have heq : 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) - 1152 * (q : ℤ) ^ 2 * (rp : ℤ) -
            288 * (q : ℤ) * (4 * (rp : ℤ) ^ 2 - (q : ℤ) ^ 2) - 4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 =
            92 * (q : ℤ) ^ 4 - 608 * (q : ℤ) ^ 3 - 1752 * (q : ℤ) ^ 2 * (rp : ℤ) -
            292 * (q : ℤ) ^ 2 - 1152 * (q : ℤ) * (rp : ℤ) ^ 2 - 960 * (q : ℤ) * (rp : ℤ) - 900 * (rp : ℤ) ^ 2 := by
          dsimp only [X_n]; ring
        have h1 : 608 * (q : ℤ) ^ 3 ≤ 4 * (q : ℤ) ^ 4 := by
          have : 608 ≤ 4 * (q : ℤ) := by omega
          have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℤ) ≤ (q : ℤ) ^ 3)
          linarith
        have h2 : 1752 * (q : ℤ) ^ 2 * (rp : ℤ) ≤ 17 * (q : ℤ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left h105Z (by positivity : (0 : ℤ) ≤ 17 * (q : ℤ) ^ 2)
          have : (0 : ℤ) ≤ 33 * (q : ℤ) ^ 2 * (rp : ℤ) := by positivity
          linarith
        have h3 : 1152 * (q : ℤ) * (rp : ℤ) ^ 2 ≤ 17 * (q : ℤ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left h70Z (by positivity : (0 : ℤ) ≤ 17 * (q : ℤ))
          have : (0 : ℤ) ≤ 38 * (q : ℤ) * (rp : ℤ) ^ 2 := by positivity
          linarith
        have h4 : 292 * (q : ℤ) ^ 2 + 960 * (q : ℤ) * (rp : ℤ) + 900 * (rp : ℤ) ^ 2 ≤ 54 * (q : ℤ) ^ 4 := by
          have ha : 292 * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by
            have : (292 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith only [show (158 : ℤ) ≤ (q : ℤ) by omega]
            have h := mul_le_mul_of_nonneg_right this (sq_nonneg (q : ℤ))
            linarith only [h, show (q : ℤ) ^ 2 * (q : ℤ) ^ 2 = (q : ℤ) ^ 4 by ring]
          have hb : 960 * (q : ℤ) * (rp : ℤ) ≤ (q : ℤ) ^ 4 := by
            have h1' := mul_le_mul_of_nonneg_left h105Z (by positivity : (0 : ℤ) ≤ 10 * (q : ℤ))
            have h2' : 10 * (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 4 := by
              have := mul_le_mul_of_nonneg_right (show (10 : ℤ) ≤ (q : ℤ) by omega) (by positivity : (0 : ℤ) ≤ (q : ℤ) ^ 3)
              linarith
            have : (0 : ℤ) ≤ 90 * (q : ℤ) * (rp : ℤ) := by positivity
            linarith
          have hc' : 900 * (rp : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by
            have h1' := mul_le_mul_of_nonneg_left h70Z (by omega : (0 : ℤ) ≤ 13)
            have h2' : 13 * (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 4 := by
              have := mul_le_mul_of_nonneg_right (show (13 : ℤ) ≤ (q : ℤ) by omega) (by positivity : (0 : ℤ) ≤ (q : ℤ) ^ 3)
              linarith
            have : (0 : ℤ) ≤ 10 * (rp : ℤ) ^ 2 := by positivity
            linarith
          have : (0 : ℤ) ≤ 51 * (q : ℤ) ^ 4 := by positivity
          linarith
        linarith
    have hmaster := pLinC_super_relV_sum_bound (by omega) hqr hc_eq hc1 hcr free hu reg hk2 hkq hm2k he
      low hUcard hNcard hNpos hnq hshort hfk_ge
    change (rp : ℤ) * (∑ t ∈ range m2, f (k - t)) ≤
      (rp : ℤ) * (k : ℤ) * ((rp : ℤ) - 3 + 2 * (e : ℤ)) + 2 * (rp : ℤ) + 2 * (e : ℤ) - 2 at hmaster
    -- 3-way split: Case C, Case B2, Case B1 on Region 2 (`MULT_R2 = 31850496`)!
    by_cases hC_or : d2 ≤ e + c + 1 ∨ N.card + d2 ≤ r
    · -- Case C on Region 2!
      have hsum := sum_Ico_phi288_lower (Nat.zero_le m2) (fun t ht => hpt_C_of hXgen hC_or t (mem_Ico.mp ht).2)
      rw [Nat.Ico_zero_eq_range] at hsum
      simp only [Nat.cast_zero] at hsum
      have hcert := wedge70_C_R2_cert (q := q) (rp := rp) (m2 := m2) (by omega) h32 h70Z h105Z hm2_loZ hm2_hiZ
      have hmul_sum := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℤ) ≤ 18432 * (rp : ℤ) ^ 3)
      have hmul_mas := mul_le_mul_of_nonneg_left hmaster (by positivity : (0 : ℤ) ≤ 31850496 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
      have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_C2 (by positivity : (0 : ℤ) ≤ 15925248 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
      have hpos : (0 : ℤ) < 18432 * (rp : ℤ) ^ 3 * (6 * ((m2 : ℤ) - 0) * base288_CW -
            1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) -
            (24 * X_n ^ 2 * ((m2 : ℤ) - 0) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) +
              4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - 0 * (0 - 1) * (2 * 0 - 1)))) -
          15925248 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2 * ((rp : ℤ) * ((q : ℤ) - 3) * (3 * (rp : ℤ) - 3) + 4 * (rp : ℤ) - 4) := by
        convert hcert using 1; dsimp only [base288_CW, X_n, Y_n]; ring
      linarith
    · push Not at hC_or
      by_cases hB2 : d1 ≤ e + c + 1
      · -- Case B2 on Region 2!
        obtain ⟨h64e, he_abs⟩ := hB2_e_bounds hB2
        have hsum := sum_Ico_phi288_lower (Nat.zero_le m2)
          (fun t ht => hpt_B_of hXgen (by omega) hC_or.2 t (mem_Ico.mp ht).2)
        rw [Nat.Ico_zero_eq_range] at hsum
        simp only [Nat.cast_zero] at hsum
        have hsum_shift : ∑ t ∈ range m2, (f (k - t) - 2 * (e : ℤ) ^ 2) =
            (∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2 := by
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
        rw [hsum_shift] at hsum
        have h27 : 27 * (q : ℤ) ^ 4 * (m2 : ℤ) ≤ 1728 * (q : ℤ) ^ 2 * ((m2 : ℤ) * (e : ℤ) ^ 2) := by
          have := mul_le_mul_of_nonneg_left h64e (by positivity : (0 : ℤ) ≤ 27 * (q : ℤ) ^ 2 * (m2 : ℤ))
          linarith
        have hsum' : 6 * ((m2 : ℤ) - 0) * base288_W + 27 * (q : ℤ) ^ 4 * (m2 : ℤ) -
            1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) -
            (24 * X_n ^ 2 * ((m2 : ℤ) - 0) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) +
              4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - 0 * (0 - 1) * (2 * 0 - 1))) ≤
            1728 * (q : ℤ) ^ 2 * ((∑ t ∈ range m2, f (k - t)) - (m2 : ℤ) * (e : ℤ) ^ 2) := by
          have eS : 1728 * (q : ℤ) ^ 2 * ((∑ t ∈ range m2, f (k - t)) - (m2 : ℤ) * (e : ℤ) ^ 2) =
              1728 * (q : ℤ) ^ 2 * ((∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2) +
                1728 * (q : ℤ) ^ 2 * ((m2 : ℤ) * (e : ℤ) ^ 2) := by ring
          linarith only [hsum, h27, eS]
        have hmaster' : (rp : ℤ) * ((∑ t ∈ range m2, f (k - t)) - (m2 : ℤ) * (e : ℤ) ^ 2) ≤
            (rp : ℤ) * (k : ℤ) * ((rp : ℤ) - 3) + 2 * (rp : ℤ) - 2 := by linarith
        have hcert := wedge70_B2_R2_cert (q := q) (rp := rp) (m2 := m2) (by omega) h32 h70Z h105Z hm2_loZ hm2_hiZ
        have hmul_sum := mul_le_mul_of_nonneg_left hsum' (by positivity : (0 : ℤ) ≤ 18432 * (rp : ℤ) ^ 3)
        have hmul_mas := mul_le_mul_of_nonneg_left hmaster' (by positivity : (0 : ℤ) ≤ 31850496 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
        have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_B2 (by positivity : (0 : ℤ) ≤ 15925248 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
        have hpos : (0 : ℤ) < 18432 * (rp : ℤ) ^ 3 * (6 * ((m2 : ℤ) - 0) * base288_W + 27 * (q : ℤ) ^ 4 * (m2 : ℤ) -
              1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) -
              (24 * X_n ^ 2 * ((m2 : ℤ) - 0) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) +
                4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - 0 * (0 - 1) * (2 * 0 - 1)))) -
            15925248 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2 * ((rp : ℤ) * ((q : ℤ) - 3) * ((rp : ℤ) - 3) + 4 * (rp : ℤ) - 4) := by
          convert hcert using 1; dsimp only [base288_W, X_n, Y_n]; ring
        linarith
      · -- Case B1 on Region 2!
        have hed1 : e + c + 2 ≤ d1 := by omega
        have hc_ub_quad : 2 * (q : ℤ) ^ 2 * (24 * (c : ℤ) + 16 * (c : ℤ) ^ 2) ≤
            60 * (q : ℤ) * (rp : ℤ) + 50 * (rp : ℤ) ^ 2 := by
          have h1 : 48 * (q : ℤ) ^ 2 * (c : ℤ) ≤ 60 * (q : ℤ) * (rp : ℤ) := by
            have := mul_le_mul_of_nonneg_left h4qc (by positivity : (0 : ℤ) ≤ 12 * (q : ℤ))
            linarith
          have h2 : 32 * (q : ℤ) ^ 2 * (c : ℤ) ^ 2 ≤ 50 * (rp : ℤ) ^ 2 := by
            have hsq := mul_le_mul h4qc h4qc (by positivity) (by positivity)
            linarith only [hsq, show (4 * (q : ℤ) * (c : ℤ)) * (4 * (q : ℤ) * (c : ℤ)) = 16 * (q : ℤ) ^ 2 * (c : ℤ) ^ 2 by ring,
              show (5 * (rp : ℤ)) * (5 * (rp : ℤ)) = 25 * (rp : ℤ) ^ 2 by ring]
          linarith
        have hpt1 : ∀ t ∈ range m1,
            2 * (q : ℤ) ^ 2 * (((q : ℤ) - 3) * ((q : ℤ) + 3)) - (60 * (q : ℤ) * (rp : ℤ) + 50 * (rp : ℤ) ^ 2) -
              (q : ℤ) * ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) - 8 * (q : ℤ) ^ 3 * (t : ℤ) ≤
              16 * (q : ℤ) ^ 2 * (f (k - t) - 2 * (e : ℤ) ^ 2) := by
          intro t ht
          have htm1 : t < m1 := mem_range.mp ht
          have hft := f_subdiag_ge_dp_pair (q := q) (r := r) (c := c) (k := k) (b := b)
            (nCard := N.card) (e := e) (x := x) (d := d1) (t := t) (ds := [d1, d2])
            (by omega) (by simp) (by omega) hNcard
          have hdp1 := dpMonoSubdiag_pLinC_pair_stage1 (q := q) (r := r) (c := c) (d := d1) (a := a) (b := b) (t := t)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hs1_cap t htm1)
          have hbill1 := billSubdiag_pLinC_B_le (d_hi := d2) hc_eq hc1 hcr hed1 hNcard hNpos hC_or.2 (by omega)
          have hquad1 := stage1_d1_quad_lower (q := q) (c := c) (by omega) (by omega)
          have hmul_ft := mul_le_mul_of_nonneg_left hft (by positivity : (0 : ℤ) ≤ 16 * (q : ℤ) ^ 2)
          have hmul_dp1 := mul_le_mul_of_nonneg_left hdp1 (by positivity : (0 : ℤ) ≤ 16 * (q : ℤ) ^ 2)
          have hmul_b1 := mul_le_mul_of_nonneg_left hbill1 (by positivity : (0 : ℤ) ≤ 32 * (q : ℤ) ^ 2)
          have hmul_q1 := mul_le_mul_of_nonneg_left hquad1 (by positivity : (0 : ℤ) ≤ 2 * (q : ℤ) ^ 2)
          have hmul_p1 := mul_le_mul_of_nonneg_left hpeel1_Z (by positivity : (0 : ℤ) ≤ (q : ℤ))
          have hd1t' : 4 * ((d1 - c : ℕ) : ℤ) * (t : ℤ) ≤ (q : ℤ) * (t : ℤ) :=
            mul_le_mul_of_nonneg_right (by dsimp only [d1]; omega) (Nat.cast_nonneg t)
          have hmul_dt := mul_le_mul_of_nonneg_left hd1t' (by positivity : (0 : ℤ) ≤ 8 * (q : ℤ) ^ 2)
          push_cast at hmul_dp1
          dsimp only [f]
          linarith
        have hsum1 : 4 * (q : ℤ) ^ 2 * (m1 : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3)) -
            2 * (m1 : ℤ) * (60 * (q : ℤ) * (rp : ℤ) + 50 * (rp : ℤ) ^ 2) -
            2 * (q : ℤ) * (m1 : ℤ) * ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) -
            8 * (q : ℤ) ^ 3 * (m1 : ℤ) * ((m1 : ℤ) - 1) ≤
            32 * (q : ℤ) ^ 2 * (∑ t ∈ range m1, (f (k - t) - 2 * (e : ℤ) ^ 2)) := by
          have hs := sum_le_sum hpt1
          rw [← mul_sum] at hs
          have hs2 := mul_le_mul_of_nonneg_left hs (by omega : (0 : ℤ) ≤ 2)
          have hexp : 2 * (∑ t ∈ range m1, (2 * (q : ℤ) ^ 2 * (((q : ℤ) - 3) * ((q : ℤ) + 3)) -
                (60 * (q : ℤ) * (rp : ℤ) + 50 * (rp : ℤ) ^ 2) -
                (q : ℤ) * ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) - 8 * (q : ℤ) ^ 3 * (t : ℤ))) =
              4 * (q : ℤ) ^ 2 * (m1 : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3)) -
                2 * (m1 : ℤ) * (60 * (q : ℤ) * (rp : ℤ) + 50 * (rp : ℤ) ^ 2) -
                2 * (q : ℤ) * (m1 : ℤ) * ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) -
                8 * (q : ℤ) ^ 3 * (m1 : ℤ) * ((m1 : ℤ) - 1) := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
            have hlin := sum_range_linear_Z m1
            linear_combination -8 * (q : ℤ) ^ 3 * hlin
          linarith
        have hsum2 := sum_Ico_phi288_lower hm1_le_m2
          (fun t ht => hpt_B_of hXgen (by omega) hC_or.2 t (mem_Ico.mp ht).2)
        have hsplit_sum : (∑ t ∈ range m1, (f (k - t) - 2 * (e : ℤ) ^ 2)) +
            (∑ t ∈ Ico m1 m2, (f (k - t) - 2 * (e : ℤ) ^ 2)) =
            (∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2 := by
          rw [sum_range_add_sum_Ico _ hm1_le_m2, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
        have hmaster_B1 : 6 * ((rp : ℤ) * ((∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2)) ≤
            3 * (rp : ℤ) * ((q : ℤ) - 3) * ((rp : ℤ) - 3) + 12 * (rp : ℤ) - 12 + 5 * (rp : ℤ) ^ 2 := by
          linarith
        have hcert := wedge70_B1_R2_cert (q := q) (rp := rp) (m1 := m1) (m2 := m2)
          (by omega) h32 h70Z h105Z hm1_loZ hm1_hiZ hm2_loZ hm2_hiZ
        have hmul1 := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℤ) ≤ 995328 * (rp : ℤ) ^ 3)
        have hmul2 := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℤ) ≤ 18432 * (rp : ℤ) ^ 3)
        have hmulr := mul_le_mul_of_nonneg_left hmaster_B1 (by positivity : (0 : ℤ) ≤ 5308416 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2)
        have hmul_sp := congrArg (fun z => 31850496 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 3 * z) hsplit_sum
        have hpos : (0 : ℤ) < 995328 * (rp : ℤ) ^ 3 * (4 * (q : ℤ) ^ 2 * (m1 : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3)) -
              2 * (m1 : ℤ) * (60 * (q : ℤ) * (rp : ℤ) + 50 * (rp : ℤ) ^ 2) -
              2 * (q : ℤ) * (m1 : ℤ) * ((4 * (rp : ℤ) + (q : ℤ)) ^ 2 - 16 * (q : ℤ) ^ 2) -
              8 * (q : ℤ) ^ 3 * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
            18432 * (rp : ℤ) ^ 3 * (6 * ((m2 : ℤ) - (m1 : ℤ)) * base288_W -
              1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
              (24 * X_n ^ 2 * ((m2 : ℤ) - (m1 : ℤ)) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) +
                4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)))) -
            5308416 * (q : ℤ) ^ 2 * (rp : ℤ) ^ 2 * (3 * (rp : ℤ) * ((q : ℤ) - 3) * ((rp : ℤ) - 3) + 12 * (rp : ℤ) - 12 + 5 * (rp : ℤ) ^ 2) := by
          convert hcert using 1; dsimp only [base288_W, X_n, Y_n]; ring
        linarith

set_option maxHeartbeats 1600000 in
/-- Unified `SuperRelV` contradiction core for global `r = q + 2` (`65 ≤ q`, ZERO tables!). -/
private theorem pLin_q2_ge_65_step_core {D : CH.Digraph} {V : Finset ℕ} {u q k e x : ℕ}
    (hq65 : 65 ≤ q)
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2) (he : e < q + 1)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLinC (q + 2) 1 j ≤ (puncture D V v j).card)
    (hUcard : (puncture D V u k).card = pLinC (q + 2) 1 k + x)
    (hNcard : (bfs D V u (k + 1)).card + x = (q + 1) + e)
    (hNpos : 1 ≤ (bfs D V u (k + 1)).card)
    (hshort : (bfs D V u (k + 2)).card + (e + 1) < q + 2) :
    False := by
  set r := q + 2
  set rp := q + 1
  set d1 := q / 4
  set d2 := q / 3
  set b := q / 2
  set a := q - b
  set m1 := q * q / (12 * rp)
  set m2 := q * q / (6 * rp)
  set N := bfs D V u (k + 1)
  have hc_eq : (1 : ℕ) = (r - 1) / q := (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
  have hrp_eq : r - 1 = rp := by dsimp only [r, rp]; omega
  have hnq : N.card ≤ q * q := by
    have : N.card ≤ 2 * rp := by omega
    dsimp only [rp] at this; nlinarith only [hq65, this]
  have hpeel_dL : peelCap q (rp + q / 2) ≤ q / 2 + 1 := by
    have := peelCap_le_of_le_two_q (q := q) (M := rp + q / 2) (by dsimp only [rp]; omega)
    dsimp only [rp] at this ⊢; omega
  have hpeel1 : peelCap q (rp + d1) ≤ 1 + d1 := by
    have := peelCap_le_of_le_two_q (q := q) (M := rp + d1) (by dsimp only [rp, d1]; omega)
    dsimp only [rp, d1] at this ⊢; omega
  have hpeel2 : peelCap q (rp + d2) ≤ 1 + d2 := by
    have := peelCap_le_of_le_two_q (q := q) (M := rp + d2) (by dsimp only [rp, d2]; omega)
    dsimp only [rp, d2] at this ⊢; omega
  have hpeelC : peelCap q (2 * rp - 1) ≤ q + 2 := by
    have h2q1 : 2 * rp - 1 = 2 * q + 1 := by dsimp only [rp]; omega
    rw [h2q1]; unfold peelCap
    have h1 := peelCap_le_of_le_two_q (q := q) (M := 2 * q) le_rfl
    have h2 : (2 * q) / q = 2 := by rw [Nat.mul_div_left 2 (by omega)]
    omega
  -- Step 1: Kill low depths `k < max 2 m2` via `pLinC_low_depth_kill`!
  by_cases hlow_k : k < max 2 m2
  · have hm2_ge2 : 2 ≤ m2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp only [rp]; nlinarith only [hq65])
    have hk_le : k ≤ m2 := by omega
    have h6rpk : 6 * (rp * k) ≤ q * q := by
      have hmul : 6 * rp * m2 ≤ q * q := Nat.mul_div_le (q * q) (6 * rp)
      have hle : rp * k ≤ rp * m2 := Nat.mul_le_mul_left rp hk_le
      linarith
    refine pLinC_low_depth_kill (by omega) (by omega) hc_eq le_rfl (by omega) free hu reg hk1 (by omega)
      (by omega) hUcard (by simpa [hrp_eq] using hNcard) hNpos hnq hshort ?_ ?_ (by omega)
    · rw [hrp_eq]
      set qh : ℕ := q / 2
      have hsq : (qh - 1) * (qh - 1) ≤ qh * qh := Nat.mul_le_mul (by omega) (by omega)
      have hq2_lo : q - 1 ≤ 2 * qh := by dsimp only [qh]; omega
      have hq2_hi : 2 * qh ≤ q := by dsimp only [qh]; omega
      have h1 : 12 * (rp * k) ≤ 2 * (q * q) := by linarith only [h6rpk]
      have h2 : 12 * ((qh - 1) * (qh - 1)) ≤ 3 * (q * q) := by
        have h4 : (2 * qh) * (2 * qh) ≤ q * q := Nat.mul_le_mul hq2_hi hq2_hi
        have : 4 * (qh * qh) ≤ q * q := by linarith only [h4, show (2 * qh) * (2 * qh) = 4 * (qh * qh) by ring]
        linarith only [hsq, this]
      have h3 : 12 * (1 + peelCap q (rp + qh)) ≤ 6 * q + 24 := by linarith only [hpeel_dL, hq2_hi]
      have h4 : 6 * (q * q) - 6 * q ≤ 12 * (q * qh) := by
        have hq1 : 6 * q ≤ 6 * (q * q) := by nlinarith only [hq65]
        have hm : q * (q - 1) ≤ q * (2 * qh) := Nat.mul_le_mul_left q hq2_lo
        zify [hq1, show 1 ≤ q by omega] at hm ⊢
        linarith only [hm]
      have h5 : 12 * q + 24 ≤ q * q := by nlinarith only [hq65]
      omega
    · rw [hrp_eq]
      set qh : ℕ := q / 2
      have hq2_lo : q - 1 ≤ 2 * qh := by dsimp only [qh]; omega
      have hq2_hi : 2 * qh ≤ q := by dsimp only [qh]; omega
      have h1 : 6 * (rp * k) ≤ q * q := h6rpk
      have h2 : 6 * (2 * rp + qh + peelCap q (2 * rp - 1)) ≤ 21 * q + 24 := by
        dsimp only [rp] at hpeelC ⊢; linarith only [hpeelC, hq2_hi]
      have h3 : 3 * (q * q) - 3 * q ≤ 6 * (q * qh) := by
        have hq1 : 3 * q ≤ 3 * (q * q) := by nlinarith only [hq65]
        have hm : q * (q - 1) ≤ q * (2 * qh) := Nat.mul_le_mul_left q hq2_lo
        zify [hq1, show 1 ≤ q by omega] at hm ⊢
        linarith only [hm]
      have h4 : 24 * q + 24 ≤ 2 * (q * q) := by nlinarith only [hq65]
      omega
  -- Step 2: `2 ≤ k` and `m2 ≤ k`!
  have hk2 : 2 ≤ k := by omega
  have hm2k : m2 ≤ k := by omega
  have hm1_le_m2 : m1 ≤ m2 := Nat.div_le_div_left (by omega) (by omega)
  have hm1_loZ : (q : ℤ) ^ 2 - 12 * ((q : ℤ) + 1) ≤ 12 * ((q : ℤ) + 1) * (m1 : ℤ) := by
    have hlt : q * q < (12 * rp) * (m1 + 1) := Nat.lt_mul_div_succ (q * q) (by omega : 0 < 12 * rp)
    have hltZ : (q : ℤ) ^ 2 < 12 * ((q : ℤ) + 1) * ((m1 : ℤ) + 1) := by
      dsimp only [rp] at hlt; rw [sq]; exact_mod_cast hlt
    linarith only [hltZ]
  have hm1_hiZ : 12 * ((q : ℤ) + 1) * (m1 : ℤ) ≤ (q : ℤ) ^ 2 := by
    have hle : 12 * rp * m1 ≤ q * q := Nat.mul_div_le (q * q) (12 * rp)
    dsimp only [rp] at hle; rw [sq]; exact_mod_cast hle
  have hm2_loZ : (q : ℤ) ^ 2 - 6 * ((q : ℤ) + 1) ≤ 6 * ((q : ℤ) + 1) * (m2 : ℤ) := by
    have hlt : q * q < (6 * rp) * (m2 + 1) := Nat.lt_mul_div_succ (q * q) (by omega : 0 < 6 * rp)
    have hltZ : (q : ℤ) ^ 2 < 6 * ((q : ℤ) + 1) * ((m2 : ℤ) + 1) := by
      dsimp only [rp] at hlt; rw [sq]; exact_mod_cast hlt
    linarith only [hltZ]
  have hm2_hiZ : 6 * ((q : ℤ) + 1) * (m2 : ℤ) ≤ (q : ℤ) ^ 2 := by
    have hle : 6 * rp * m2 ≤ q * q := Nat.mul_div_le (q * q) (6 * rp)
    dsimp only [rp] at hle; rw [sq]; exact_mod_cast hle
  have hm2_7 : (q : ℤ) ^ 2 ≤ 7 * ((q : ℤ) + 1) * (m2 : ℤ) := by
    have hq42 : 42 * ((q : ℤ) + 1) ≤ (q : ℤ) ^ 2 := by nlinarith only [show (65 : ℤ) ≤ (q : ℤ) by omega]
    linarith only [hm2_loZ, hq42]
  have hm2_pos : 1 ≤ m2 := by
    have hq2p : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
    have hpos : (0 : ℤ) < (7 * ((q : ℤ) + 1)) * (m2 : ℤ) := by linarith only [hm2_7, hq2p]
    have := pos_of_mul_pos_right hpos (by positivity)
    omega
  have hk_ubZ : 2 * (k : ℤ) ≤ (q : ℤ) - 3 := by omega
  have hrpZ : ((r - 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by dsimp only [r]; omega
  have hrpk_q : 2 * (((q : ℤ) + 1) * (k : ℤ) + 1) ≤ ((q : ℤ) + 1) * (q : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left hk_ubZ (by omega : (0 : ℤ) ≤ (q : ℤ) + 1)
    linarith only [h1, show (65 : ℤ) ≤ (q : ℤ) by omega]
  have he_debt_B1 : 8 * (2 * (((q : ℤ) + 1) * (k : ℤ) + 1) * (e : ℤ) - 2 * ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) ^ 2) ≤
      7 * ((q : ℤ) + 1) ^ 2 := by
    have hsq : (0 : ℤ) ≤ (2 * ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) - (((q : ℤ) + 1) * (k : ℤ) + 1)) ^ 2 := sq_nonneg _
    have h1 : 2 * ((q : ℤ) + 1) * (m2 : ℤ) * (2 * (((q : ℤ) + 1) * (k : ℤ) + 1) * (e : ℤ) -
        2 * ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) ^ 2) ≤ (((q : ℤ) + 1) * (k : ℤ) + 1) ^ 2 := by
      have hid : (((q : ℤ) + 1) * (k : ℤ) + 1) ^ 2 -
          2 * ((q : ℤ) + 1) * (m2 : ℤ) * (2 * (((q : ℤ) + 1) * (k : ℤ) + 1) * (e : ℤ) -
          2 * ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) ^ 2) =
          (2 * ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) - (((q : ℤ) + 1) * (k : ℤ) + 1)) ^ 2 := by ring
      linarith only [hsq, hid]
    have h2 : 4 * (((q : ℤ) + 1) * (k : ℤ) + 1) ^ 2 ≤ ((q : ℤ) + 1) ^ 2 * (q : ℤ) ^ 2 := by
      have h0 : (0 : ℤ) ≤ 2 * (((q : ℤ) + 1) * (k : ℤ) + 1) := by positivity
      have hsq2 := mul_le_mul hrpk_q hrpk_q h0 (by positivity)
      have eL : 2 * (((q : ℤ) + 1) * (k : ℤ) + 1) * (2 * (((q : ℤ) + 1) * (k : ℤ) + 1)) =
          4 * (((q : ℤ) + 1) * (k : ℤ) + 1) ^ 2 := by ring
      have eR : ((q : ℤ) + 1) * (q : ℤ) * (((q : ℤ) + 1) * (q : ℤ)) = ((q : ℤ) + 1) ^ 2 * (q : ℤ) ^ 2 := by ring
      linarith only [hsq2, eL, eR]
    have h3 : ((q : ℤ) + 1) ^ 2 * (q : ℤ) ^ 2 ≤ 7 * ((q : ℤ) + 1) ^ 3 * (m2 : ℤ) := by
      have := mul_le_mul_of_nonneg_left hm2_7 (sq_nonneg ((q : ℤ) + 1))
      linarith
    have hcomb : (4 * ((q : ℤ) + 1) * (m2 : ℤ)) * (8 * (2 * (((q : ℤ) + 1) * (k : ℤ) + 1) * (e : ℤ) -
        2 * ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) ^ 2)) ≤ (4 * ((q : ℤ) + 1) * (m2 : ℤ)) * (7 * ((q : ℤ) + 1) ^ 2) := by
      have eL : (4 * ((q : ℤ) + 1) * (m2 : ℤ)) * (8 * (2 * (((q : ℤ) + 1) * (k : ℤ) + 1) * (e : ℤ) -
          2 * ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) ^ 2)) =
          16 * (2 * ((q : ℤ) + 1) * (m2 : ℤ) * (2 * (((q : ℤ) + 1) * (k : ℤ) + 1) * (e : ℤ) -
          2 * ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) ^ 2)) := by ring
      have eR : (4 * ((q : ℤ) + 1) * (m2 : ℤ)) * (7 * ((q : ℤ) + 1) ^ 2) = 4 * (7 * ((q : ℤ) + 1) ^ 3 * (m2 : ℤ)) := by ring
      linarith only [h1, h2, h3, eL, eR]
    exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℤ) < 4 * ((q : ℤ) + 1) * (m2 : ℤ))
  have hs1_cap : ∀ t < m1, rp * t + d1 + (a - (t + 1)) * (d1 - 1) + (d1 - 1 - 1) * d1 ≤ q * d1 := by
    intro t ht
    have h12 : 12 * rp ≤ q * q := by dsimp only [rp]; nlinarith only [hq65]
    have hrpt : 12 * rp * t ≤ q * q - 12 * rp := by
      have hmul : 12 * rp * (t + 1) ≤ q * q := (Nat.mul_le_mul_left (12 * rp) ht).trans (Nat.mul_div_le _ _)
      have : 12 * rp * (t + 1) = 12 * rp * t + 12 * rp := by ring
      omega
    have ht_lt : t + 1 ≤ a := by omega
    have h1_lo : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
    have h1_hi : 4 * (d1 : ℤ) ≤ (q : ℤ) := by dsimp only [d1]; omega
    have h2 : 2 * (a : ℤ) ≤ (q : ℤ) + 1 := by dsimp only [a, b]; omega
    have hhr : 12 * (rp : ℤ) * (t : ℤ) ≤ (q : ℤ) ^ 2 - 12 * (rp : ℤ) := by
      have hZ : (12 * (rp : ℤ)) * (t : ℤ) ≤ (q : ℤ) * (q : ℤ) - 12 * (rp : ℤ) := by
        zify [h12] at hrpt; exact hrpt
      linarith only [hZ, sq (q : ℤ)]
    have hgoalZ : (rp : ℤ) * (t : ℤ) + (d1 : ℤ) + ((a - (t + 1) : ℕ) : ℤ) * ((d1 - 1 : ℕ) : ℤ) +
        ((d1 - 1 - 1 : ℕ) : ℤ) * (d1 : ℤ) ≤ (q : ℤ) * (d1 : ℤ) := by
      rw [Nat.cast_sub ht_lt, Nat.cast_sub (by omega : 1 ≤ d1), Nat.cast_sub (by omega : 1 ≤ d1 - 1),
        Nat.cast_sub (by omega : 1 ≤ d1)]
      push_cast
      have hq65Z : (65 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq65
      have hrpZ' : (rp : ℤ) = (q : ℤ) + 1 := by dsimp only [rp]; omega
      have ht12 : 12 * (t : ℤ) ≤ (q : ℤ) - 12 := by
        by_contra! h
        have hmul := mul_le_mul_of_nonneg_left (show (q : ℤ) - 11 ≤ 12 * (t : ℤ) by omega)
          (by omega : (0 : ℤ) ≤ (q : ℤ) + 1)
        have heq : ((q : ℤ) + 1) * ((q : ℤ) - 11) = (q : ℤ) ^ 2 - 10 * (q : ℤ) - 11 := by ring
        have heq2 : ((q : ℤ) + 1) * (12 * (t : ℤ)) = 12 * ((q : ℤ) + 1) * (t : ℤ) := by ring
        rw [hrpZ'] at hhr
        linarith only [hmul, heq, heq2, hhr, hq65Z]
      have hterm1 : (4 * ((rp : ℤ) - (d1 : ℤ) + 1)) * (12 * (t : ℤ)) ≤ (3 * (q : ℤ) + 11) * ((q : ℤ) - 12) :=
        mul_le_mul (by linarith only [h1_lo, hrpZ']) ht12 (by omega) (by omega)
      have hterm2 : (2 * ((a : ℤ) - 1)) * (4 * ((d1 : ℤ) - 1)) ≤ ((q : ℤ) - 1) * ((q : ℤ) - 4) :=
        mul_le_mul (by linarith only [h2]) (by linarith only [h1_hi]) (by omega) (by omega)
      have hterm3 : (4 * (d1 : ℤ)) * (4 * ((d1 : ℤ) - 1)) ≤ (q : ℤ) * ((q : ℤ) - 4) :=
        mul_le_mul h1_hi (by linarith only [h1_hi]) (by omega) (by omega)
      have hrhs : (q : ℤ) * ((q : ℤ) - 3) ≤ (q : ℤ) * (4 * (d1 : ℤ)) :=
        mul_le_mul_of_nonneg_left h1_lo (by omega)
      have hcomb : 48 * ((rp : ℤ) * (t : ℤ) + (d1 : ℤ) + ((a : ℤ) - ((t : ℤ) + 1)) * ((d1 : ℤ) - 1) +
            ((d1 : ℤ) - 1 - 1) * (d1 : ℤ) - (q : ℤ) * (d1 : ℤ)) =
          ((4 * ((rp : ℤ) - (d1 : ℤ) + 1)) * (12 * (t : ℤ)) - (3 * (q : ℤ) + 11) * ((q : ℤ) - 12)) +
          6 * ((2 * ((a : ℤ) - 1)) * (4 * ((d1 : ℤ) - 1)) - ((q : ℤ) - 1) * ((q : ℤ) - 4)) +
          3 * ((4 * (d1 : ℤ)) * (4 * ((d1 : ℤ) - 1)) - (q : ℤ) * ((q : ℤ) - 4)) +
          12 * ((q : ℤ) * ((q : ℤ) - 3) - (q : ℤ) * (4 * (d1 : ℤ))) - (31 * (q : ℤ) + 108) := by ring
      linarith only [hterm1, hterm2, hterm3, hrhs, hcomb, hq65Z]
    exact_mod_cast hgoalZ
  have hphi_M0 : ∀ t < m2, rp * t + d2 ≤ q * d2 := by
    intro t ht
    have h6t : 6 * (rp * t) ≤ q * q := by
      have := (Nat.mul_le_mul_left (6 * rp) (by omega : t ≤ m2)).trans (Nat.mul_div_le _ _)
      linarith
    have hd2_lo : q ≤ 3 * d2 + 2 := by dsimp only [d2]; omega
    have hd2_hi : 3 * d2 ≤ q := by dsimp only [d2]; omega
    nlinarith only [h6t, hd2_lo, hd2_hi, hq65]
  have hphi_cap_s : ∀ t < m2, (d2 - 1) * d2 ≤ q * d2 - (rp * t + d2) := by
    intro t ht
    have h6t : 6 * (rp * t) ≤ q * q := by
      have := (Nat.mul_le_mul_left (6 * rp) (by omega : t ≤ m2)).trans (Nat.mul_div_le _ _)
      linarith
    have hd2_lo : q ≤ 3 * d2 + 2 := by dsimp only [d2]; omega
    have hd2_hi : 3 * d2 ≤ q := by dsimp only [d2]; omega
    have hle : (d2 - 1) * d2 + (rp * t + d2) ≤ q * d2 := by
      have hsub : (d2 - 1) * d2 ≤ d2 * d2 := Nat.mul_le_mul_right d2 (Nat.sub_le _ _)
      nlinarith only [h6t, hd2_lo, hd2_hi, hsub, hq65]
    omega
  have hphi_Aa_nn : ∀ t < m2, (0 : ℤ) ≤ ((d2 - 1 : ℕ) : ℤ) * (((d2 - 1 : ℕ) : ℤ) + 2 - (a : ℤ)) +
      ((q - 1 : ℕ) : ℤ) * (d2 : ℤ) - ((rp : ℤ) - ((d2 - 1 : ℕ) : ℤ)) * (t : ℤ) := by
    intro t ht
    have h6t : 6 * (rp : ℤ) * (t : ℤ) ≤ (q : ℤ) ^ 2 := by
      have : 6 * rp * t ≤ q * q := (Nat.mul_le_mul_left (6 * rp) (by omega : t ≤ m2)).trans (Nat.mul_div_le _ _)
      rw [sq]; exact_mod_cast this
    have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
    have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
    have ha_hi : 2 * (a : ℤ) ≤ (q : ℤ) + 1 := by dsimp only [a, b]; omega
    have hs_eq : ((d2 - 1 : ℕ) : ℤ) = (d2 : ℤ) - 1 := Nat.cast_sub (by omega)
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have hst : (0 : ℤ) ≤ ((d2 : ℤ) - 1) * (t : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg t)
    have hq65Z : (65 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq65
    rw [hs_eq, hq1]; nlinarith only [h6t, hd2_lo, hd2_hi, ha_hi, hst, hq65Z]
  have hX19 := phi_X19_bound (by omega : 39 ≤ q)
  have hY_lb : (6 * (3 * ((q : ℤ) + 1) - (q : ℤ))) * ((d2 - 1 : ℕ) : ℤ) ≤
      (6 * (q : ℤ)) * (((r - 1 : ℕ) : ℤ) - ((d2 - 1 : ℕ) : ℤ)) := by
    have h := phi_Y_bound (q := q) (c := 1) (rp := r - 1) (by omega) le_rfl (by omega) (by omega)
    rwa [hrpZ] at h
  have hqd_d2 : ((q : ℤ) - 2) * (2 * (q : ℤ) + 2) ≤ 9 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2) := by
    set r3 : ℤ := (q : ℤ) - 3 * (d2 : ℤ)
    have hr3 : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by dsimp only [r3, d2]; omega
    have h1 : 9 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2) = 2 * (q : ℤ) ^ 2 - r3 * (q : ℤ) - r3 ^ 2 := by
      have hd : 3 * (d2 : ℤ) = (q : ℤ) - r3 := by dsimp only [r3]; ring
      linear_combination (3 * (q : ℤ) - 3 * (d2 : ℤ) - ((q : ℤ) - r3)) * hd
    rcases hr3 with h | h | h <;> rw [h] at h1 <;> linarith only [h1, show (65 : ℤ) ≤ (q : ℤ) by omega]
  have hc_gain_d2 : 2 * (q : ℤ) - 10 ≤ 3 * ((1 : ℤ) * (2 * (d2 : ℤ) - 1 - 1)) := by
    have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
    omega
  set X_n : ℤ := (q : ℤ) * (5 * (q : ℤ) + 19)
  set Y_n : ℤ := 6 * (3 * ((q : ℤ) + 1) - (q : ℤ))
  -- Step 3: Verify `2 * (q + 1) ≤ f k` via `pLinC_fk_ge_two_rp`!
  have hfk_ge : 2 * ((r - 1 : ℕ) : ℤ) ≤
      (gSuperSubdiag q r k b N.card (e + 1) (pLinC r 1) [d1, d2] k : ℤ) -
        2 * ((pLinC r 1 1 : ℤ) - (N.card : ℤ)) := by
    refine pLinC_fk_ge_two_rp (X_n := X_n) (by omega) (by omega) hc_eq le_rfl (by omega) (by omega) hk1 hkq
      (by omega) (by simpa [hrp_eq] using hNcard) hNpos hX19 ?_ ?_
    · rw [hrpZ, hrp_eq]
      have hmul_qd := mul_le_mul_of_nonneg_left hqd_d2 (by positivity : (0 : ℤ) ≤ 64 * (q : ℤ) ^ 2)
      have hmul_cg := mul_le_mul_of_nonneg_left hc_gain_d2 (by positivity : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2)
      have hp2Z : 3 * (peelCap q (rp + d2) : ℤ) ≤ 3 + (q : ℤ) := by
        have : (peelCap q (rp + d2) : ℤ) ≤ 1 + (d2 : ℤ) := by exact_mod_cast hpeel2
        have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
        linarith
      have hmul_p2 := mul_le_mul_of_nonneg_left hp2Z (by positivity : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2)
      set w : ℤ := (q : ℤ) - 65
      have hw0 : 0 ≤ w := by dsimp only [w]; omega
      have hqeq : (q : ℤ) = 65 + w := by dsimp only [w]; ring
      have hpos : (0 : ℤ) ≤ 64 * (q : ℤ) ^ 2 * (((q : ℤ) - 2) * (2 * (q : ℤ) + 2) + 3 * (2 * (q : ℤ) - 10)) -
          576 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) - 192 * (q : ℤ) ^ 2 * (3 + (q : ℤ)) - 4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 := by
        have heq : 64 * (q : ℤ) ^ 2 * (((q : ℤ) - 2) * (2 * (q : ℤ) + 2) + 3 * (2 * (q : ℤ) - 10)) -
            576 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) - 192 * (q : ℤ) ^ 2 * (3 + (q : ℤ)) - 4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 =
            28 * w ^ 4 + 6008 * w ^ 3 + 456952 * w ^ 2 + 14010360 * w + 130180700 := by
          dsimp only [X_n]; rw [hqeq]; ring
        rw [heq]; positivity
      dsimp only [d2] at hmul_qd hmul_cg hmul_p2
      rw [Nat.cast_one]
      linarith only [hmul_qd, hmul_cg, hmul_p2, hpos]
    · rw [hrpZ, hrp_eq]
      have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
      have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
      have hmul_d2 : 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) ≤
          576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) := by
        have h1 : 192 * (q : ℤ) ^ 3 * ((q : ℤ) - 2) ≤ 192 * (q : ℤ) ^ 3 * (3 * (d2 : ℤ)) :=
          mul_le_mul_of_nonneg_left hd2_lo (by positivity)
        have h2 : 192 * (q : ℤ) ^ 2 * (3 * (d2 : ℤ)) ≤ 192 * (q : ℤ) ^ 2 * (q : ℤ) :=
          mul_le_mul_of_nonneg_left hd2_hi (by positivity)
        linarith
      have hpCZ : (peelCap q (2 * rp - 1) : ℤ) ≤ (q : ℤ) + 2 := by exact_mod_cast hpeelC
      have hmul_pC := mul_le_mul_of_nonneg_left hpCZ (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
      set w : ℤ := (q : ℤ) - 65
      have hw0 : 0 ≤ w := by dsimp only [w]; omega
      have hqeq : (q : ℤ) = 65 + w := by dsimp only [w]; ring
      have hpos : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) -
          576 * (q : ℤ) ^ 2 * (2 * ((q : ℤ) + 1) + ((q : ℤ) + 2)) - 4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 := by
        have heq : 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) -
            576 * (q : ℤ) ^ 2 * (2 * ((q : ℤ) + 1) + ((q : ℤ) + 2)) - 4 * X_n ^ 2 - 36 * (q : ℤ) ^ 2 =
            92 * w ^ 4 + 20856 * w ^ 3 + 1730936 * w ^ 2 + 61733880 * w + 784819100 := by
          dsimp only [X_n]; rw [hqeq]; ring
        rw [heq]; positivity
      linarith
  have hmaster := pLinC_super_relV_sum_bound (by omega) (by omega) hc_eq le_rfl (by omega) free hu reg hk2 hkq hm2k
    (by omega) low hUcard (by simpa [hrp_eq] using hNcard) hNpos hnq hshort hfk_ge
  set f : ℕ → ℤ := fun j =>
    (gSuperSubdiag q r k b N.card (e + 1) (pLinC r 1) [d1, d2] j : ℤ) -
      2 * ((pLinC r 1 (k - j + 1) : ℤ) - (N.card : ℤ))
  change ((r - 1 : ℕ) : ℤ) * (∑ t ∈ range m2, f (k - t)) ≤
    ((r - 1 : ℕ) : ℤ) * (k : ℤ) * (((r - 1 : ℕ) : ℤ) - 3 + 2 * (e : ℤ)) +
      2 * ((r - 1 : ℕ) : ℤ) + 2 * (e : ℤ) - 2 at hmaster
  rw [hrpZ] at hmaster
  set base288_G : ℤ := 64 * (q : ℤ) ^ 2 * (((q : ℤ) - 2) * (2 * (q : ℤ) + 2) + 3 * (2 * (q : ℤ) - 10)) -
      192 * (q : ℤ) ^ 2 * (3 + (q : ℤ)) - 36 * (q : ℤ) ^ 2
  set base288_CG : ℤ := 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - 3 * ((q : ℤ) + 1) - (q : ℤ) - 3 * ((q : ℤ) + 2)) -
      36 * (q : ℤ) ^ 2
  have hpt_B : e + 3 ≤ d2 → r < N.card + d2 →
      ∀ t < m2,
        base288_G - 576 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2 ≤
          288 * (q : ℤ) ^ 2 * (f (k - t) - 2 * (e : ℤ) ^ 2) := by
    intro hed2 hNd2 t htm2
    have hft := f_subdiag_ge_dp_pair (q := q) (r := r) (c := 1) (k := k) (b := b)
      (nCard := N.card) (e := e) (x := x) (d := d2) (t := t) (ds := [d1, d2])
      (by omega) (by simp) (by omega) (by simpa [hrp_eq] using hNcard)
    have hdp := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := 1) (d := d2) (a := a) (b := b) (t := t)
      (X_n := X_n) (Y_n := Y_n) (D_xy := 6 * (q : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa [hrp_eq] using hphi_M0 t htm2) (by simpa [hrp_eq] using hphi_cap_s t htm2)
      (by omega) (by simpa [hrp_eq] using hphi_Aa_nn t htm2) hX19 hY_lb
    have hbillB := billSubdiag_pLinC_B_le (q := q) (r := r) (c := 1) (d := d2) (d_hi := d2) (e := e)
      (nCard := N.card) (x := x) hc_eq le_rfl (by omega) (by omega)
      (by simpa [hrp_eq] using hNcard) hNpos hNd2 (by omega)
    rw [hrpZ] at hft; rw [hrp_eq] at hbillB
    have hmul_ft := mul_le_mul_of_nonneg_left hft (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ) ^ 2)
    have hmul_bB := mul_le_mul_of_nonneg_left hbillB (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
    have hsub_sq : ((d2 - 1 : ℕ) : ℤ) ^ 2 = (d2 : ℤ) ^ 2 - 2 * (d2 : ℤ) + 1 := by
      rw [Nat.cast_sub (by omega)]; ring
    rw [hsub_sq] at hmul_bB
    have hmul_qd := mul_le_mul_of_nonneg_left hqd_d2 (by positivity : (0 : ℤ) ≤ 64 * (q : ℤ) ^ 2)
    have hmul_cg := mul_le_mul_of_nonneg_left hc_gain_d2 (by positivity : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2)
    have hp2Z : 3 * (peelCap q (rp + d2) : ℤ) ≤ 3 + (q : ℤ) := by
      have : (peelCap q (rp + d2) : ℤ) ≤ 1 + (d2 : ℤ) := by exact_mod_cast hpeel2
      have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
      linarith
    have hmul_p2 := mul_le_mul_of_nonneg_left hp2Z (by positivity : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2)
    have he1 : 8 * (6 * (q : ℤ)) ^ 2 = 288 * (q : ℤ) ^ 2 := by ring
    have he2 : (6 * (q : ℤ)) ^ 2 = 36 * (q : ℤ) ^ 2 := by ring
    rw [he1, he2] at hdp
    rw [Nat.cast_one] at hmul_ft
    dsimp only [a, f, base288_G] at hdp ⊢
    linarith only [hmul_ft, hdp, hmul_bB, hmul_qd, hmul_cg, hmul_p2]
  -- Step 4: 3-way split on `e` (Case C, Case B2, Case B1)!
  by_cases hC_or : d2 ≤ e + 2 ∨ N.card + d2 ≤ r
  · -- Case C for global `q + 2` (`MULT_GC = 93312`)!
    have hpt_C : ∀ t ∈ Ico 0 m2,
        base288_CG - 576 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2 ≤
          288 * (q : ℤ) ^ 2 * f (k - t) := by
      intro t ht
      have htm2 : t < m2 := (mem_Ico.mp ht).2
      have hft := f_subdiag_ge_dp_pair (q := q) (r := r) (c := 1) (k := k) (b := b)
        (nCard := N.card) (e := e) (x := x) (d := d2) (t := t) (ds := [d1, d2])
        (by omega) (by simp) (by omega) (by simpa [hrp_eq] using hNcard)
      have hdp := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := 1) (d := d2) (a := a) (b := b) (t := t)
        (X_n := X_n) (Y_n := Y_n) (D_xy := 6 * (q : ℤ))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simpa [hrp_eq] using hphi_M0 t htm2) (by simpa [hrp_eq] using hphi_cap_s t htm2)
        (by omega) (by simpa [hrp_eq] using hphi_Aa_nn t htm2) hX19 hY_lb
      have hbillC := billSubdiag_pLinC_C_le hc_eq le_rfl (by omega) (by omega) hC_or (by omega)
        (by simpa [hrp_eq] using hNcard) hNpos
      rw [hrpZ] at hft hbillC; rw [hrp_eq] at hbillC
      have hmul_ft := mul_le_mul_of_nonneg_left hft (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ) ^ 2)
      have hmul_bC := mul_le_mul_of_nonneg_left hbillC (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
      have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
      have hd2_hi : 3 * (d2 : ℤ) ≤ (q : ℤ) := by dsimp only [d2]; omega
      have hmul_d2 : 192 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 2) - (q : ℤ)) ≤
          576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) := by
        have h1 : 192 * (q : ℤ) ^ 3 * ((q : ℤ) - 2) ≤ 192 * (q : ℤ) ^ 3 * (3 * (d2 : ℤ)) :=
          mul_le_mul_of_nonneg_left hd2_lo (by positivity)
        have h2 : 192 * (q : ℤ) ^ 2 * (3 * (d2 : ℤ)) ≤ 192 * (q : ℤ) ^ 2 * (q : ℤ) :=
          mul_le_mul_of_nonneg_left hd2_hi (by positivity)
        linarith
      have hpCZ : (peelCap q (2 * rp - 1) : ℤ) ≤ (q : ℤ) + 2 := by exact_mod_cast hpeelC
      have hmul_pC := mul_le_mul_of_nonneg_left hpCZ (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
      dsimp only [f, base288_CG]; linarith
    have hsum := sum_Ico_phi288_lower (Nat.zero_le m2) hpt_C
    rw [Nat.Ico_zero_eq_range] at hsum
    simp only [Nat.cast_zero] at hsum
    have hrhs_C2 : 2 * (((q : ℤ) + 1) * (k : ℤ) * (((q : ℤ) + 1) - 3 + 2 * (e : ℤ)) + 2 * ((q : ℤ) + 1) + 2 * (e : ℤ) - 2) ≤
        ((q : ℤ) + 1) * ((q : ℤ) - 3) * (3 * ((q : ℤ) + 1) - 3) + 4 * ((q : ℤ) + 1) - 4 := by
      have he_C : 2 * (((q : ℤ) + 1) * (k : ℤ) + 1) * (e : ℤ) ≤ 2 * ((q : ℤ) + 1) ^ 2 * (k : ℤ) := by
        have he1 : (e : ℤ) ≤ (q : ℤ) := by omega
        have h1 := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℤ) ≤ 2 * (((q : ℤ) + 1) * (k : ℤ) + 1))
        have h2 : (0 : ℤ) ≤ 2 * ((q : ℤ) + 1) * ((k : ℤ) - 1) + 2 := by
          have : (0 : ℤ) ≤ ((q : ℤ) + 1) * ((k : ℤ) - 1) := mul_nonneg (by omega) (by omega)
          linarith only [this]
        linarith
      have hk_C : 2 * (((q : ℤ) + 1) * (k : ℤ) * (3 * ((q : ℤ) + 1) - 3)) ≤
          ((q : ℤ) + 1) * ((q : ℤ) - 3) * (3 * ((q : ℤ) + 1) - 3) := by
        have h1 := mul_le_mul_of_nonneg_right hk_ubZ (mul_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ) + 1) (by omega : (0 : ℤ) ≤ 3 * ((q : ℤ) + 1) - 3))
        linarith
      linarith
    have hcert := global_q2_C_cert (q := q) (m2 := m2) (by omega) hm2_loZ hm2_hiZ
    have hmul_sum := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℤ) ≤ 54 * ((q : ℤ) + 1) ^ 3)
    have hmul_mas := mul_le_mul_of_nonneg_left hmaster (by positivity : (0 : ℤ) ≤ 93312 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 2)
    have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_C2 (by positivity : (0 : ℤ) ≤ 46656 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 2)
    have hpos : (0 : ℤ) < 54 * ((q : ℤ) + 1) ^ 3 * (6 * ((m2 : ℤ) - 0) * base288_CG -
          1728 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) -
          (24 * X_n ^ 2 * ((m2 : ℤ) - 0) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) +
            4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - 0 * (0 - 1) * (2 * 0 - 1)))) -
        46656 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 2 * (((q : ℤ) + 1) * ((q : ℤ) - 3) * (3 * ((q : ℤ) + 1) - 3) + 4 * ((q : ℤ) + 1) - 4) := by
      convert hcert using 1; dsimp only [base288_CG, X_n, Y_n]; ring
    linarith
  · push Not at hC_or
    by_cases hB2 : d1 ≤ e + 2
    · -- Case B2 for global `q + 2` (`MULT_GB2 = 2332800`, `5 * e ≥ q`)!
      have h5e : (q : ℤ) ≤ 5 * (e : ℤ) := by
        have hd1_lo : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
        omega
      have h25e : (q : ℤ) ^ 2 ≤ 25 * (e : ℤ) ^ 2 := by
        have hsq := mul_le_mul h5e h5e (by omega) (by omega)
        linarith only [hsq, sq (q : ℤ), sq (e : ℤ)]
      have he_abs : 2 * (((q : ℤ) + 1) * (k : ℤ) + 1) * (e : ℤ) ≤ ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) ^ 2 := by
        have h1 : (q : ℤ) ^ 2 * (q : ℤ) ≤ (7 * ((q : ℤ) + 1) * (m2 : ℤ)) * (5 * (e : ℤ)) :=
          mul_le_mul hm2_7 h5e (by positivity) (by positivity)
        have h2 : 35 * (((q : ℤ) + 1) * (q : ℤ)) ≤ (q : ℤ) ^ 2 * (q : ℤ) := by
          have : 35 * ((q : ℤ) + 1) ≤ (q : ℤ) ^ 2 := by nlinarith only [show (65 : ℤ) ≤ (q : ℤ) by omega]
          have := mul_le_mul_of_nonneg_right this (by omega : (0 : ℤ) ≤ (q : ℤ))
          linarith
        have hlin : 2 * (((q : ℤ) + 1) * (k : ℤ) + 1) ≤ ((q : ℤ) + 1) * (m2 : ℤ) * (e : ℤ) := by linarith
        have := mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg e)
        linarith
      have hsum := sum_Ico_phi288_lower (Nat.zero_le m2)
        (fun t ht => hpt_B (by omega) hC_or.2 t (mem_Ico.mp ht).2)
      rw [Nat.Ico_zero_eq_range] at hsum
      simp only [Nat.cast_zero] at hsum
      have hsum_shift : ∑ t ∈ range m2, (f (k - t) - 2 * (e : ℤ) ^ 2) =
          (∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2 := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
      rw [hsum_shift] at hsum
      have hmaster' : ((q : ℤ) + 1) * ((∑ t ∈ range m2, f (k - t)) - (m2 : ℤ) * (e : ℤ) ^ 2) ≤
          ((q : ℤ) + 1) * (k : ℤ) * (((q : ℤ) + 1) - 3) + 2 * ((q : ℤ) + 1) - 2 := by linarith
      have hrhs_B2 : 2 * (((q : ℤ) + 1) * (k : ℤ) * (((q : ℤ) + 1) - 3) + 2 * ((q : ℤ) + 1) - 2) ≤
          ((q : ℤ) + 1) * ((q : ℤ) - 3) * (((q : ℤ) + 1) - 3) + 4 * ((q : ℤ) + 1) - 4 := by
        have h1 := mul_le_mul_of_nonneg_right hk_ubZ (mul_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ) + 1) (by omega : (0 : ℤ) ≤ ((q : ℤ) + 1) - 3))
        linarith
      have hcert := global_q2_B2_cert (q := q) (m2 := m2) (by omega) hm2_loZ hm2_hiZ
      have hmul_sum := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℤ) ≤ 1350 * ((q : ℤ) + 1) ^ 3)
      have hbonus : 93312 * ((q : ℤ) + 1) ^ 3 * (q : ℤ) ^ 4 * (m2 : ℤ) ≤
          2332800 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 3 * ((m2 : ℤ) * (e : ℤ) ^ 2) := by
        have := mul_le_mul_of_nonneg_left h25e (by positivity : (0 : ℤ) ≤ 93312 * ((q : ℤ) + 1) ^ 3 * (q : ℤ) ^ 2 * (m2 : ℤ))
        linarith
      have hmul_mas := mul_le_mul_of_nonneg_left hmaster' (by positivity : (0 : ℤ) ≤ 2332800 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 2)
      have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_B2 (by positivity : (0 : ℤ) ≤ 1166400 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 2)
      have hpos : (0 : ℤ) < 1350 * ((q : ℤ) + 1) ^ 3 * (6 * ((m2 : ℤ) - 0) * base288_G -
            1728 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) -
            (24 * X_n ^ 2 * ((m2 : ℤ) - 0) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - 0 * (0 - 1)) +
              4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - 0 * (0 - 1) * (2 * 0 - 1)))) +
          93312 * ((q : ℤ) + 1) ^ 3 * (q : ℤ) ^ 4 * (m2 : ℤ) -
          1166400 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 2 * (((q : ℤ) + 1) * ((q : ℤ) - 3) * (((q : ℤ) + 1) - 3) + 4 * ((q : ℤ) + 1) - 4) := by
        convert hcert using 1; dsimp only [base288_G, X_n, Y_n]; ring
      have hlink : 1350 * ((q : ℤ) + 1) ^ 3 * (1728 * (q : ℤ) ^ 2 * ((∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2)) +
          2332800 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 3 * ((m2 : ℤ) * (e : ℤ) ^ 2) =
          2332800 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 2 * (((q : ℤ) + 1) * ((∑ t ∈ range m2, f (k - t)) - (m2 : ℤ) * (e : ℤ) ^ 2)) := by ring
      linarith only [hmul_sum, hbonus, hmul_mas, hmul_rhs, hpos, hlink]
    · -- Case B1 for global `q + 2` (`MULT_GB1 = 746496`)!
      have hed1 : e + 3 ≤ d1 := by omega
      have hpt1 : ∀ t ∈ range m1,
          (((q : ℤ) - 3) * ((q : ℤ) + 3) - 56 - 4 * (q : ℤ)) - 4 * (q : ℤ) * (t : ℤ) ≤
            8 * (f (k - t) - 2 * (e : ℤ) ^ 2) := by
        intro t ht
        have htm1 : t < m1 := mem_range.mp ht
        have hft := f_subdiag_ge_dp_pair (q := q) (r := r) (c := 1) (k := k) (b := b)
          (nCard := N.card) (e := e) (x := x) (d := d1) (t := t) (ds := [d1, d2])
          (by omega) (by simp) (by omega) (by simpa [hrp_eq] using hNcard)
        have hdp1 := dpMonoSubdiag_pLinC_pair_stage1 (q := q) (r := r) (c := 1) (d := d1) (a := a) (b := b) (t := t)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [hrp_eq] using hs1_cap t htm1)
        have hbill1 := billSubdiag_pLinC_B_le (d_hi := d2) hc_eq le_rfl (by omega) hed1
          (by simpa [hrp_eq] using hNcard) hNpos hC_or.2 (by omega)
        have hquad1 := stage1_d1_quad_lower (q := q) (c := 1) (by omega) (by omega)
        rw [hrpZ] at hft hdp1; rw [hrp_eq] at hbill1
        have hp1Z : 4 * (peelCap q (rp + d1) : ℤ) ≤ 4 + (q : ℤ) := by
          have : (peelCap q (rp + d1) : ℤ) ≤ 1 + (d1 : ℤ) := by exact_mod_cast hpeel1
          have hd1_hi : 4 * (d1 : ℤ) ≤ (q : ℤ) := by dsimp only [d1]; omega
          linarith
        have hd1t' : 4 * ((d1 - 1 : ℕ) : ℤ) * (t : ℤ) ≤ (q : ℤ) * (t : ℤ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [d1]; omega) (Nat.cast_nonneg t)
        push_cast at hft hdp1 hquad1
        dsimp only [a, f] at hdp1 ⊢
        dsimp only [d1] at hft hdp1 hbill1 hquad1 hp1Z hd1t' ⊢
        linarith only [hft, hdp1, hbill1, hquad1, hp1Z, hd1t']
      have hsum1 : 2 * (m1 : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3) - 56 - 4 * (q : ℤ)) -
          4 * (q : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1) ≤
          16 * (∑ t ∈ range m1, (f (k - t) - 2 * (e : ℤ) ^ 2)) := by
        have hs := sum_le_sum hpt1
        rw [← mul_sum] at hs
        have hs2 := mul_le_mul_of_nonneg_left hs (by omega : (0 : ℤ) ≤ 2)
        have hexp : 2 * (∑ t ∈ range m1, ((((q : ℤ) - 3) * ((q : ℤ) + 3) - 56 - 4 * (q : ℤ)) - 4 * (q : ℤ) * (t : ℤ))) =
            2 * (m1 : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3) - 56 - 4 * (q : ℤ)) -
              4 * (q : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1) := by
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
          have hlin := sum_range_linear_Z m1
          linear_combination -4 * (q : ℤ) * hlin
        linarith
      have hsum2 := sum_Ico_phi288_lower hm1_le_m2
        (fun t ht => hpt_B (by omega) hC_or.2 t (mem_Ico.mp ht).2)
      have hsplit_sum : (∑ t ∈ range m1, (f (k - t) - 2 * (e : ℤ) ^ 2)) +
          (∑ t ∈ Ico m1 m2, (f (k - t) - 2 * (e : ℤ) ^ 2)) =
          (∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2 := by
        rw [sum_range_add_sum_Ico _ hm1_le_m2, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
      have hmaster_B1 : 8 * (((q : ℤ) + 1) * ((∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2)) ≤
          4 * ((q : ℤ) + 1) * ((q : ℤ) - 3) * (((q : ℤ) + 1) - 3) + 16 * ((q : ℤ) + 1) - 16 + 7 * ((q : ℤ) + 1) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hk_ubZ (mul_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ) + 1) (by omega : (0 : ℤ) ≤ ((q : ℤ) + 1) - 3))
        linarith
      have hcert := global_q2_B1_cert (q := q) (m1 := m1) (m2 := m2) (by omega) hm1_loZ hm1_hiZ hm2_loZ hm2_hiZ
      have hmul1 := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℤ) ≤ 46656 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 3)
      have hmul2 := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℤ) ≤ 432 * ((q : ℤ) + 1) ^ 3)
      have hmulr := mul_le_mul_of_nonneg_left hmaster_B1 (by positivity : (0 : ℤ) ≤ 93312 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 2)
      have hmul_sp := congrArg (fun z => 746496 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 3 * z) hsplit_sum
      have hpos : (0 : ℤ) < 46656 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 3 * (2 * (m1 : ℤ) * (((q : ℤ) - 3) * ((q : ℤ) + 3) - 56 - 4 * (q : ℤ)) -
            4 * (q : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
          432 * ((q : ℤ) + 1) ^ 3 * (6 * ((m2 : ℤ) - (m1 : ℤ)) * base288_G -
            1728 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
            (24 * X_n ^ 2 * ((m2 : ℤ) - (m1 : ℤ)) - 24 * X_n * Y_n * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) +
              4 * Y_n ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)))) -
          93312 * (q : ℤ) ^ 2 * ((q : ℤ) + 1) ^ 2 * (4 * ((q : ℤ) + 1) * ((q : ℤ) - 3) * (((q : ℤ) + 1) - 3) + 16 * ((q : ℤ) + 1) - 16 + 7 * ((q : ℤ) + 1) ^ 2) := by
        convert hcert using 1; dsimp only [base288_G, X_n, Y_n]; ring
      linarith

/-- Universal non-emptiness of `bfs D V u (k + 1)` at `k + 2 ≤ q - q / 2` under `pLinC` floor:
if `bfs (k + 1) = ∅`, then `U = puncture D V u k` is out-closed, so `RelV` anti-symmetry at radius
`k + 1` (`2 * (k + 1) < q`) yields `2 * pLinC r c (k + 1) ≤ |U| - 1 = pLinC r c (k + 1) + e - 1`,
contradicting `e < r - c`! -/
private theorem bfs_next_nonempty_of_pLinC {D : CH.Digraph} {V : Finset ℕ} {u q r c k e : ℕ}
    (_hq4 : 4 ≤ q) (hcr : c < r) (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2) (he : e < r - c)
    (free : QFree D V q) (hu : u ∈ V)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLinC r c j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pLinC r c (k + 1) + e) :
    1 ≤ (bfs D V u (k + 1)).card := by
  classical
  by_contra! h0
  have hNempty : bfs D V u (k + 1) = ∅ := card_eq_zero.mp (by omega)
  set U := puncture D V u k
  have hU_eq : puncture D V u (k + 1) = U := by
    rw [puncture_succ, hNempty, union_empty]
  have hU_card : U.card = pLinC r c (k + 1) + e := by rw [← hU_eq]; exact prev
  have hU_sub : U ⊆ V := fun x hx => puncture_sub hu hx
  have hU_closed : ∀ v ∈ U, outN D V v ⊆ U := by
    intro v hv y hy
    have hstep := puncture_step free hu (by omega) hv hy
    rwa [hU_eq] at hstep
  have hwalk_in_U : ∀ {m v w}, v ∈ U → Walk D V v w m → w ∈ U := by
    intro m
    induction m with
    | zero => intro v w hv hw; cases hw; exact hv
    | succ m ih =>
      intro v w hv hw
      cases hw with
      | step hvb hvw w' => exact ih (hU_closed v hv (mem_outN.mpr ⟨hvb, hvw⟩)) w'
  have hpunc_sub_rel : ∀ z ∈ U, puncture D V z (k + 1) ⊆ U.filter (fun x => RelV D V (k + 1) z x) := by
    intro z hz x hx
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
    obtain ⟨_, hmk⟩ := mem_Icc.mp hm
    have hwk := bfs_depth m x hxm
    have hxU : x ∈ U := hwalk_in_U hz hwk
    have hne : z ≠ x := fun h => root_not_mem_puncture (h ▸ hx)
    exact mem_filter.mpr ⟨hxU, hne, m, hmk, hwk⟩
  have hdisj_in_out : ∀ z ∈ U,
      (U.filter (fun x => RelV D V (k + 1) x z)).card +
      (U.filter (fun x => RelV D V (k + 1) z x)).card ≤ U.card - 1 := by
    intro z hz
    have hdisj : Disjoint (U.filter (fun x => RelV D V (k + 1) x z))
        (U.filter (fun x => RelV D V (k + 1) z x)) := by
      apply disjoint_left.mpr
      intro x hx1 hx2
      obtain ⟨_, hxz_ne, m1, hm1_hi, wk1⟩ := mem_filter.mp hx1
      obtain ⟨_, _, m2, hm2_hi, wk2⟩ := mem_filter.mp hx2
      have hm1_pos : 1 ≤ m1 := by cases wk1 with | refl => exact (hxz_ne rfl).elim | step _ _ _ => omega
      exact free x (m1 + m2) (by omega) (by omega) (wk1.append wk2)
    have hsub : (U.filter (fun x => RelV D V (k + 1) x z)) ∪
        (U.filter (fun x => RelV D V (k + 1) z x)) ⊆ U.erase z := by
      intro x hx
      rcases mem_union.mp hx with h1 | h2
      · obtain ⟨hxU, hne, _⟩ := mem_filter.mp h1; exact mem_erase.mpr ⟨hne, hxU⟩
      · obtain ⟨hxU, hne, _⟩ := mem_filter.mp h2; exact mem_erase.mpr ⟨hne.symm, hxU⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hz] at hc
    exact hc
  have hsum_ub : (∑ z ∈ U, (U.filter (fun x => RelV D V (k + 1) x z)).card) +
      (∑ z ∈ U, (U.filter (fun x => RelV D V (k + 1) z x)).card) ≤ U.card * (U.card - 1) := by
    rw [← sum_add_distrib]
    calc ∑ z ∈ U, ((U.filter (fun x => RelV D V (k + 1) x z)).card +
            (U.filter (fun x => RelV D V (k + 1) z x)).card)
        ≤ ∑ _z ∈ U, (U.card - 1) := sum_le_sum hdisj_in_out
      _ = U.card * (U.card - 1) := sum_const_nat fun _ _ => rfl
  have hbal : (∑ z ∈ U, (U.filter (fun x => RelV D V (k + 1) x z)).card) =
      ∑ z ∈ U, (U.filter (fun x => RelV D V (k + 1) z x)).card :=
    (sum_outR_eq_sum_inR (U := U) (fun y x => RelV D V (k + 1) y x)).symm
  have hsum_lb : U.card * pLinC r c (k + 1) ≤ ∑ z ∈ U, (U.filter (fun x => RelV D V (k + 1) z x)).card := by
    calc U.card * pLinC r c (k + 1)
        = ∑ _z ∈ U, pLinC r c (k + 1) := (sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ z ∈ U, (U.filter (fun x => RelV D V (k + 1) z x)).card :=
          sum_le_sum fun z hz => (low z (hU_sub hz) (k + 1) (by omega)).trans (card_le_card (hpunc_sub_rel z hz))
  have h2mul : U.card * (2 * pLinC r c (k + 1)) ≤ U.card * (U.card - 1) := by
    rw [hbal] at hsum_ub; linarith
  have hP_lo : 2 * (r - c) + c ≤ pLinC r c (k + 1) := by
    unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte]
    have : 2 * (r - c) ≤ (r - c) * (k + 1) := by nlinarith
    omega
  have hU_pos : 0 < U.card := by omega
  have h2P_le : 2 * pLinC r c (k + 1) ≤ U.card - 1 := Nat.le_of_mul_le_mul_left h2mul hU_pos
  omega

/-- **Headline Theorem 1 (Generalized Parabolic Subdiagonal Collar Floor, `70 * r ^ 2 < q ^ 3`):**
For EVERY `(q, r)` with `q + 2 ≤ r` and `70 * r ^ 2 < q ^ 3` (ALL `r`, BOTH `r ≤ 2 * q` AND
`r > 2 * q, 3 * q, ...`!), letting `c = (r - 1) / q`, EVERY `q`-free `r`-out-regular digraph
of arbitrary order satisfies the sharp linear collar floor
`|puncture(u, j)| ≥ (r - c) * j + c` for all `1 ≤ j ≤ q - q / 2`!
(A `6.4×` collapse over `LinearCollarRelV.subdiag_lin_collar_floor_450`'s `450 * r ^ 2 < q ^ 3`,
with ZERO `q`-by-`q` tables!) -/
theorem subdiag_parabola_collar_floor_70 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hqr : q + 2 ≤ r) (hwedge : 70 * r ^ 2 < q ^ 3)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = r) :
    let c := (r - 1) / q
    ∀ j, 1 ≤ j → j ≤ q - q / 2 → ∀ u ∈ V, (r - c) * j + c ≤ (puncture D V u j).card := by
  intro c
  have hq74 : 74 ≤ q := by
    by_contra hle
    have hq_le : q ≤ 73 := by omega
    have h1 : q ^ 3 ≤ 73 * q ^ 2 := by
      have : q ^ 3 = q * q ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hq_le
    have h2 : (q + 2) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hqr 2
    by_cases hq46 : q ≤ 46
    · have h3 : q ^ 3 ≤ 46 * q ^ 2 := by
        have : q ^ 3 = q * q ^ 2 := by ring
        rw [this]; exact Nat.mul_le_mul_right _ hq46
      have h4 : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · have h3 : 70 * (q + 2) ^ 2 ≥ q ^ 3 := by nlinarith
      nlinarith
  have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h70c : 70 * c ≤ q := by
    have h1 : c * q ≤ r - 1 := Nat.div_mul_le_self (r - 1) q
    have h2 : 70 * r ≤ q * q := by nlinarith only [hqr, hwedge]
    have h3 : 70 * c * q ≤ q * q := by
      calc 70 * c * q = 70 * (c * q) := by ring
        _ ≤ 70 * r := Nat.mul_le_mul_left 70 (by omega)
        _ ≤ q * q := h2
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hcr : c < r := by omega
  have hgen : ∀ j ≤ q - q / 2, ∀ u ∈ V, pLinC r c j ≤ (puncture D V u j).card := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj u hu
      by_cases hj2 : j ≤ 2
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · simp [pLinC_zero, puncture_zero]
        · rw [pLinC_one (by omega), puncture_card, Icc_self, sum_singleton,
              bfs_one_eq_outN free (by omega) hu, reg u hu]
        · have h1 : (bfs D V u 1).card = r := by
            rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
          have h2 := bfs_layer2_ge_subdiag_gen free (by omega) (by omega) rfl (by omega) hu reg
          rw [pLinC_two (by omega), puncture_card, show Icc 1 2 = {1, 2} by decide,
              sum_pair (by decide : (1 : ℕ) ≠ 2)]
          omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        have low : ∀ v ∈ V, ∀ s, s < k + 2 → pLinC r c s ≤ (puncture D V v s).card :=
          fun v hv s hs => ih s hs (by omega) v hv
        obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
        by_contra! hlt
        rw [puncture_next_card, show k + 1 + 1 = k + 2 by omega] at hlt
        rw [pLinC_succ (by omega : 1 ≤ k + 1)] at hlt
        have he : e < r - c := by omega
        have hshort : (bfs D V u (k + 2)).card + (e + c) < r := by omega
        obtain ⟨x, hUcard⟩ := Nat.exists_eq_add_of_le (low u hu k (by omega))
        have hprev_split : (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card :=
          puncture_next_card D V u k
        have hNcard : (bfs D V u (k + 1)).card + x = (r - c) + e := by
          rw [pLinC_succ (by omega : 1 ≤ k)] at prev
          omega
        have hNpos : 1 ≤ (bfs D V u (k + 1)).card :=
          bfs_next_nonempty_of_pLinC (by omega) hcr (by omega) hj he free hu low prev
        exact pLinC_wedge70_step_core hq74 hqr hwedge rfl hc1 hcr free hu reg (by omega) hj he
          low hUcard hNcard hNpos hshort
  intro j hj1 hj u hu
  have h := hgen j hj u hu
  unfold pLinC at h; simp only [show j ≠ 0 by omega, ↓reduceIte] at h
  exact h

/-- **Corollary (`subdiag_pLin_collar_floor_70`):** Direct `r ≤ 2 * q` specialization of
`subdiag_parabola_collar_floor_70`, dropping `LinearCollarRelV.subdiag_lin_collar_floor_450`'s
constant from `450` to `70` (`6.4×` improvement, ZERO tables)! -/
theorem subdiag_pLin_collar_floor_70 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hqr : q + 2 ≤ r) (hr2q : r ≤ 2 * q) (hwedge : 70 * r ^ 2 < q ^ 3)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = r) :
    ∀ j, 1 ≤ j → j ≤ q - q / 2 → ∀ u ∈ V, (r - 1) * j + 1 ≤ (puncture D V u j).card := by
  have h1 := subdiag_parabola_collar_floor_70 hqr hwedge free reg
  have hc1 : (r - 1) / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  simpa [hc1] using h1

/-- **Headline Theorem 2 (Uniform Global `r = q + 2` Linear Collar Floor for ALL `65 ≤ q`):**
For EVERY `q ≥ 65`, EVERY `q`-free `(q + 2)`-out-regular digraph of arbitrary order satisfies
`|puncture(u, j)| ≥ (q + 1) * j + 1` for all `1 ≤ j ≤ q - q / 2`!
(A `3.6×` uniform collapse over `LinearCollarRelV.subdiag_lin_collar_floor_q2_ge_232`'s `232`,
with ZERO `q`-by-`q` tables!) -/
theorem subdiag_lin_collar_floor_q2_ge_65 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq65 : 65 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 2) :
    ∀ j, 1 ≤ j → j ≤ q - q / 2 → ∀ u ∈ V, (q + 1) * j + 1 ≤ (puncture D V u j).card := by
  have hgen : ∀ j ≤ q - q / 2, ∀ u ∈ V, pLinC (q + 2) 1 j ≤ (puncture D V u j).card := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj u hu
      by_cases hj2 : j ≤ 2
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · simp [pLinC_zero, puncture_zero]
        · rw [pLinC_one (by omega), puncture_card, Icc_self, sum_singleton,
              bfs_one_eq_outN free (by omega) hu, reg u hu]
        · have h1 : (bfs D V u 1).card = q + 2 := by
            rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
          have h2 := bfs_layer2_ge_subdiag free (by omega) (by omega) (by omega) hu reg
          rw [pLinC_two (by omega), puncture_card, show Icc 1 2 = {1, 2} by decide,
              sum_pair (by decide : (1 : ℕ) ≠ 2)]
          omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        have low : ∀ v ∈ V, ∀ s, s < k + 2 → pLinC (q + 2) 1 s ≤ (puncture D V v s).card :=
          fun v hv s hs => ih s hs (by omega) v hv
        obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
        by_contra! hlt
        rw [puncture_next_card, show k + 1 + 1 = k + 2 by omega] at hlt
        rw [pLinC_succ (by omega : 1 ≤ k + 1)] at hlt
        have he : e < q + 1 := by omega
        have hshort : (bfs D V u (k + 2)).card + (e + 1) < q + 2 := by omega
        obtain ⟨x, hUcard⟩ := Nat.exists_eq_add_of_le (low u hu k (by omega))
        have hprev_split : (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card :=
          puncture_next_card D V u k
        have hNcard : (bfs D V u (k + 1)).card + x = (q + 1) + e := by
          rw [pLinC_succ (by omega : 1 ≤ k)] at prev
          omega
        have hNpos : 1 ≤ (bfs D V u (k + 1)).card :=
          bfs_next_nonempty_of_pLinC (by omega) (by omega) (by omega) hj (by omega) free hu low prev
        exact pLin_q2_ge_65_step_core hq65 free hu reg (by omega) hj he
          low hUcard hNcard hNpos hshort
  intro j hj1 hj u hu
  have h := hgen j hj u hu
  unfold pLinC at h; simp only [show j ≠ 0 by omega, ↓reduceIte, show q + 2 - 1 = q + 1 by omega] at h
  exact h

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.subdiag_parabola_collar_floor_70' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag_parabola_collar_floor_70
/-- info: 'LeanCH.Subdiagonal.subdiag_pLin_collar_floor_70' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag_pLin_collar_floor_70
/-- info: 'LeanCH.Subdiagonal.subdiag_lin_collar_floor_q2_ge_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag_lin_collar_floor_q2_ge_65
