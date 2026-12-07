import checkpoints.subdiagonal.BiregPAltCerts
import checkpoints.subdiagonal.NestedSuperRelV
import checkpoints.subdiagonal.Weapon6ChordPivot
import checkpoints.subdiagonal.BallWalkAllow1
import checkpoints.subdiagonal.SubdiagonalFinite

/-!
# Unconditional All-`q` `P_alt`, Complete-Fan Forcing (`q ≥ 9`), & Bi-Regular Subdiagonal CH (`q ≥ 1`)
(`checkpoints/subdiagonal/BiregularAllQ.lean`)

Bridges the zero-import pure-`Nat` kernel certificates in `BiregPAltCerts` (`q ∈ 9..45` for `P_alt`,
`q ∈ 9..44` for Complete-Fan / Bi-Regular, plus Weapon 6 certificates `cert_q12_w6a`, `cert_q14_w6b`)
with `NestedSuperRelV`, `Weapon6ChordPivot`, `BallWalkAllow1`, and `SubdiagonalFinite` to prove three
unconditional all-`q` theorems (zero `sorry`, zero `native_decide`, standard axioms only):

1. **`pAlt_all_ge_9`:**
   For ALL `q ≥ 9`, every `q`-free `(q + 1)`-out-regular host `(D, V)` satisfies
   `(q + 1) * j - j / 2 ≤ (puncture D V u j).card` for all `j ≤ q - q / 2` and `u ∈ V`.
2. **`subdiag1_forces_complete_fan_all_ge_9`:**
   For ALL `q ≥ 9`, every nonempty `q`-free `(q + 1)`-out-regular host `(D, V)` with
   `V.card ≤ q * (q + 1)` MUST contain a `C_{q+1}` complete fan `(N, T)`.
3. **`biregular_subdiag1_ch_all`:**
   For ALL `q ≥ 1`, every nonempty `q`-free `(q + 1)`-bi-regular host `(D, V)` satisfies
   `q * (q + 1) < V.card`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results
open LeanCH.Subdiagonal.BiregCerts

/-! ### 1. Pure-`Nat` Bridge Lemmas (`BiregPAltCerts` ↔ `Subdiagonal`) -/

private theorem cForceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : cForceNat x f = f x := by
  cases x <;> rfl

private theorem cForceNatList_eq {α : Type} :
    ∀ (xs : List ℕ) (f : List ℕ → α), cForceNatList xs f = f xs
  | [], _ => rfl
  | x :: xs, f => by simp only [cForceNatList, cForceNat_eq, cForceNatList_eq]

private theorem cForceTbl_eq {α : Type} :
    ∀ (tbl : List (ℕ × List ℕ)) (f : List (ℕ × List ℕ) → α), cForceTbl tbl f = f tbl
  | [], _ => rfl
  | (a, xs) :: rest, f => by simp only [cForceTbl, cForceNat_eq, cForceNatList_eq, cForceTbl_eq]

private theorem cForcePairSpine_eq {α : Type} :
    ∀ (tbl : List (ℕ × List ℕ)) (f : List (ℕ × List ℕ) → α), cForcePairSpine tbl f = f tbl
  | [], _ => rfl
  | (a, xs) :: rest, f => by simp only [cForcePairSpine, cForceNat_eq, cForcePairSpine_eq]

private theorem cForceTailTbl_eq {α : Type} :
    ∀ (tbl : List (ℕ × List ℕ)) (f : List (ℕ × List ℕ) → α),
      cForceTailTbl tbl f = f (tbl.map (fun p => (p.1, p.2.tail)))
  | [], _ => rfl
  | (_, []) :: rest, _f => cForceTailTbl_eq rest _
  | (_, _ :: _) :: rest, _f => cForceTailTbl_eq rest _

private theorem ble_eq_decide (a b : ℕ) : a.ble b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hb : a.ble b with
    | false => rfl
    | true => exact (h (Nat.ble_eq.mp hb)).elim

private theorem blt_eq_decide (a b : ℕ) : a.blt b = decide (a < b) := by
  by_cases h : a < b
  · rw [Nat.blt_eq.mpr h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hb : a.blt b with
    | false => rfl
    | true => exact (h (Nat.blt_eq.mp hb)).elim

private theorem beq_eq_decide : ∀ (a b : ℕ), a.beq b = decide (a = b)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => by
    change a.beq b = decide (a + 1 = b + 1)
    rw [beq_eq_decide a b]
    by_cases h : a = b <;> simp [h]

private theorem cNatMax_eq (a b : ℕ) : cNatMax a b = max a b := by
  unfold cNatMax; simp only [cForceNat_eq, ble_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · have : b ≤ a := by omega
    simp [h, this]

private theorem cNatMin_eq (a b : ℕ) : cNatMin a b = min a b := by
  unfold cNatMin; simp only [cForceNat_eq, ble_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · have : b ≤ a := by omega
    simp [h, this]

private theorem cPeelCap_eq {q : ℕ} (hq : 1 ≤ q) : ∀ m, cPeelCap q m = peelCap q m
  | 0 => by unfold cPeelCap peelCap; simp [cForceNat_eq]
  | m + 1 => by
    rw [peelCap, ← cPeelCap_eq hq m]
    unfold cPeelCap
    simp only [cForceNat_eq]
    set k := m / q
    set r := m % q
    have hdiv : q * k + r = m := Nat.div_add_mod m q
    have hr : r < q := Nat.mod_lt m (by omega)
    by_cases hwrap : r + 1 = q
    · have hm1 : m + 1 = q * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hq1 : (m + 1) / q = k + 1 := by rw [hm1, Nat.mul_div_right _ (by omega)]
      have hrem : (m + 1) % q = 0 := by rw [hm1, Nat.mul_mod_right]
      rw [hq1, hrem, Nat.zero_mul, Nat.add_zero, Nat.add_sub_cancel]
      have hstep : q * (k + 1) * k = q * k * (k - 1) + 2 * (q * k) := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rw [hk0]; simp
        · zify [hkpos]; ring
      rw [hstep, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hmul : r * k + k = q * k := by rw [← Nat.add_one_mul, hwrap]
      omega
    · have hm1 : m + 1 = r + 1 + q * k := by omega
      have hq1 : (m + 1) / q = k := by
        rw [hm1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hrem : (m + 1) % q = r + 1 := by
        rw [hm1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hq1, hrem]
      have : (r + 1) * k = r * k + k := by ring
      omega

private theorem cPeelSharpAux_eq {q : ℕ} (hq : 1 ≤ q) :
    ∀ (fuel n h : ℕ), h ≤ fuel → cPeelSharpAux fuel q n h = peelSharp q n h
  | 0, _, 0, _ => by simp [cPeelSharpAux, peelSharp]
  | 0, _, _ + 1, hf => by omega
  | _ + 1, _, 0, _ => by simp [cPeelSharpAux, peelSharp]
  | fuel + 1, n, h + 1, hf => by
    unfold cPeelSharpAux
    conv_rhs => unfold peelSharp
    simp only [cForceNat_eq]
    simp only [ble_eq_decide, blt_eq_decide, beq_eq_decide, cNatMax_eq, cNatMin_eq,
      cPeelCap_eq hq]
    by_cases h1 : n ≤ q
    · simp [h1]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 2 * q < n
      · simp [h2]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hk1 : n - q = 1
        · simp [hk1]
        · simp only [hk1, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hk2 : n - q = 2 ∧ 2 ≤ h + 1
          · simp [hk2.1, hk2.2]
          · have hk2b : (decide (n - q = 2) && decide (2 ≤ h + 1)) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              by_cases ha : n - q = 2
              · exact Or.inr fun hb => hk2 ⟨ha, hb⟩
              · exact Or.inl ha
            simp only [hk2, hk2b, Bool.false_eq_true, ↓reduceIte]
            have hp1 : 1 ≤ min (h + 1) (max 1 (q / (2 * (n - q) - 1))) := by omega
            rw [cPeelSharpAux_eq hq fuel (n - 1) h (by omega),
                cPeelSharpAux_eq hq fuel (n - min (h + 1) (max 1 (q / (2 * (n - q) - 1))))
                  (h + 1 - min (h + 1) (max 1 (q / (2 * (n - q) - 1)))) (by omega)]

private theorem cPeelSharp_eq {q : ℕ} (hq : 1 ≤ q) (n h : ℕ) :
    cPeelSharp q n h = peelSharp q n h :=
  cPeelSharpAux_eq hq h n h le_rfl

private theorem cDpStep_eq (q d Mp Mc : ℕ) : cDpStep q d Mp Mc = dpStep q d Mp Mc false := by
  unfold cDpStep dpStep
  simp only [cForceNat_eq]
  simp only [ble_eq_decide, blt_eq_decide, cNatMax_eq, cNatMin_eq, Nat.le_zero,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.max_zero]
  by_cases h0 : Mc = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : Mc ≤ q * d <;> by_cases h2 : 0 < Mc - Mp <;> simp [h1, h2]

private theorem dpStep_zero_of_gt {q d Mp Mc : ℕ} (hq : 0 < q) (hgt : q * d < Mc) :
    dpStep q d Mp Mc false = 0 := by
  unfold dpStep; dsimp only
  have hM0 : Mc ≠ 0 := by omega
  have hdiv : d + 1 ≤ (Mc + q - 1) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    have : (d + 1) * q = q * d + q := by ring
    omega
  simp only [hM0, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
    show ¬(Mc ≤ q * d ∧ 0 < Mc - Mp) by omega,
    show d + 1 - (Mc + q - 1) / q = 0 by omega, Nat.min_zero, Nat.max_zero]

private theorem dpIter_self_of_step_zero {q d : ℕ} :
    ∀ steps Mp Mc, dpStep q d Mp Mc false = 0 → dpIter q d steps Mc Mc false = Mc
  | 0, _, _, _ => rfl
  | steps + 1, Mp, Mc, h0 => by
    unfold dpIter
    by_cases hgt : 0 < q ∧ q * d < Mc
    · rw [ite_eq_left hgt]
    · rw [ite_eq_right hgt]
      have hself : dpStep q d Mc Mc false = 0 := by
        unfold dpStep at h0 ⊢; dsimp only at h0 ⊢
        by_cases hM0 : Mc = 0
        · simp [hM0] at h0 ⊢; exact h0
        · simp only [hM0, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Nat.sub_self,
            Nat.lt_irrefl, and_false, Nat.max_zero] at h0 ⊢
          omega
      rw [hself, Nat.add_zero]
      exact dpIter_self_of_step_zero steps Mc Mc hself

private theorem cDpIter_eq (q d : ℕ) :
    ∀ steps Mp Mc, cDpIter q d steps Mp Mc = dpIter q d steps Mp Mc false
  | 0, _, _ => rfl
  | steps + 1, Mp, Mc => by
    unfold cDpIter dpIter
    rw [cForceNat_eq, cDpStep_eq, ble_eq_decide]
    by_cases hgt : 0 < q ∧ q * d < Mc
    · have hz := dpStep_zero_of_gt (Mp := Mp) hgt.1 hgt.2
      rw [ite_eq_left hgt]; simp [hz]
    · rw [ite_eq_right hgt]
      by_cases h0 : dpStep q d Mp Mc false = 0
      · simp only [Nat.le_zero, h0, decide_true, ↓reduceIte, Nat.add_zero]
        exact (dpIter_self_of_step_zero steps Mp Mc h0).symm
      · simp only [Nat.le_zero, h0, decide_false, Bool.false_eq_true, ↓reduceIte, cForceNat_eq]
        exact cDpIter_eq q d steps Mc (Mc + dpStep q d Mp Mc false)

private theorem cDpRawSharp_eq (q d R nmh mode t : ℕ) :
    cDpRawSharp q d R nmh mode t = dpRawSharp q d R nmh (cPVal q mode) t := by
  unfold cDpRawSharp dpRawSharp
  simp only [cForceNat_eq]
  simp only [ble_eq_decide, beq_eq_decide, cNatMax_eq, cDpStep_eq, cDpIter_eq]
  by_cases hRt : R ≤ t
  · simp [hRt]
  · simp only [hRt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases ht0 : t = 0
    · simp [ht0]
    · have ht1 : 1 ≤ t := by omega
      simp [ht0, ht1]

private theorem cDpMonoListAux_eq (q d R nmh mode : ℕ) :
    ∀ (rem t cur : ℕ),
      (t = 0 → cur = 0) →
      (1 ≤ t → cur = dpMonoSharp q d R nmh (cPVal q mode) (t - 1)) →
      cDpMonoListAux q d R nmh mode rem t cur =
        (List.range rem).map (fun i => dpMonoSharp q d R nmh (cPVal q mode) (t + i))
  | 0, _, _, _, _ => rfl
  | rem + 1, t, cur, h0, h1 => by
    unfold cDpMonoListAux
    rw [cDpRawSharp_eq, cNatMax_eq, cForceNat_eq]
    have hnxt : max cur (dpRawSharp q d R nmh (cPVal q mode) t) =
        dpMonoSharp q d R nmh (cPVal q mode) t := by
      cases t with
      | zero => rw [h0 rfl, Nat.zero_max]; rfl
      | succ t' => rw [h1 (Nat.succ_pos t'), Nat.add_sub_cancel]; rfl
    rw [hnxt, cDpMonoListAux_eq q d R nmh mode rem (t + 1) _ (by omega) (by intro _; simp)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    congr 1; omega

private theorem cDpMonoList_eq (q d R nmh mode k : ℕ) :
    cDpMonoList q d R nmh mode k = (List.range k).map (dpMonoSharp q d R nmh (cPVal q mode)) := by
  unfold cDpMonoList
  rw [cDpMonoListAux_eq q d R nmh mode k 0 0 (fun _ => rfl) (by omega)]
  simp

private theorem cEllNested_eq (q k R nCard hW loss mode j : ℕ) :
    cEllNested q k R nCard hW loss mode j = ellNested (q + 1) k R nCard hW loss (cPVal q mode) j := by
  unfold cEllNested ellNested ellTrue
  simp only [cForceNat_eq]
  simp only [ble_eq_decide, cNatMax_eq]
  by_cases h1 : R ≤ k - j
  · simp [h1]
  · by_cases h2 : k - j + 1 ≤ R <;> by_cases h3 : k - j + 2 ≤ R <;> simp [h1, h2, h3]

private theorem cBillNested_eq {q : ℕ} (hq : 1 ≤ q) (loss nCard hW d : ℕ) :
    cBillNested q loss nCard hW d = billNested q (q + 1) loss nCard hW d := by
  unfold cBillNested billNested
  simp only [cForceNat_eq]
  simp only [cNatMax_eq, beq_eq_decide, cPeelSharp_eq hq]
  by_cases h1 : loss = 0 <;> by_cases h2 : nCard = q + 1 <;> simp [h1, h2]

private theorem billNested_zero_eq_billSharp (q r loss nCard d : ℕ) :
    billNested q r loss nCard 0 d = billSharp q r loss nCard d := by
  unfold billNested billSharp; simp

private theorem billSharp_le_billSubdiag (q r loss nCard d : ℕ) :
    billSharp q r loss nCard d ≤ billSubdiag q r loss nCard d := by
  unfold billSharp billSubdiag; dsimp only
  split_ifs
  · omega
  · have := peelSharp_le_peelCap q nCard (max 1 (nCard + d - r)); omega

private theorem cAllDsValid_sound {q : ℕ} :
    ∀ {ds : List ℕ}, cAllDsValid q ds = true → ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q
  | [], _, _, h => by simp at h
  | d :: rest, hcert, d', hd' => by
    unfold cAllDsValid at hcert
    simp only [ble_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases List.mem_cons.mp hd' with rfl | hm
    · exact hcert.1
    · exact cAllDsValid_sound hcert.2 d' hm

private theorem cCheckRange_sound {f : ℕ → Bool} :
    ∀ {rem q0 q : ℕ}, cCheckRange f rem q0 = true → q0 ≤ q → q < q0 + rem → f q = true
  | 0, _, _, _, _, hlt => by omega
  | rem + 1, q0, q, hcert, hlo, hhi => by
    unfold cCheckRange at hcert
    rw [Bool.and_eq_true] at hcert
    by_cases hEq : q = q0
    · exact hEq ▸ hcert.1
    · exact cCheckRange_sound hcert.2 (by omega) (by omega)

private theorem cPVal_zero (q mode : ℕ) : cPVal q mode 0 = 0 := by
  unfold cPVal; simp only [beq_eq_decide, ble_eq_decide, decide_eq_true_eq]
  split_ifs <;> omega

private theorem cPVal_mono (q mode : ℕ) (s : ℕ) :
    cPVal q mode s ≤ cPVal q mode (s + 1) := by
  unfold cPVal; simp only [beq_eq_decide, ble_eq_decide, decide_eq_true_eq]
  have hmul : (q + 1) * (s + 1) = (q + 1) * s + (q + 1) := by ring
  split_ifs <;> omega

private theorem cPVal_mode0_eq (q s : ℕ) : cPVal q 0 s = pAlt q s := rfl

private theorem cPVal_mode1_eq (q s : ℕ) : cPVal q 1 s = (q + 1) * s := by
  unfold cPVal; simp [beq_eq_decide]

private theorem cPVal_mode2_eq (q s : ℕ) :
    cPVal q 2 s = (q + 1) * s - (if q / 2 ≤ s then 1 else 0) := by
  unfold cPVal; simp [beq_eq_decide, ble_eq_decide]

private theorem cNxBase_mode0 (q k : ℕ) :
    cNxBase q k 0 = (q + 1) - ((k + 1) / 2 - k / 2) := rfl

private theorem cNxBase_mode1 (q k : ℕ) : cNxBase q k 1 = q + 1 := rfl

private theorem cNxBase_mode2 (q k : ℕ) :
    cNxBase q k 2 = if k = q / 2 - 1 then q else q + 1 := by
  change (if k.beq (q / 2 - 1) then q else q + 1) = _
  simp [beq_eq_decide]

private theorem cLossBase_mode0 (q k : ℕ) :
    cLossBase q k 0 = (k + 2) / 2 - (k + 1) / 2 := rfl

private theorem cLossBase_mode1 (q k : ℕ) :
    cLossBase q k 1 = if q % 2 = 1 ∧ k = q / 2 - 1 then 1 else 0 := by
  change (if (q % 2).beq 1 && k.beq (q / 2 - 1) then 1 else 0) = _
  simp [beq_eq_decide]

private theorem cLossBase_mode2 (q k : ℕ) :
    cLossBase q k 2 = if k = q / 2 - 2 then 1 else 0 := by
  change (if k.beq (q / 2 - 2) then 1 else 0) = _
  simp [beq_eq_decide]

private theorem sum_Icc_cPVal_diff (q mode : ℕ) :
    ∀ k, ∑ j ∈ Icc 1 k, (cPVal q mode j - cPVal q mode (j - 1)) = cPVal q mode k
  | 0 => by simp [cPVal_zero]
  | k + 1 => by
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), sum_Icc_cPVal_diff q mode k, Nat.add_sub_cancel]
    have hle := cPVal_mono q mode k
    omega

/-! ### 2. Soundness of `cMaxConcProd`, `cBillBoxCoupled`, and `cBillPlusXBox` -/

private theorem peelCap_add_sub_b (q a : ℕ) :
    ∀ h, peelCap q (a + h) - peelCap q a = ∑ j ∈ Finset.range h, (a + j) / q
  | 0 => by simp
  | h + 1 => by
    have hstep : peelCap q (a + (h + 1)) = peelCap q (a + h) + (a + h) / q := by
      rw [show a + (h + 1) = (a + h) + 1 by omega]; rfl
    rw [hstep, sum_range_succ, Nat.sub_add_comm (peelCap_mono (Nat.le_add_right a h)),
      peelCap_add_sub_b q a h]

private theorem peelCap_sub_mono_b {q n1 n2 h1 h2 : ℕ}
    (hh1 : h1 ≤ n1) (hh2 : h2 ≤ n2) (hh : h1 ≤ h2) (hbase : n1 - h1 ≤ n2 - h2) :
    peelCap q n1 - peelCap q (n1 - h1) ≤ peelCap q n2 - peelCap q (n2 - h2) := by
  have e1 : peelCap q n1 - peelCap q (n1 - h1) = ∑ j ∈ Finset.range h1, (n1 - h1 + j) / q := by
    have := peelCap_add_sub_b q (n1 - h1) h1
    rwa [Nat.sub_add_cancel hh1] at this
  have e2 : peelCap q n2 - peelCap q (n2 - h2) = ∑ j ∈ Finset.range h2, (n2 - h2 + j) / q := by
    have := peelCap_add_sub_b q (n2 - h2) h2
    rwa [Nat.sub_add_cancel hh2] at this
  rw [e1, e2]
  calc ∑ j ∈ Finset.range h1, (n1 - h1 + j) / q
      ≤ ∑ j ∈ Finset.range h1, (n2 - h2 + j) / q :=
        sum_le_sum fun _ _ => Nat.div_le_div_right (by omega)
    _ ≤ ∑ j ∈ Finset.range h2, (n2 - h2 + j) / q :=
        sum_le_sum_of_subset (Finset.range_mono hh)

private theorem cMaxConcProd_sound {a0 b0 span t : ℕ} (ht : t ≤ span) (htb : t ≤ b0) :
    (a0 + t) * (b0 - t) ≤ cMaxConcProd a0 b0 span := by
  unfold cMaxConcProd
  simp only [ble_eq_decide, cForceNat_eq]
  by_cases h1 : b0 ≤ a0
  · simp only [h1, decide_true, ↓reduceIte]
    have hZ : (((a0 + t) * (b0 - t) : ℕ) : ℤ) ≤ ((a0 * b0 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub htb, Nat.cast_mul]
      have h1Z : (b0 : ℤ) ≤ (a0 : ℤ) := by exact_mod_cast h1
      have htZ : (0 : ℤ) ≤ (t : ℤ) := Nat.cast_nonneg t
      nlinarith [mul_nonneg htZ (show (0 : ℤ) ≤ (a0 : ℤ) - (b0 : ℤ) by omega), sq_nonneg (t : ℤ)]
    exact Nat.cast_le.mp hZ
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : a0 + 2 * span ≤ b0
    · simp only [h2, decide_true, ↓reduceIte]
      have hspb : span ≤ b0 := by omega
      have hZ : (((a0 + t) * (b0 - t) : ℕ) : ℤ) ≤ (((a0 + span) * (b0 - span) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub htb, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hspb]
        have h2Z : (a0 : ℤ) + 2 * (span : ℤ) ≤ (b0 : ℤ) := by exact_mod_cast h2
        have htZ : (t : ℤ) ≤ (span : ℤ) := by exact_mod_cast ht
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ (span : ℤ) - (t : ℤ) by omega)
          (show (0 : ℤ) ≤ (b0 : ℤ) - (a0 : ℤ) - (span : ℤ) - (t : ℤ) by omega)]
      exact Nat.cast_le.mp hZ
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      set s := a0 + b0
      set A := a0 + t
      set B := b0 - t
      have hsum : A + B = s := by dsimp only [A, B, s]; omega
      rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiv1 : s / 2 = m := by omega
        have hdiv2 : (s + 1) / 2 = m := by omega
        rw [hdiv1, hdiv2]
        have hsN : A + B = 2 * m := by omega
        have hZ : (4 : ℤ) * ((A : ℤ) * (B : ℤ)) ≤ (4 : ℤ) * ((m : ℤ) * (m : ℤ)) := by
          have hsZ : (A : ℤ) + (B : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hsN
          nlinarith [sq_nonneg ((A : ℤ) - (B : ℤ))]
        have h4 : 4 * (A * B) ≤ 4 * (m * m) := by exact_mod_cast hZ
        omega
      · have hdiv1 : s / 2 = m := by omega
        have hdiv2 : (s + 1) / 2 = m + 1 := by omega
        rw [hdiv1, hdiv2]
        have hsN : A + B = 2 * m + 1 := by omega
        have hne : (A : ℤ) ≠ (B : ℤ) := fun heq => by
          have : A = B := by exact_mod_cast heq
          omega
        have hdiff1 : (1 : ℤ) ≤ ((A : ℤ) - (B : ℤ)) ^ 2 := by
          have hnz : (A : ℤ) - (B : ℤ) ≠ 0 := sub_ne_zero.mpr hne
          rcases lt_or_gt_of_ne hnz with hlt | hgt <;> nlinarith
        have hZ : (4 : ℤ) * ((A : ℤ) * (B : ℤ)) ≤ (4 : ℤ) * ((m : ℤ) * ((m : ℤ) + 1)) := by
          have hsZ : (A : ℤ) + (B : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hsN
          nlinarith
        have h4 : 4 * (A * B) ≤ 4 * (m * (m + 1)) := by exact_mod_cast hZ
        omega

set_option maxHeartbeats 800000 in
private theorem cBillBoxCoupled_sound {q lb nx d e0 e1 x0 e N x : ℕ}
    (hq1 : 1 ≤ q) (hd2 : 2 ≤ d) (hdq : d ≤ q) (hnx : nx ≤ q + 1) (he1_bd : e1 + lb ≤ q - 1)
    (he0 : e0 ≤ e) (he1 : e ≤ e1) (hx0 : x0 ≤ x) (hN1 : 1 ≤ N) (hNx : N + x = nx + e) :
    billSubdiag q (q + 1) (e + lb) N d ≤ cBillBoxCoupled q lb nx d e0 e1 x0 := by
  -- First lift `N` up to `N' = nx + e - x0` via `billSubdiag_mono_N_anti_loss`:
  set N' := nx + e - x0
  have hNN' : N ≤ N' := by dsimp only [N']; omega
  have hN'2q : N' ≤ 2 * q := by dsimp only [N']; omega
  have hlift : billSubdiag q (q + 1) (e + lb) N d ≤ billSubdiag q (q + 1) (e + lb) N' d :=
    billSubdiag_mono_N_anti_loss hN1 hNN' le_rfl (by omega)
  refine hlift.trans ?_
  unfold cBillBoxCoupled
  simp only [cForceNat_eq, blt_eq_decide, ble_eq_decide, decide_eq_true_eq,
    cNatMax_eq, cNatMin_eq, cPeelCap_eq hq1]
  set vA := if d < e1 + lb + 1 then
      max 1 (nx + e1 - x0 + d - (q + 1)) +
        (peelCap q (nx + e1 - x0) - peelCap q (nx + e1 - x0 - max 1 (nx + e1 - x0 + d - (q + 1))))
    else 0
  by_cases hhigh : d < e + lb + 1
  · -- Branch A: `d - (e + lb + 1) = 0`!
    have hvA_le : vA ≤
        if e0 + lb + 1 ≤ d then
          let eB1 := min e1 (d - 1 - lb)
          let v1 := max vA (d - (e0 + lb))
          if q + 2 + x0 ≤ nx + eB1 + d then
            let eS := max e0 (q + 2 + x0 - (nx + d))
            let v2 := max v1 (cMaxConcProd (nx + eS + d - (q + 1 + x0)) (d - (eS + lb)) (eB1 - eS))
            if q + x0 < nx + eB1 then
              let eP := max eS (q + 1 + x0 - nx)
              max v2 (cMaxConcProd (nx + eP + d - (q + 1 + x0)) (d - (eP + lb) + 1) (eB1 - eP) - (d - 1))
            else v2
          else v1
        else vA := by
      dsimp only
      split_ifs <;> first
        | exact le_rfl
        | exact le_max_left _ _
        | exact (le_max_left _ _).trans (le_max_left _ _)
        | exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hhigh1 : d < e1 + lb + 1 := by omega
    have h0 : d - (e + lb + 1) = 0 := by omega
    unfold billSubdiag; dsimp only; rw [h0, Nat.mul_zero, Nat.add_zero]
    set nHi := nx + e1 - x0
    set h' := max 1 (N' + d - (q + 1))
    set hHi := max 1 (nHi + d - (q + 1))
    have hN'le : N' ≤ nHi := by dsimp only [N', nHi]; omega
    have hh'le : h' ≤ N' := by dsimp only [h']; omega
    have hhHile : hHi ≤ nHi := by dsimp only [hHi]; omega
    have hhh : h' ≤ hHi := by dsimp only [h', hHi]; omega
    have hbase : N' - h' ≤ nHi - hHi := by dsimp only [h', hHi]; omega
    have hpeel := peelCap_sub_mono_b (q := q) hh'le hhHile hhh hbase
    have hvA_eq : vA = hHi + (peelCap q nHi - peelCap q (nHi - hHi)) := by
      dsimp only [vA]; rw [ite_eq_left hhigh1]
    have hleA : h' + (peelCap q N' - peelCap q (N' - h')) ≤ vA := by rw [hvA_eq]; omega
    exact hleA.trans hvA_le
  · -- Branch B: `e + lb + 1 ≤ d`!
    have he0d : e0 + lb + 1 ≤ d := by omega
    rw [ite_eq_left he0d]
    set eB1 := min e1 (d - 1 - lb)
    have heB1 : e ≤ eB1 := by dsimp only [eB1]; omega
    set v1 := max vA (d - (e0 + lb))
    unfold billSubdiag; dsimp only
    set h' := max 1 (N' + d - (q + 1))
    have hmul_eq : h' + h' * (d - (e + lb + 1)) = h' * (d - (e + lb)) := by
      have : 1 + (d - (e + lb + 1)) = d - (e + lb) := by omega
      calc h' + h' * (d - (e + lb + 1)) = h' * (1 + (d - (e + lb + 1))) := by ring
        _ = h' * (d - (e + lb)) := by rw [this]
    rw [hmul_eq]
    by_cases hsmall : N' + d ≤ q + 1
    · have hv1_le : v1 ≤
          if q + 2 + x0 ≤ nx + eB1 + d then
            let eS := max e0 (q + 2 + x0 - (nx + d))
            let v2 := max v1 (cMaxConcProd (nx + eS + d - (q + 1 + x0)) (d - (eS + lb)) (eB1 - eS))
            if q + x0 < nx + eB1 then
              let eP := max eS (q + 1 + x0 - nx)
              max v2 (cMaxConcProd (nx + eP + d - (q + 1 + x0)) (d - (eP + lb) + 1) (eB1 - eP) - (d - 1))
            else v2
          else v1 := by
        dsimp only
        split_ifs <;> first
          | exact le_rfl
          | exact le_max_left _ _
          | exact (le_max_left _ _).trans (le_max_left _ _)
      have hh1 : h' = 1 := by dsimp only [h']; omega
      have hpeel0 : peelCap q N' = 0 := by rw [peelCap_le_of_le_two_q hN'2q]; omega
      rw [hh1, one_mul, hpeel0, Nat.zero_sub, Nat.add_zero]
      have : d - (e + lb) ≤ v1 := by dsimp only [v1]; omega
      exact this.trans hv1_le
    · have hcondS : q + 2 + x0 ≤ nx + eB1 + d := by dsimp only [N'] at hsmall; omega
      rw [ite_eq_left hcondS]
      set eS := max e0 (q + 2 + x0 - (nx + d))
      have heSe : eS ≤ e := by dsimp only [eS, N'] at hsmall ⊢; omega
      have hh'_eq : h' = (nx + eS + d - (q + 1 + x0)) + (e - eS) := by
        dsimp only [h', N', eS] at hsmall ⊢; omega
      have hb'_eq : d - (e + lb) = (d - (eS + lb)) - (e - eS) := by omega
      set v2 := max v1 (cMaxConcProd (nx + eS + d - (q + 1 + x0)) (d - (eS + lb)) (eB1 - eS))
      by_cases hN'q : N' ≤ q
      · have hpeel0 : peelCap q N' = 0 := by rw [peelCap_le_of_le_two_q hN'2q]; omega
        rw [hpeel0, Nat.zero_sub, Nat.add_zero, hh'_eq, hb'_eq]
        have hcp := cMaxConcProd_sound (a0 := nx + eS + d - (q + 1 + x0)) (b0 := d - (eS + lb))
          (span := eB1 - eS) (t := e - eS) (by clear v2 v1 vA; omega) (by clear v2 v1 vA; omega)
        have hv2_le : v2 ≤
            if q + x0 < nx + eB1 then
              let eP := max eS (q + 1 + x0 - nx)
              max v2 (cMaxConcProd (nx + eP + d - (q + 1 + x0)) (d - (eP + lb) + 1) (eB1 - eP) - (d - 1))
            else v2 := by
          dsimp only
          split_ifs <;> first | exact le_rfl | exact le_max_left _ _
        exact (hcp.trans (le_max_right v1 _)).trans hv2_le
      · have hcondP : q + x0 < nx + eB1 := by clear v2 v1 vA; dsimp only [N'] at hN'q; omega
        rw [ite_eq_left hcondP]
        set eP := max eS (q + 1 + x0 - nx)
        have hePe : eP ≤ e := by clear v2 v1 vA; dsimp only [eP, N'] at hN'q ⊢; omega
        have hpeel_le : peelCap q N' - peelCap q (N' - h') ≤ N' - q := by
          clear v2 v1 vA; rw [peelCap_le_of_le_two_q hN'2q]; omega
        have hident : h' * (d - (e + lb)) + (N' - q) = h' * (d - (e + lb) + 1) - (d - 1) := by
          clear v2 v1 vA
          have hh'N' : h' = (N' - q) + (d - 1) := by dsimp only [h']; omega
          have hmul1 : h' * (d - (e + lb) + 1) = h' * (d - (e + lb)) + h' := by ring
          omega
        have hh'P : h' = (nx + eP + d - (q + 1 + x0)) + (e - eP) := by
          clear v2 v1 vA; dsimp only [h', N', eP] at hsmall hN'q ⊢; omega
        have hb'P : d - (e + lb) + 1 = (d - (eP + lb) + 1) - (e - eP) := by clear v2 v1 vA; omega
        have hcp := cMaxConcProd_sound (a0 := nx + eP + d - (q + 1 + x0))
          (b0 := d - (eP + lb) + 1) (span := eB1 - eP) (t := e - eP)
          (by clear v2 v1 vA; omega) (by clear v2 v1 vA; omega)
        have hsub_le : h' * (d - (e + lb) + 1) - (d - 1) ≤
            cMaxConcProd (nx + eP + d - (q + 1 + x0)) (d - (eP + lb) + 1) (eB1 - eP) - (d - 1) := by
          rw [hh'P, hb'P]; exact Nat.sub_le_sub_right hcp (d - 1)
        calc h' * (d - (e + lb)) + (peelCap q N' - peelCap q (N' - h'))
            ≤ h' * (d - (e + lb)) + (N' - q) := Nat.add_le_add_left hpeel_le _
          _ = h' * (d - (e + lb) + 1) - (d - 1) := hident
          _ ≤ cMaxConcProd (nx + eP + d - (q + 1 + x0)) (d - (eP + lb) + 1) (eB1 - eP) - (d - 1) := hsub_le
          _ ≤ max v2 (cMaxConcProd (nx + eP + d - (q + 1 + x0)) (d - (eP + lb) + 1) (eB1 - eP) - (d - 1)) :=
              le_max_right v2 _

private theorem cBillPlusXBox_sound {q lb nx d e0 e1 x0 x1 e N x : ℕ}
    (hq1 : 1 ≤ q) (hd2 : 2 ≤ d) (hdq : d ≤ q) (hnx : nx ≤ q + 1) (he1_bd : e1 + lb ≤ q - 1)
    (he0 : e0 ≤ e) (he1 : e ≤ e1) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hN1 : 1 ≤ N) (hNx : N + x = nx + e) :
    billSubdiag q (q + 1) (e + lb) N d + x ≤ cBillPlusXBox q lb nx d e0 e1 x0 x1 := by
  unfold cBillPlusXBox
  simp only [cForceNat_eq, ble_eq_decide, decide_eq_true_eq, cNatMax_eq, cNatMin_eq]
  set c1 := cBillBoxCoupled q lb nx d e0 e1 x0 + x0
  have hc1_le : c1 ≤
      if nx + e0 + d ≤ q + 1 + x1 then
        max c1 (min (1 + (d - (e0 + lb + 1)) + x1) (max (d + nx - 1 - lb) (1 + x1)))
      else c1 := by
    split_ifs <;> omega
  by_cases hbig : q + 2 ≤ N + d
  · -- Case 1: `h = N + d - (q + 1) ≥ 1`, so `billSubdiag + x` decreases as `x` grows!
    set N0 := nx + e - x0
    have hN0_eq : N0 = N + (x - x0) := by dsimp only [N0]; omega
    have hstep : billSubdiag q (q + 1) (e + lb) N d + (x - x0) ≤
        billSubdiag q (q + 1) (e + lb) N0 d := by
      unfold billSubdiag; dsimp only
      set h := max 1 (N + d - (q + 1))
      set h0 := max 1 (N0 + d - (q + 1))
      have hh_eq : h = N + d - (q + 1) := by dsimp only [h]; omega
      have hh0_eq : h0 = h + (x - x0) := by dsimp only [h0]; omega
      have hmul : h * (d - (e + lb + 1)) ≤ h0 * (d - (e + lb + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have hpeel := peelCap_sub_mono_b (q := q) (n1 := N) (n2 := N0) (h1 := h) (h2 := h0)
        (by omega) (by omega) (by omega) (by omega)
      omega
    have hbox := cBillBoxCoupled_sound (x := x0) (N := N0) hq1 hd2 hdq hnx he1_bd he0 he1
      le_rfl (by omega) (by omega)
    have hle1 : billSubdiag q (q + 1) (e + lb) N d + x ≤ c1 := by dsimp only [c1]; omega
    exact hle1.trans hc1_le
  · -- Case 2: `N + d ≤ q + 1`, so `h = 1` and `peelCap q N = 0`!
    have hcond : nx + e0 + d ≤ q + 1 + x1 := by omega
    rw [ite_eq_left hcond]
    unfold billSubdiag; dsimp only
    have hh1 : max 1 (N + d - (q + 1)) = 1 := by omega
    have hpeel0 : peelCap q N = 0 := by rw [peelCap_le_of_le_two_q (by omega)]; omega
    rw [hh1, one_mul, hpeel0, Nat.zero_sub, Nat.add_zero]
    have h2a : 1 + (d - (e + lb + 1)) + x ≤ 1 + (d - (e0 + lb + 1)) + x1 := by omega
    have h2b : 1 + (d - (e + lb + 1)) + x ≤ max (d + nx - 1 - lb) (1 + x1) := by
      by_cases hed : e + lb + 1 ≤ d
      · have : 1 + (d - (e + lb + 1)) + x ≤ d + nx - 1 - lb := by omega
        exact this.trans (le_max_left _ _)
      · have : 1 + (d - (e + lb + 1)) + x ≤ 1 + x1 := by omega
        exact this.trans (le_max_right _ _)
    exact (le_min h2a h2b).trans (le_max_right c1 _)

/-! ### 3. Pure-`ℕ` Abel Wrapper, Nonempty Layer `k + 2`, Local Low-Depth, & Cap `SuperRelV` -/

private theorem abel_antitone_lower_nat {L : ℕ → Finset ℕ} {P g : ℕ → ℕ} {k x : ℕ}
    (hk1 : 1 ≤ k) (hP0 : P 0 = 0) (hPmono : ∀ s, P s ≤ P (s + 1))
    (hdisj : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L)
    (hpref : ∀ j, 1 ≤ j → j ≤ k → P j ≤ ((Icc 1 j).biUnion L).card)
    (hUcard : ((Icc 1 k).biUnion L).card = P k + x)
    (hanti : ∀ j, 1 ≤ j → j < k → g (j + 1) ≤ g j) :
    (∑ j ∈ Icc 1 k, (P j - P (j - 1)) * g j) + x * g k ≤ ∑ j ∈ Icc 1 k, (L j).card * g j := by
  have hZ := abel_antitone_lower (g := fun j => (g j : ℤ)) hk1 hP0 hdisj hpref hUcard
    (fun j hj1 hjk => Nat.cast_le.mpr (hanti j hj1 hjk))
  have hlhs : ((∑ j ∈ Icc 1 k, (P j - P (j - 1)) * g j : ℕ) : ℤ) =
      ∑ j ∈ Icc 1 k, ((P j : ℤ) - (P (j - 1) : ℤ)) * (g j : ℤ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hle : P (j - 1) ≤ P j := by
      have := hPmono (j - 1); rwa [show j - 1 + 1 = j by omega] at this
    rw [Nat.cast_mul, Nat.cast_sub hle]
  have hrhs : ((∑ j ∈ Icc 1 k, (L j).card * g j : ℕ) : ℤ) =
      ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * (g j : ℤ) := by
    rw [Nat.cast_sum]; refine sum_congr rfl fun j _ => Nat.cast_mul _ _
  have htot : (((∑ j ∈ Icc 1 k, (P j - P (j - 1)) * g j) + x * g k : ℕ) : ℤ) ≤
      ((∑ j ∈ Icc 1 k, (L j).card * g j : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, hlhs, hrhs]; exact hZ
  exact Nat.cast_le.mp htot

/-- Nonempty layer `k + 2` lemma: if `2 * (k + 1) ≤ q`, `|P(u, k + 1)| = P (k + 1) + e`,
`e ≤ P (k + 1)`, and `1 ≤ P (k + 1)`, then `1 ≤ (bfs D V u (k + 2)).card`! -/
private theorem layer_k2_pos_of_closed {D : CH.Digraph} {V : Finset ℕ} {u q k e : ℕ} {P : ℕ → ℕ}
    (free : QFree D V q) (hu : u ∈ V)
    (h2k1 : 2 * (k + 1) ≤ q)
    (low : ∀ v ∈ V, P (k + 1) ≤ (puncture D V v (k + 1)).card)
    (prev : (puncture D V u (k + 1)).card = P (k + 1) + e)
    (he : e ≤ P (k + 1)) (hPpos : 1 ≤ P (k + 1)) :
    1 ≤ (bfs D V u (k + 2)).card := by
  classical
  by_contra h0
  have hT0 : (bfs D V u (k + 2)).card = 0 := by omega
  let U := puncture D V u (k + 1)
  have hUV : U ⊆ V := puncture_sub hu
  have hclosed : ∀ v ∈ U, outN D V v ⊆ U := by
    intro v hv x hx
    have hx1 := puncture_step free hu (by omega : (k + 1) + 1 ≤ q) hv hx
    rw [puncture_succ] at hx1
    rcases mem_union.mp hx1 with h1 | h2
    · exact h1
    · exact absurd h2 (card_eq_zero.mp hT0 ▸ notMem_empty x)
  have hwalk_U : ∀ {m a b}, a ∈ U → Walk D V a b m → b ∈ U := by
    intro m a b ha w
    induction w with
    | refl => exact ha
    | step hv hab _ ih => exact ih (hclosed _ ha (mem_outN.mpr ⟨hv, hab⟩))
  have houtR : ∀ v ∈ U, P (k + 1) ≤ (U.filter (fun x => RelV D V (k + 1) v x)).card := by
    intro v hv
    have hsub : puncture D V v (k + 1) ⊆ U.filter (fun x => RelV D V (k + 1) v x) := by
      intro x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨_, hmk⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hxU : x ∈ U := hwalk_U hv hw
      have hne : v ≠ x := fun h => root_not_mem_puncture (h ▸ hx)
      exact mem_filter.mpr ⟨hxU, hne, m, hmk, hw⟩
    exact (low v (hUV hv)).trans (card_le_card hsub)
  have hpoint : ∀ z ∈ U,
      (U.filter (fun y => RelV D V (k + 1) y z)).card + 1 +
        (U.filter (fun x => RelV D V (k + 1) z x)).card ≤ U.card := by
    intro z hz
    let inR := U.filter (fun y => RelV D V (k + 1) y z)
    let outR := U.filter (fun x => RelV D V (k + 1) z x)
    have hdisj : Disjoint inR outR := disjoint_left.mpr fun w h1 h2 =>
      relV_asymm free h2k1 (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hsub : insert z (inR ∪ outR) ⊆ U :=
      insert_subset hz (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [inR, outR, relV_irrefl]), card_union_of_disjoint hdisj] at hc
    dsimp only [inR, outR] at hc; omega
  have hsum_eq := sum_outR_eq_sum_inR (U := U) (RelV D V (k + 1))
  have hsum_le : ∑ z ∈ U, ((U.filter (fun y => RelV D V (k + 1) y z)).card + 1 +
      (U.filter (fun x => RelV D V (k + 1) z x)).card) ≤ ∑ _z ∈ U, U.card :=
    sum_le_sum hpoint
  have hsum_lo : U.card * P (k + 1) ≤ ∑ z ∈ U, (U.filter (fun x => RelV D V (k + 1) z x)).card := by
    calc U.card * P (k + 1) = ∑ _z ∈ U, P (k + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum houtR
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum_le
  rw [← hsum_eq] at hsum_le
  have hUpos : 0 < U.card := by dsimp only [U]; omega
  have h2P : U.card * (2 * P (k + 1) + 1) ≤ U.card * U.card := by
    have : U.card * (2 * P (k + 1) + 1) = 2 * (U.card * P (k + 1)) + U.card := by ring
    omega
  have hcancel : 2 * P (k + 1) + 1 ≤ U.card := Nat.le_of_mul_le_mul_left h2P hUpos
  dsimp only [U] at hcancel; omega

/-- Local complete-fan-free low-depth step at `r = q + 1` (works for all 3 modes!). -/
private theorem low_depth_local_noFan_step {D : CH.Digraph} {V : Finset ℕ} {u q k d loss : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (bfs D V u (k + 1)) (bfs D V u (k + 2)))
    (hd1 : 1 ≤ d) (hdq : d ≤ q) (hkq : k + 2 ≤ q)
    (hNpos : 1 ≤ (bfs D V u (k + 1)).card)
    (hnq : (bfs D V u (k + 1)).card ≤ q * q)
    (hsafe_or : ((bfs D V u (k + 1)).card - 1) / q ≤ loss ∨
      (loss = 0 ∧ (bfs D V u (k + 1)).card = q + 1))
    (hbud : (puncture D V u k).card + billSubdiag q (q + 1) loss (bfs D V u (k + 1)).card d ≤ q * d) :
    q + 1 ≤ (bfs D V u (k + 2)).card + loss := by
  classical
  by_contra! hshort
  let U := puncture D V u k
  let N := bfs D V u (k + 1)
  let T := bfs D V u (k + 2)
  let h := max 1 (N.card + d - (q + 1))
  have hdh : h ≤ N.card := by dsimp only [h, N]; omega
  have hUN : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (bfs_disj i (k + 1) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hNT : Disjoint N T := bfs_disj (k + 1) (k + 2) (by omega)
  obtain ⟨S, sn, sc, hpos, hcost⟩ :=
    closed_shell_retained_budget_sharp (U := U) (N := N) (T := T)
      (d := d) (h := h) (loss := loss) free hq2 (bfs_sub hu (k + 1)) (bfs_sub hu (k + 2))
      hUN hNT
      (fun v hv x hx => by have := puncture_step free hu (by omega) hv hx; rwa [puncture_succ] at this)
      (fun z hz x hx => by
        have z1 : z ∈ puncture D V u (k + 1) := by rw [puncture_succ]; exact mem_union_right _ hz
        have := puncture_step free hu (by omega) z1 hx
        rwa [puncture_succ (k := k + 1), puncture_succ (k := k)] at this)
      (fun v hv => deg v (puncture_sub hu hv)) (fun z hz => deg z (bfs_sub hu (k + 1) hz))
      noPairFan hnq (le_max_left _ _) hdh (by dsimp only [h]; omega) hd1 hshort hsafe_or
  have hUSV : U ∪ S ⊆ V := union_subset (puncture_sub hu) (sn.trans (bfs_sub hu (k + 1)))
  have hUSne : (U ∪ S).Nonempty := (card_pos.mp (by dsimp only [h] at sc; omega : 0 < S.card)).mono subset_union_right
  have hdef := deficiency_bound_of_size (above_diagonal_all hdq) (free.mono_set hUSV) hpos hUSne
  have hble := billSharp_le_billSubdiag q (q + 1) loss N.card d
  unfold billSharp at hble
  dsimp only [billSubdiag, U, N, h] at hbud hcost hdef hble
  omega

/-- Cap-jump symmetric `SuperRelV` weight using `nMinusH = q + 1 - d` and `billSharp` (`hW = 0`). -/
def deltaCapSharp (q k R nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  dpMonoSharp q d R (q + 1 - d) P (k - j) - billSharp q (q + 1) loss nCard d

def deltaMaxCapSharp (q k R nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaCapSharp q k R nCard loss d P j)) 0

def gCapSharp (q k b nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  max (ellTrue (q + 1) k (q - b) nCard loss P j) (deltaMaxCapSharp q k (q - b) nCard loss P ds j) +
  max (ellTrue (q + 1) k b nCard loss P j) (deltaMaxCapSharp q k b nCard loss P ds j)

private theorem deltaMaxCapSharp_le_of_all {q k R nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ} {j m : ℕ}
    (h : ∀ d ∈ ds, deltaCapSharp q k R nCard loss d P j ≤ m) :
    deltaMaxCapSharp q k R nCard loss P ds j ≤ m := by
  unfold deltaMaxCapSharp
  suffices ∀ (acc : ℕ), acc ≤ m →
      ds.foldl (fun a d => max a (deltaCapSharp q k R nCard loss d P j)) acc ≤ m from
    this 0 (Nat.zero_le m)
  induction ds with
  | nil => intro acc ha; exact ha
  | cons d rest ih =>
    intro acc ha
    exact ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd')) _ (max_le ha (h d List.mem_cons_self))

private theorem deltaMaxCapSharp_antitone_j {q k R nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    deltaMaxCapSharp q k R nCard loss P ds j₂ ≤ deltaMaxCapSharp q k R nCard loss P ds j₁ := by
  unfold deltaMaxCapSharp
  suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
      ds.foldl (fun acc d => max acc (deltaCapSharp q k R nCard loss d P j₂)) a₂ ≤
      ds.foldl (fun acc d => max acc (deltaCapSharp q k R nCard loss d P j₁)) a₁ from
    this 0 0 le_rfl
  induction ds with
  | nil => intro _ _ ha; exact ha
  | cons d rest ih =>
    intro a₁ a₂ ha
    exact ih _ _ (max_le_max ha (Nat.sub_le_sub_right (dpMonoSharp_mono_t _ _ _ _ _ (by omega)) _))

private theorem gCapSharp_antitone_j {q k b nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ q + 1)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gCapSharp q k b nCard loss P ds j₂ ≤ gCapSharp q k b nCard loss P ds j₁ := by
  unfold gCapSharp
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxCapSharp_antitone_j hle))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxCapSharp_antitone_j hle))

private theorem walk_in_layers_cap {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      have ⟨hx, hw⟩ := walk_in_layers_cap stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_cap {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      exact .step hvU hvy (walk_into_US_cap stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_cap {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_cap he harc w)

private theorem proj_walk_cap {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_cap hp harc w)

set_option maxHeartbeats 600000 in
/-- Symmetric `SuperRelV` bound with uniform cap-jump `nMinusH = q + 1 - d` and `billSharp` (`hW = 0`),
valid directly without needing `dpIter` monotonicity in `nMinusH`! -/
private theorem closed_layer_super_relV_cap_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    ∑ j ∈ Icc 1 k, (L j).card * gCapSharp q k b (L (k + 1)).card loss P ds j ≤
      ((Icc 1 k).biUnion L).card * (((Icc 1 k).biUnion L).card - 1) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hNT : Disjoint N T := disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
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
  have houtU_ell : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellTrue (q + 1) k R N.card loss P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV : z ∈ V := sub j hj1 (by omega) hz
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ U.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨_, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_cap stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
    unfold ellTrue; dsimp only
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]; exact (low z hzV R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P t ≤ (U.filter (fun x => RelV D V R z x)).card :=
        (low z hzV t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - N.card ≤ (U.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ N ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxN⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_cap stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc3 := card_le_card hsub; omega
      have hv2 : t + 2 ≤ R → P (t + 2) + loss + 1 - (q + 1) - N.card ≤
          (U.filter (fun x => RelV D V R z x)).card := by
        intro h2
        have hsub : puncture D V z (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_cap stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc4 := card_le_card hsub; dsimp only [T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  have houtU_delta : ∀ R, 1 ≤ R → R < q → ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      deltaCapSharp q k R N.card loss d P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    set h_d := max 1 (N.card + d - (q + 1))
    have hhd_le : h_d ≤ N.card := by dsimp only [h_d, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ :=
      closed_shell_retained_budget_sharp (U := U) (N := N) (T := T)
        (d := d) (h := h_d) (loss := loss) free hq2 hNV hTV hUN hNT hclosedU hclosedN
        (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
        noPairFan nq (le_max_left _ _) hhd_le (by dsimp only [h_d]; omega) (by omega) short hsafe_or
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billSharp q (q + 1) loss N.card d := by
      unfold billSharp; dsimp only [h_d] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card = N.card - h_d := by
      have := card_sdiff_add_card_eq_card sn; omega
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
        obtain ⟨_, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨hw_in, hwkU⟩ := walk_in_layers_cap stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono fun u hu => by
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
        have hwF := lift_walk_cap heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
        have hwU : w ∈ U := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), m, hms, hwF⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hne
      have hc := card_le_card hsub; rw [card_image_of_injective _ heInj] at hc
      exact (low z (hUV hzU) s (by omega)).trans hc
    have hjump : t + 1 ≤ R → P (t + 1) - (q + 1 - d) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro _
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨_, hmt⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hw_in := (walk_in_layers_cap stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US_cap stepL hj1 (by omega) hz_in hwUS hwk
        have hwF := lift_walk_cap heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hne
      have hc1 := low z (hUV hzU) (t + 1) (by omega)
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      have hc3 := card_le_card hsub; rw [card_image_of_injective _ heInj] at hc3
      have hnmh : N.card - h_d ≤ q + 1 - d := by dsimp only [h_d]; omega
      omega
    have hdp := dpMonoSharp_sound hFfree hez hFdeg hPmono hpref hjump hd2 hdq (by omega)
    let A := U.filter (fun x => RelV D V R z x)
    have hsub_Uc : puncture F Uc (eMap z) R ⊆ A.image eMap ∪ (Uc \ U.image eMap) := by
      intro w hw
      have hwUc : w ∈ Uc := puncture_sub hez hw
      by_cases hwU : w ∈ U.image eMap
      · obtain ⟨x, hxU, rfl⟩ := mem_image.mp hwU
        have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hw)
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨_, hmR⟩ := mem_Icc.mp hm
        have hwkD := proj_walk_cap hpV hFarc (bfs_depth m (eMap x) hwm)
        rw [hpe z, hpe x] at hwkD
        exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxU, hne, m, hmR, hwkD⟩, rfl⟩)
      · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwUc, hwU⟩)
    have heU_sub : U.image eMap ⊆ Uc := fun w hw => by
      obtain ⟨x, hxU, rfl⟩ := mem_image.mp hw; exact heMem x (mem_union_left _ hxU)
    have hc_part := card_sdiff_add_card_eq_card heU_sub
    rw [card_image_of_injective _ heInj] at hc_part
    have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
    rw [card_image_of_injective _ heInj] at hc_sub
    unfold deltaCapSharp; dsimp only [t, A] at hdp hc_sub ⊢; omega
  -- Symmetric double counting on `U` for `(b, q - b)`:
  set a := q - b
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have haq : a < q := by dsimp only [a]; omega
  have hpt_pair : ∀ z ∈ U,
      (U.filter (fun y => RelV D V b y z)).card + (U.filter (fun x => RelV D V a z x)).card + 1 ≤ U.card := by
    intro z hzU
    let inB := U.filter (fun y => RelV D V b y z)
    let outA := U.filter (fun x => RelV D V a z x)
    have hdisj : Disjoint inB outA := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨h1ne, m1, hm1b, wk1⟩ := (mem_filter.mp h1).2
      obtain ⟨h2ne, m2, hm2a, wk2⟩ := (mem_filter.mp h2).2
      have hm1 : 1 ≤ m1 := by cases wk1 with | refl => exact (h1ne rfl).elim | step _ _ _ => omega
      have hm2 : 1 ≤ m2 := by cases wk2 with | refl => exact (h2ne rfl).elim | step _ _ _ => omega
      exact free w (m1 + m2) (by omega) (by dsimp only [a] at hm2a; omega) (wk1.append wk2)
    have hnotin1 : z ∉ inB := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outA := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inB ∪ outA) ⊆ U :=
      insert_subset hzU (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj] at hc
    dsimp only [inB, outA] at hc; omega
  have hsum_in_out : ∑ z ∈ U, (U.filter (fun y => RelV D V b y z)).card =
      ∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card := by
    simp_rw [card_filter]; exact sum_comm
  have hsum_upper : ∑ z ∈ U, ((U.filter (fun x => RelV D V a z x)).card +
        (U.filter (fun x => RelV D V b z x)).card) ≤ U.card * (U.card - 1) := by
    have h1 : ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card +
          (U.filter (fun x => RelV D V a z x)).card + 1) ≤ ∑ _z ∈ U, U.card :=
      sum_le_sum fun z hz => hpt_pair z hz
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul,
        sum_add_distrib, hsum_in_out] at h1
    rw [sum_add_distrib]
    have hmul : U.card * U.card = U.card * (U.card - 1) + U.card := by
      rcases Nat.eq_zero_or_pos U.card with h0 | hpos
      · simp [h0]
      · conv_lhs => rw [show U.card = (U.card - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_add_cancel hpos]
    omega
  have hdisjU : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hU_lower : ∑ j ∈ Icc 1 k, (L j).card * gCapSharp q k b N.card loss P ds j ≤
      ∑ z ∈ U, ((U.filter (fun x => RelV D V a z x)).card +
        (U.filter (fun x => RelV D V b z x)).card) := by
    change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
    rw [sum_biUnion hdisjU]
    refine sum_le_sum fun j hj => ?_
    calc (L j).card * gCapSharp q k b N.card loss P ds j
        = ∑ _z ∈ L j, gCapSharp q k b N.card loss P ds j := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ L j, ((U.filter (fun x => RelV D V a z x)).card +
            (U.filter (fun x => RelV D V b z x)).card) :=
          sum_le_sum fun z hz => by
            unfold gCapSharp
            have ha_ell := houtU_ell a ha1 haq j hj z hz
            have ha_del := deltaMaxCapSharp_le_of_all fun d hd => houtU_delta a ha1 haq d hd j hj z hz
            have hb_ell := houtU_ell b hb1 hbq j hj z hz
            have hb_del := deltaMaxCapSharp_le_of_all fun d hd => houtU_delta b hb1 hbq d hd j hj z hz
            dsimp only [a] at ha_ell ha_del
            exact Nat.add_le_add (max_le ha_ell ha_del) (max_le hb_ell hb_del)
  exact hU_lower.trans hsum_upper

/-! ### 4. Evaluator Equivalences & Soundness of Box, Leaf, and Weapon 6 Verifiers -/

private theorem range_map_reverse_cons_b (f : ℕ → ℕ) (m : ℕ) :
    ((List.range (m + 1)).map f).reverse = f m :: ((List.range m).map f).reverse := by
  rw [List.range_succ, List.map_append, List.reverse_append]; simp

private theorem foldl_max_init_b {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (a : ℕ), l.foldl (fun acc x => max acc (f x)) a =
      max a (l.foldl (fun acc x => max acc (f x)) 0)
  | [], a => by simp
  | x :: rest, a => by
    simp only [List.foldl_cons, Nat.zero_max]
    rw [foldl_max_init_b f rest (max a (f x)), foldl_max_init_b f rest (f x), max_assoc]

private theorem foldl_max_le_b {α : Type} {f : α → ℕ} {B : ℕ} :
    ∀ (l : List α) (acc : ℕ), acc ≤ B → (∀ x ∈ l, f x ≤ B) →
      l.foldl (fun a x => max a (f x)) acc ≤ B
  | [], _, hacc, _ => hacc
  | x :: rest, acc, hacc, hall =>
    foldl_max_le_b rest (max acc (f x)) (max_le hacc (hall x List.mem_cons_self))
      (fun y hy => hall y (List.mem_cons_of_mem x hy))

private theorem cBestSubWith_eq (bl : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (t : ℕ) :
    ∀ (ds : List ℕ) (base : ℕ),
      cBestSubWith base (ds.map (fun d => (bl d, ((List.range (t + 1)).map (f d)).reverse))) =
        max base (ds.foldl (fun acc d => max acc (f d t - bl d)) 0)
  | [], base => by simp [cBestSubWith]
  | d :: rest, base => by
    unfold cBestSubWith
    rw [List.map_cons, List.foldl_cons, range_map_reverse_cons_b]
    simp only [cNatMax_eq]
    have ih := cBestSubWith_eq bl f t rest (max base (f d t - bl d))
    unfold cBestSubWith at ih
    simp only [cNatMax_eq] at ih
    rw [ih, List.foldl_cons, Nat.zero_max, foldl_max_init_b (fun d' => f d' t - bl d') rest (f d t - bl d),
        max_assoc]

private def fShifted (q k b nx lb mode : ℕ) (bl : ℕ → ℕ) (ds : List ℕ) (i : ℕ) : ℕ :=
  max (cEllShift q k nx lb mode i)
    (ds.foldl (fun a d => max a (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode) (k - i) - bl d)) 0) +
  max (cEllShift q k nx lb mode i)
    (ds.foldl (fun a d => max a (dpMonoSharp q d b (q + 1 - d) (cPVal q mode) (k - i) - bl d)) 0)

private theorem cEvalShiftedFwd_eq {q k b nx lb mode : ℕ} (bl : ℕ → ℕ) (ds : List ℕ) :
    ∀ (rem j acc : ℕ), j + rem = k + 1 → 1 ≤ rem →
      cEvalShiftedFwd q k nx lb mode (decide (q - b = b)) rem j
        (ds.map (fun d => (bl d, ((List.range rem).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
        (ds.map (fun d => (bl d, ((List.range rem).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)))
        acc =
      (acc + ∑ i ∈ Icc j k, (cPVal q mode i - cPVal q mode (i - 1)) * fShifted q k b nx lb mode bl ds i,
       fShifted q k b nx lb mode bl ds k)
  | 0, _, _, _, hrem => by omega
  | rem + 1, j, acc, hsum, _ => by
    unfold cEvalShiftedFwd
    simp only [cForceNat_eq]
    have hkj : k - j = rem := by omega
    have hA : cBestSubWith (cEllShift q k nx lb mode j)
        (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))) =
        max (cEllShift q k nx lb mode j)
          (ds.foldl (fun a d => max a (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode) (k - j) - bl d)) 0) := by
      rw [cBestSubWith_eq, hkj]
    have hB : cBestSubWith (cEllShift q k nx lb mode j)
        (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))) =
        max (cEllShift q k nx lb mode j)
          (ds.foldl (fun a d => max a (dpMonoSharp q d b (q + 1 - d) (cPVal q mode) (k - j) - bl d)) 0) := by
      rw [cBestSubWith_eq, hkj]
    have hfj : (if decide (q - b = b) = true then
          cBestSubWith (cEllShift q k nx lb mode j)
            (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))) +
          cBestSubWith (cEllShift q k nx lb mode j)
            (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
        else
          cBestSubWith (cEllShift q k nx lb mode j)
            (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))) +
          cBestSubWith (cEllShift q k nx lb mode j)
            (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)))) =
        fShifted q k b nx lb mode bl ds j := by
      unfold fShifted
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hA, hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, hA, hB]
    rw [hfj]
    cases rem with
    | zero =>
      have hjk : j = k := by omega
      subst hjk; simp [Icc_self]
    | succ rem' =>
      dsimp only
      rw [cForceTailTbl_eq]
      have htailA : (ds.map (fun d => (bl d,
            ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))).map
            (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (bl d,
            ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_b]
      have htailB : (ds.map (fun d => (bl d,
            ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))).map
            (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (bl d,
            ((List.range (rem' + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_b]
      rw [htailA]
      have hrec : (if decide (q - b = b) = true then
            cEvalShiftedFwd q k nx lb mode (decide (q - b = b)) (rem' + 1) (j + 1)
              (ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
              (ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
              (acc + (cPVal q mode j - cPVal q mode (j - 1)) * fShifted q k b nx lb mode bl ds j)
          else
            cForceTailTbl
              (ds.map (fun d => (bl d, ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)))
              fun tblB' =>
              cEvalShiftedFwd q k nx lb mode (decide (q - b = b)) (rem' + 1) (j + 1)
                (ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
                tblB'
                (acc + (cPVal q mode j - cPVal q mode (j - 1)) * fShifted q k b nx lb mode bl ds j)) =
          (acc + (cPVal q mode j - cPVal q mode (j - 1)) * fShifted q k b nx lb mode bl ds j +
            ∑ i ∈ Icc (j + 1) k, (cPVal q mode i - cPVal q mode (i - 1)) * fShifted q k b nx lb mode bl ds i,
           fShifted q k b nx lb mode bl ds k) := by
        have ih := cEvalShiftedFwd_eq (q := q) (k := k) (b := b) (nx := nx) (lb := lb) (mode := mode)
          bl ds (rem' + 1) (j + 1)
          (acc + (cPVal q mode j - cPVal q mode (j - 1)) * fShifted q k b nx lb mode bl ds j)
          (by omega) (by omega)
        by_cases hEq : q - b = b
        · have hAB :
            ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) =
            ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
            rw [hEq]
          rw [ite_eq_left (decide_eq_true hEq), hAB]
          rwa [hAB] at ih
        · rw [ite_eq_right (by rw [decide_eq_false hEq]; exact Bool.false_ne_true), cForceTailTbl_eq, htailB]
          exact ih
      rw [hrec]
      have hIcc : Icc j k = insert j (Icc (j + 1) k) := by ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
      congr 1; omega

private theorem cEvalLeafPrecompFwd_eq {q k b nCard loss mode : ℕ} (ds : List ℕ) :
    ∀ (rem j acc : ℕ), j + rem = k + 1 → 1 ≤ rem →
      cEvalLeafPrecompFwd q k b nCard loss mode (decide (q - b = b)) rem j
        (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
          ((List.range rem).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
        (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
          ((List.range rem).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)))
        acc =
      (acc + ∑ i ∈ Icc j k,
          (cPVal q mode i - cPVal q mode (i - 1)) *
            gCapSharp q k b nCard loss (cPVal q mode) ds i,
       gCapSharp q k b nCard loss (cPVal q mode) ds k)
  | 0, _, _, _, hrem => by omega
  | rem + 1, j, acc, hsum, _ => by
    unfold cEvalLeafPrecompFwd
    simp only [cForceNat_eq, cEllNested_eq]
    have hkj : k - j = rem := by omega
    have hA : cBestSubWith (ellNested (q + 1) k (q - b) nCard 0 loss (cPVal q mode) j)
        (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
          ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))) =
        max (ellTrue (q + 1) k (q - b) nCard loss (cPVal q mode) j)
            (deltaMaxCapSharp q k (q - b) nCard loss (cPVal q mode) ds j) := by
      rw [cBestSubWith_eq]
      unfold ellNested deltaMaxCapSharp deltaCapSharp
      simp only [Nat.sub_zero, hkj]
    have hB : cBestSubWith (ellNested (q + 1) k b nCard 0 loss (cPVal q mode) j)
        (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
          ((List.range (rem + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))) =
        max (ellTrue (q + 1) k b nCard loss (cPVal q mode) j)
            (deltaMaxCapSharp q k b nCard loss (cPVal q mode) ds j) := by
      rw [cBestSubWith_eq]
      unfold ellNested deltaMaxCapSharp deltaCapSharp
      simp only [Nat.sub_zero, hkj]
    have hgj : (if decide (q - b = b) = true then
          cBestSubWith (ellNested (q + 1) k (q - b) nCard 0 loss (cPVal q mode) j)
            (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))) +
          cBestSubWith (ellNested (q + 1) k (q - b) nCard 0 loss (cPVal q mode) j)
            (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
        else
          cBestSubWith (ellNested (q + 1) k (q - b) nCard 0 loss (cPVal q mode) j)
            (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))) +
          cBestSubWith (ellNested (q + 1) k b nCard 0 loss (cPVal q mode) j)
            (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)))) =
        gCapSharp q k b nCard loss (cPVal q mode) ds j := by
      unfold gCapSharp
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hA, hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, hA, hB]
    rw [hgj]
    cases rem with
    | zero =>
      have hjk : j = k := by omega
      subst hjk; simp [Icc_self]
    | succ rem' =>
      dsimp only
      rw [cForceTailTbl_eq]
      have htailA : (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
            ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))).map
            (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (billSharp q (q + 1) loss nCard d,
            ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_b]
      have htailB : (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
            ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))).map
            (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (billSharp q (q + 1) loss nCard d,
            ((List.range (rem' + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_b]
      rw [htailA]
      have hrec : (if decide (q - b = b) = true then
            cEvalLeafPrecompFwd q k b nCard loss mode (decide (q - b = b)) (rem' + 1) (j + 1)
              (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
                ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
              (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
                ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
              (acc + (cPVal q mode j - cPVal q mode (j - 1)) * gCapSharp q k b nCard loss (cPVal q mode) ds j)
          else
            cForceTailTbl
              (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
                ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)))
              fun tblB' =>
              cEvalLeafPrecompFwd q k b nCard loss mode (decide (q - b = b)) (rem' + 1) (j + 1)
                (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
                  ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
                tblB'
                (acc + (cPVal q mode j - cPVal q mode (j - 1)) * gCapSharp q k b nCard loss (cPVal q mode) ds j)) =
          (acc + (cPVal q mode j - cPVal q mode (j - 1)) * gCapSharp q k b nCard loss (cPVal q mode) ds j +
            ∑ i ∈ Icc (j + 1) k, (cPVal q mode i - cPVal q mode (i - 1)) *
              gCapSharp q k b nCard loss (cPVal q mode) ds i,
           gCapSharp q k b nCard loss (cPVal q mode) ds k) := by
        have ih := cEvalLeafPrecompFwd_eq (q := q) (k := k) (b := b) (nCard := nCard) (loss := loss)
          (mode := mode) ds (rem' + 1) (j + 1)
          (acc + (cPVal q mode j - cPVal q mode (j - 1)) * gCapSharp q k b nCard loss (cPVal q mode) ds j)
          (by omega) (by omega)
        by_cases hEq : q - b = b
        · have hAB :
            ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) =
            ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem' + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
            rw [hEq]
          rw [ite_eq_left (decide_eq_true hEq), hAB]
          rwa [hAB] at ih
        · rw [ite_eq_right (by rw [decide_eq_false hEq]; exact Bool.false_ne_true), cForceTailTbl_eq, htailB]
          exact ih
      rw [hrec]
      have hIcc : Icc j k = insert j (Icc (j + 1) k) := by ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
      congr 1; omega

/-- Soundness of `cCheckShiftedBox`: either low-depth budget holds at `dL = q / 2`, OR the exact
Abel lower bound for `gCapSharp` strictly exceeds `(P k + x) * (P k + x - 1)`! -/
private theorem cCheckShiftedBox_sound {q k nx lb mode e0 e1 x0 x1 : ℕ} {ds : List ℕ}
    (hq9 : 9 ≤ q) (hk1 : 1 ≤ k) (hkb : k + 1 ≤ q / 2)
    (hnx : nx ≤ q + 1) (he1_bd : e1 + lb ≤ q - 1)
    (hpk1 : 1 ≤ cPVal q mode k)
    (hell_pos : ∀ j ∈ Icc 1 k, (q + 1) + nx ≤ cPVal q mode (k - j + 2) + lb + 1)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q)
    (hcert : cCheckShiftedBox q k (q / 2) nx (cPVal q mode k) lb mode e0 e1 x0 x1
      (decide (q - q / 2 = q / 2))
      (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q - q / 2) (q + 1 - d) (cPVal q mode))).reverse)))
      (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q / 2) (q + 1 - d) (cPVal q mode))).reverse))) = true)
    {e N x : ℕ} (he0 : e0 ≤ e) (he1 : e ≤ e1) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hN1 : 1 ≤ N) (hNx : N + x = nx + e) :
    cPVal q mode k + x + billSubdiag q (q + 1) (e + lb) N (q / 2) ≤ q * (q / 2) ∨
    (cPVal q mode k + x) * (cPVal q mode k + x - 1) <
      (∑ j ∈ Icc 1 k, (cPVal q mode j - cPVal q mode (j - 1)) *
        gCapSharp q k (q / 2) N (e + lb) (cPVal q mode) ds j) +
      x * gCapSharp q k (q / 2) N (e + lb) (cPVal q mode) ds k := by
  set b := q / 2
  set pk := cPVal q mode k
  unfold cCheckShiftedBox at hcert
  simp only [ble_eq_decide, blt_eq_decide, cForcePairSpine_eq] at hcert
  by_cases hlow : pk + cBillPlusXBox q lb nx b e0 e1 x0 x1 ≤ q * b
  · left
    have hbp := cBillPlusXBox_sound (d := b) (by omega) (by dsimp only [b]; omega) (by dsimp only [b]; omega)
      hnx he1_bd he0 he1 hx0 hx1 hN1 hNx
    omega
  · right
    simp only [hlow, decide_false, Bool.false_eq_true, ↓reduceIte] at hcert
    rw [decide_eq_true_eq] at hcert
    let bl : ℕ → ℕ := fun d => cBillPlusXBox q lb nx d e0 e1 x0 x1
    have hmapA : (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))).map
        (fun p => (cBillPlusXBox q lb nx p.1 e0 e1 x0 x1, p.2)) =
        ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) := by
      rw [List.map_map]; rfl
    have hmapB : (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))).map
        (fun p => (cBillPlusXBox q lb nx p.1 e0 e1 x0 x1, p.2)) =
        ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
      rw [List.map_map]; rfl
    have heval : (if decide (q - b = b) = true then
          cEvalShiftedFwd q k nx lb mode true k 1
            (ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
            (ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))) 0
        else
          cEvalShiftedFwd q k nx lb mode false k 1
            (ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
            (ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))) 0) =
        (∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) * fShifted q k b nx lb mode bl ds i,
         fShifted q k b nx lb mode bl ds k) := by
      have he := cEvalShiftedFwd_eq (q := q) (k := k) (b := b) (nx := nx) (lb := lb) (mode := mode)
        bl ds k 1 0 (by omega) hk1
      rw [Nat.zero_add] at he
      by_cases hEq : q - b = b
      · have hAB :
          ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) =
          ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
          rw [hEq]
        rw [decide_eq_true hEq, ite_eq_left rfl, hAB]
        rw [decide_eq_true hEq, hAB] at he
        exact he
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
        rw [decide_eq_false hEq] at he
        exact he
    rw [hmapA, hmapB, heval] at hcert
    dsimp only at hcert
    -- Lift `fShifted ... j + 2 * x ≤ gCapSharp ... j` for every `j ∈ Icc 1 k`!
    have hside : ∀ R, b ≤ R → ∀ j ∈ Icc 1 k,
        max (cEllShift q k nx lb mode j)
          (ds.foldl (fun a d => max a (dpMonoSharp q d R (q + 1 - d) (cPVal q mode) (k - j) - bl d)) 0) + x ≤
        max (ellTrue (q + 1) k R N (e + lb) (cPVal q mode) j)
            (deltaMaxCapSharp q k R N (e + lb) (cPVal q mode) ds j) := by
      intro R hRb j hj
      obtain ⟨hj1, _⟩ := mem_Icc.mp hj
      have ht2R : k - j + 2 ≤ R := by dsimp only [b] at hRb ⊢; omega
      have hell_x : cEllShift q k nx lb mode j + x ≤ ellTrue (q + 1) k R N (e + lb) (cPVal q mode) j := by
        unfold cEllShift ellTrue
        simp only [cForceNat_eq]
        simp only [show ¬ R ≤ k - j by omega, show k - j + 1 ≤ R by omega, ht2R, ↓reduceIte]
        have hpos := hell_pos j hj
        have hle2 : cPVal q mode (k - j + 2) + (e + lb) + 1 - (q + 1) - N ≤
            max (max (cPVal q mode (k - j)) (cPVal q mode (k - j + 1) - N))
              (cPVal q mode (k - j + 2) + (e + lb) + 1 - (q + 1) - N) := le_max_right _ _
        omega
      have hfold_x : ds.foldl (fun a d => max a (dpMonoSharp q d R (q + 1 - d) (cPVal q mode) (k - j) - bl d)) 0 + x ≤
          max (ellTrue (q + 1) k R N (e + lb) (cPVal q mode) j)
              (deltaMaxCapSharp q k R N (e + lb) (cPVal q mode) ds j) := by
        have hstep_fold : ∀ (l : List ℕ) (acc : ℕ),
            acc + x ≤ max (ellTrue (q + 1) k R N (e + lb) (cPVal q mode) j)
              (deltaMaxCapSharp q k R N (e + lb) (cPVal q mode) ds j) →
            (∀ d ∈ l, d ∈ ds) →
            l.foldl (fun a d => max a (dpMonoSharp q d R (q + 1 - d) (cPVal q mode) (k - j) - bl d)) acc + x ≤
            max (ellTrue (q + 1) k R N (e + lb) (cPVal q mode) j)
              (deltaMaxCapSharp q k R N (e + lb) (cPVal q mode) ds j) := by
          intro l
          induction l with
          | nil => intro acc hacc _; exact hacc
          | cons d rest ih =>
            intro acc hacc hsub
            simp only [List.foldl_cons]
            apply ih _ _ (fun d' hd' => hsub d' (List.mem_cons_of_mem d hd'))
            have hd_in : d ∈ ds := hsub d List.mem_cons_self
            obtain ⟨hd2, hdq⟩ := hds d hd_in
            have hbl_ge : billSharp q (q + 1) (e + lb) N d + x ≤ bl d := by
              have h1 := billSharp_le_billSubdiag q (q + 1) (e + lb) N d
              have h2 := cBillPlusXBox_sound (by omega) hd2 hdq hnx he1_bd he0 he1 hx0 hx1 hN1 hNx
              dsimp only [bl]; omega
            have hd_mem_le : deltaCapSharp q k R N (e + lb) d (cPVal q mode) j ≤
                deltaMaxCapSharp q k R N (e + lb) (cPVal q mode) ds j := by
              unfold deltaMaxCapSharp
              have hgen : ∀ (m : List ℕ) (a : ℕ), d ∈ m →
                  deltaCapSharp q k R N (e + lb) d (cPVal q mode) j ≤
                  m.foldl (fun z d' => max z (deltaCapSharp q k R N (e + lb) d' (cPVal q mode) j)) a := by
                intro m
                induction m with
                | nil => intro _ hm; simp at hm
                | cons y ys ihy =>
                  intro a hm
                  simp only [List.foldl_cons]
                  rcases List.mem_cons.mp hm with rfl | hys
                  · have hmono : ∀ (l' : List ℕ) (z : ℕ),
                        z ≤ l'.foldl (fun w d' => max w (deltaCapSharp q k R N (e + lb) d' (cPVal q mode) j)) z := by
                      intro l'; induction l' with
                      | nil => intro _; exact le_rfl
                      | cons _ _ ih' => intro z; simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih' _)
                    exact (le_max_right a _).trans (hmono ys _)
                  · exact ihy _ hys
              exact hgen ds 0 hd_in
            set M := dpMonoSharp q d R (q + 1 - d) (cPVal q mode) (k - j)
            have hd_term : (M - bl d) + x ≤ max (ellTrue (q + 1) k R N (e + lb) (cPVal q mode) j)
                (deltaMaxCapSharp q k R N (e + lb) (cPVal q mode) ds j) := by
              by_cases hM : bl d ≤ M
              · have h1 : (M - bl d) + x ≤ deltaCapSharp q k R N (e + lb) d (cPVal q mode) j := by
                  unfold deltaCapSharp; omega
                exact (h1.trans hd_mem_le).trans (le_max_right _ _)
              · have h1 : M - bl d = 0 := by omega
                rw [h1, Nat.zero_add]
                exact (show x ≤ ellTrue (q + 1) k R N (e + lb) (cPVal q mode) j by omega).trans (le_max_left _ _)
            by_cases hcmp : acc ≤ M - bl d
            · rw [max_eq_right hcmp]; exact hd_term
            · rw [max_eq_left (by omega)]; exact hacc
        exact hstep_fold ds 0 (by rw [Nat.zero_add]; exact (show x ≤ ellTrue (q + 1) k R N (e + lb) (cPVal q mode) j by omega).trans (le_max_left _ _))
          (fun _ hd => hd)
      by_cases hcmp : cEllShift q k nx lb mode j ≤
          ds.foldl (fun a d => max a (dpMonoSharp q d R (q + 1 - d) (cPVal q mode) (k - j) - bl d)) 0
      · rw [max_eq_right hcmp]; exact hfold_x
      · rw [max_eq_left (by omega)]; exact hell_x.trans (le_max_left _ _)
    have hfg : ∀ j ∈ Icc 1 k, fShifted q k b nx lb mode bl ds j + 2 * x ≤
        gCapSharp q k b N (e + lb) (cPVal q mode) ds j := by
      intro j hj
      have hA := hside (q - b) (by dsimp only [b]; omega) j hj
      have hB := hside b le_rfl j hj
      unfold fShifted gCapSharp; omega
    have hsum_lift : (∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) * fShifted q k b nx lb mode bl ds i) + 2 * x * pk ≤
        ∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) *
          gCapSharp q k b N (e + lb) (cPVal q mode) ds i := by
      have hsplit : (∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) * (fShifted q k b nx lb mode bl ds i + 2 * x)) =
          (∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) * fShifted q k b nx lb mode bl ds i) + 2 * x * pk := by
        have h1 : ∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) * (fShifted q k b nx lb mode bl ds i + 2 * x) =
            (∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) * fShifted q k b nx lb mode bl ds i) +
            ∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) * (2 * x) := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => by ring
        rw [h1, ← sum_mul, sum_Icc_cPVal_diff q mode k]
        dsimp only [pk]; ring
      rw [← hsplit]
      exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hfg i hi)
    have hfk_lift : x * fShifted q k b nx lb mode bl ds k + 2 * x * x ≤
        x * gCapSharp q k b N (e + lb) (cPVal q mode) ds k := by
      have hk_in : k ∈ Icc 1 k := mem_Icc.mpr ⟨hk1, le_rfl⟩
      have := Nat.mul_le_mul_left x (hfg k hk_in)
      have hmul : x * (fShifted q k b nx lb mode bl ds k + 2 * x) =
          x * fShifted q k b nx lb mode bl ds k + 2 * x * x := by ring
      omega
    have hquad_u : (pk + x) * (pk + x - 1) = pk * (pk - 1) + 2 * x * pk + x * (x - 1) := by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp
      · zify [hpk1, hxpos, show 1 ≤ pk + x by omega]; ring
    have hquad_x : x * (fShifted q k b nx lb mode bl ds k + x + 1) + x * (x - 1) =
        x * fShifted q k b nx lb mode bl ds k + 2 * x * x := by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp
      · zify [hxpos]; ring
    have hx0_le : x0 * (fShifted q k b nx lb mode bl ds k + x0 + 1) ≤
        x * (fShifted q k b nx lb mode bl ds k + x + 1) :=
      Nat.mul_le_mul hx0 (by omega)
    rw [hquad_u]; omega

private theorem cCheckLeafPrecomp_sound {q k nx lb mode e x : ℕ} {ds : List ℕ}
    (hq1 : 1 ≤ q) (hk1 : 1 ≤ k)
    (hcert : cCheckLeafPrecomp q k (q / 2) nx (cPVal q mode k) lb mode e x
      (decide (q - q / 2 = q / 2))
      (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q - q / 2) (q + 1 - d) (cPVal q mode))).reverse)))
      (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q / 2) (q + 1 - d) (cPVal q mode))).reverse))) = true)
    {N : ℕ} (hNx : N + x = nx + e) :
    (cPVal q mode k + x) * (cPVal q mode k + x - 1) <
      (∑ j ∈ Icc 1 k, (cPVal q mode j - cPVal q mode (j - 1)) *
        gCapSharp q k (q / 2) N (e + lb) (cPVal q mode) ds j) +
      x * gCapSharp q k (q / 2) N (e + lb) (cPVal q mode) ds k := by
  set b := q / 2
  have hNeq : nx + e - x = N := by omega
  unfold cCheckLeafPrecomp at hcert
  simp only [cForceNat_eq, cForcePairSpine_eq, hNeq] at hcert
  rw [blt_eq_decide, decide_eq_true_eq] at hcert
  have hbill_eq : ∀ d, cBillNested q (e + lb) N 0 d = billSharp q (q + 1) (e + lb) N d := fun d => by
    rw [cBillNested_eq hq1, billNested_zero_eq_billSharp]
  have hmapA : (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))).map
      (fun p => (cBillNested q (e + lb) N 0 p.1, p.2)) =
      ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
        ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) := by
    rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [hbill_eq]
  have hmapB : (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))).map
      (fun p => (cBillNested q (e + lb) N 0 p.1, p.2)) =
      ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
        ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
    rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [hbill_eq]
  rw [hmapA, hmapB] at hcert
  have heval : (if decide (q - b = b) = true then
        cEvalLeafPrecompFwd q k b N (e + lb) mode true k 1
          (ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
            ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
          (ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
            ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))) 0
      else
        cEvalLeafPrecompFwd q k b N (e + lb) mode false k 1
          (ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
            ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
          (ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
            ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))) 0) =
      (∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) *
        gCapSharp q k b N (e + lb) (cPVal q mode) ds i,
       gCapSharp q k b N (e + lb) (cPVal q mode) ds k) := by
    have he := cEvalLeafPrecompFwd_eq (q := q) (k := k) (b := b) (nCard := N) (loss := e + lb)
      (mode := mode) ds k 1 0 (by omega) hk1
    rw [Nat.zero_add] at he
    by_cases hEq : q - b = b
    · have hAB :
        ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
          ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) =
        ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
          ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
        rw [hEq]
      rw [decide_eq_true hEq, ite_eq_left rfl, hAB]
      rw [decide_eq_true hEq, hAB] at he
      exact he
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
      rw [decide_eq_false hEq] at he
      exact he
  rw [heval] at hcert
  dsimp only at hcert
  exact hcert

/-! ### 5. Exact List-Evaluator Bridge for `cCheckPointWith` & Weapon 6 -/

private theorem cZeros_eq : ∀ k, cZeros k = (List.range k).map (fun _ => 0)
  | 0 => rfl
  | k + 1 => by
    unfold cZeros; rw [cZeros_eq k, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

private theorem cSubList_map {α : Type} (bl : ℕ) (f : α → ℕ) :
    ∀ (l : List α), cSubList bl (l.map f) = l.map (fun x => f x - bl)
  | [] => rfl
  | _ :: rest => by simp [cSubList, cSubList_map]

private theorem cMaxLists_map {α : Type} (f g : α → ℕ) :
    ∀ (l : List α), cMaxLists (l.map f) (l.map g) = l.map (fun x => max (f x) (g x))
  | [] => rfl
  | _ :: rest => by simp [cMaxLists, cNatMax_eq, cMaxLists_map]

private theorem cDeltaListNested_eq {q : ℕ} (hq1 : 1 ≤ q) (k R nCard hW loss mode : ℕ) :
    ∀ (ds : List ℕ) (f : ℕ → ℕ),
      cDeltaListNested q k R nCard hW loss mode ds ((List.range k).map f) =
        (List.range k).map (fun t =>
          ds.foldl (fun acc d =>
            let h := max hW (max 1 (nCard + d - (q + 1)))
            max acc (dpMonoSharp q d R (nCard - h) (cPVal q mode) t - billNested q (q + 1) loss nCard hW d))
            (f t))
  | [], f => by simp [cDeltaListNested]
  | d :: rest, f => by
    unfold cDeltaListNested
    simp only [cForceNat_eq, cNatMax_eq, cBillNested_eq hq1, cDpMonoList_eq, cSubList_map, cMaxLists_map]
    rw [cDeltaListNested_eq hq1 k R nCard hW loss mode rest]
    rfl

private theorem cSReachNested_eq {q : ℕ} (hq1 : 1 ≤ q) (R nCard hW loss : ℕ) :
    ∀ (ds : List ℕ) (acc : ℕ),
      cSReachNested q R nCard hW loss ds acc =
        ds.foldl (fun a d => max a (dpIter q d R 0 0 false - billNested q (q + 1) loss nCard hW d)) acc
  | [], _ => rfl
  | d :: rest, acc => by
    unfold cSReachNested
    simp only [cForceNat_eq, cNatMax_eq, cDpIter_eq, cBillNested_eq hq1]
    exact cSReachNested_eq hq1 R nCard hW loss rest _

private theorem cAccumSum_eq (q k b nCard hW loss mode : ℕ) (fA fB : ℕ → ℕ) :
    ∀ (rem j acc gk0 : ℕ), j + rem = k + 1 → 1 ≤ rem →
      cAccumSum q k b nCard hW loss mode rem j
        ((List.range rem).map fA).reverse ((List.range rem).map fB).reverse acc gk0 =
      (acc + ∑ i ∈ Icc j k,
          (cPVal q mode i - cPVal q mode (i - 1)) *
            (max (ellNested (q + 1) k (q - b) nCard hW loss (cPVal q mode) i) (fA (k - i)) +
             max (ellNested (q + 1) k b nCard hW loss (cPVal q mode) i) (fB (k - i))),
       max (ellNested (q + 1) k (q - b) nCard hW loss (cPVal q mode) k) (fA 0) +
       max (ellNested (q + 1) k b nCard hW loss (cPVal q mode) k) (fB 0))
  | 0, _, _, _, _, hrem => by omega
  | rem + 1, j, acc, _gk0, hsum, _ => by
    rw [range_map_reverse_cons_b fA rem, range_map_reverse_cons_b fB rem]
    unfold cAccumSum
    dsimp only
    simp only [cForceNat_eq, cNatMax_eq, cEllNested_eq]
    have hkj : k - j = rem := by omega
    cases rem with
    | zero =>
      have hjk : j = k := by omega
      subst hjk
      simp [cAccumSum, Icc_self]
    | succ rem' =>
      have ih := cAccumSum_eq q k b nCard hW loss mode fA fB (rem' + 1) (j + 1)
        (acc + (cPVal q mode j - cPVal q mode (j - 1)) *
          (max (ellNested (q + 1) k (q - b) nCard hW loss (cPVal q mode) j) (fA (rem' + 1)) +
           max (ellNested (q + 1) k b nCard hW loss (cPVal q mode) j) (fB (rem' + 1))))
        (max (ellNested (q + 1) k (q - b) nCard hW loss (cPVal q mode) j) (fA (rem' + 1)) +
         max (ellNested (q + 1) k b nCard hW loss (cPVal q mode) j) (fB (rem' + 1)))
        (by omega) (by omega)
      rw [ih, ← hkj]
      have hIcc : Icc j k = insert j (Icc (j + 1) k) := by ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
      congr 1; omega

private theorem cCheckPointWith_sound {q k mode e nCard hW b x : ℕ} {ds : List ℕ}
    (hq1 : 1 ≤ q) (hk1 : 1 ≤ k) (hNx : nCard + x = cNxBase q k mode + e)
    (hcert : cCheckPointWith q k mode e nCard hW b ds = true) :
    hW ≤ nCard ∧
    (hW = 0 ∨ nCard ≤ q + 1 ∨ (nCard = q + 2 ∧ 2 ≤ hW)) ∧
    1 ≤ b ∧ b < q ∧ (∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) ∧
    (cPVal q mode k + x + hW) * (cPVal q mode k + x + hW - 1) <
      (∑ j ∈ Icc 1 k, (cPVal q mode j - cPVal q mode (j - 1)) *
        gNested q (q + 1) k b nCard hW (e + cLossBase q k mode) (cPVal q mode) ds j) +
      x * gNested q (q + 1) k b nCard hW (e + cLossBase q k mode) (cPVal q mode) ds k +
      hW * sNested q (q + 1) b nCard hW (e + cLossBase q k mode) ds := by
  unfold cCheckPointWith at hcert
  simp only [cForceNat_eq, cForceNatList_eq, ble_eq_decide, blt_eq_decide, beq_eq_decide,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨hhW, hvalid⟩, hb1⟩, hbq⟩, hds⟩, heval⟩ := hcert
  have hvalid' : hW = 0 ∨ nCard ≤ q + 1 ∨ (nCard = q + 2 ∧ 2 ≤ hW) := by
    rcases hvalid with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  refine ⟨hhW, hvalid', hb1, hbq, cAllDsValid_sound hds, ?_⟩
  set loss := e + cLossBase q k mode
  have hx_eq : cNxBase q k mode + e - nCard = x := by omega
  rw [hx_eq] at heval
  let fR : ℕ → ℕ → ℕ := fun R t =>
    ds.foldl (fun acc d =>
      let h := max hW (max 1 (nCard + d - (q + 1)))
      max acc (dpMonoSharp q d R (nCard - h) (cPVal q mode) t - billNested q (q + 1) loss nCard hW d)) 0
  have hda : cDeltaListNested q k (q - b) nCard hW loss mode ds (cZeros k) =
      (List.range k).map (fR (q - b)) := by
    rw [cZeros_eq, cDeltaListNested_eq hq1]
  have hdb : cDeltaListNested q k b nCard hW loss mode ds (cZeros k) =
      (List.range k).map (fR b) := by
    rw [cZeros_eq, cDeltaListNested_eq hq1]
  have heval' : cCheckPointEval q k mode nCard hW loss b x ds
      ((List.range k).map (fR (q - b))).reverse ((List.range k).map (fR b)).reverse = true := by
    rw [hda, hdb] at heval
    by_cases hEq : q - b = b
    · simp only [hEq, ↓reduceIte] at heval; rw [hEq]; exact heval
    · simp only [hEq, ↓reduceIte] at heval; exact heval
  unfold cCheckPointEval at heval'
  rw [cAccumSum_eq q k b nCard hW loss mode (fR (q - b)) (fR b) k 1 0 0 (by omega) hk1] at heval'
  dsimp only at heval'
  simp only [cForceNat_eq, beq_eq_decide, blt_eq_decide, decide_eq_true_eq, Nat.zero_add] at heval'
  have hf_eq : ∀ R i, fR R (k - i) = deltaMaxNested q (q + 1) k R nCard hW loss (cPVal q mode) ds i :=
    fun _ _ => rfl
  have hf_eq0 : ∀ R, fR R 0 = deltaMaxNested q (q + 1) k R nCard hW loss (cPVal q mode) ds k := by
    intro R; have := hf_eq R k; rwa [Nat.sub_self] at this
  have hsum_eq : ∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) *
      (max (ellNested (q + 1) k (q - b) nCard hW loss (cPVal q mode) i) (fR (q - b) (k - i)) +
       max (ellNested (q + 1) k b nCard hW loss (cPVal q mode) i) (fR b (k - i))) =
      ∑ i ∈ Icc 1 k, (cPVal q mode i - cPVal q mode (i - 1)) *
        gNested q (q + 1) k b nCard hW loss (cPVal q mode) ds i := by
    refine sum_congr rfl fun i _ => ?_; rw [hf_eq, hf_eq]; rfl
  have hgk_eq : max (ellNested (q + 1) k (q - b) nCard hW loss (cPVal q mode) k) (fR (q - b) 0) +
      max (ellNested (q + 1) k b nCard hW loss (cPVal q mode) k) (fR b 0) =
      gNested q (q + 1) k b nCard hW loss (cPVal q mode) ds k := by
    rw [hf_eq0, hf_eq0]; rfl
  have hstot_eq : (if hW = 0 then 0 else
      hW * (cSReachNested q (q - b) nCard hW loss ds 0 +
        if q - b = b then cSReachNested q (q - b) nCard hW loss ds 0
        else cSReachNested q b nCard hW loss ds 0)) =
      hW * sNested q (q + 1) b nCard hW loss ds := by
    by_cases hh0 : hW = 0
    · simp [hh0]
    · simp only [hh0, ↓reduceIte, cSReachNested_eq hq1]
      by_cases hEq : q - b = b
      · simp only [hEq, ↓reduceIte]; unfold sNested sReachNested; rw [hEq]
      · simp only [hEq, ↓reduceIte]; rfl
  rw [hsum_eq, hgk_eq, hstot_eq] at heval'
  exact heval'

/-! ### 6. Weapon 6 Bridge (`cert_q12_w6a` & `cert_q14_w6b`) -/

private theorem deltaMaxSink_antitone_j {q r k R nCard hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    deltaMaxSink q r k R nCard hW loss P ds j₂ ≤ deltaMaxSink q r k R nCard hW loss P ds j₁ := by
  unfold deltaMaxSink
  suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
      ds.foldl (fun acc d => max acc (deltaSink q r k R nCard hW loss d P j₂)) a₂ ≤
      ds.foldl (fun acc d => max acc (deltaSink q r k R nCard hW loss d P j₁)) a₁ from
    this 0 0 le_rfl
  induction ds with
  | nil => intro _ _ ha; exact ha
  | cons d rest ih =>
    intro a₁ a₂ ha
    exact ih _ _ (max_le_max ha (Nat.sub_le_sub_right (dpMonoSharp_mono_t _ _ _ _ _ (by omega)) _))

private theorem gSink_antitone_j {q r k b nCard hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ r)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gSink q r k b nCard hW loss P ds j₂ ≤ gSink q r k b nCard hW loss P ds j₁ := by
  unfold gSink ellNested
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxSink_antitone_j hle))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxSink_antitone_j hle))

private theorem cBillSink_eq (q loss nCard hW d : ℕ) :
    cBillSink q loss nCard hW d = billSink (q + 1) loss nCard hW d := by
  unfold cBillSink billSink; simp [cForceNat_eq, cNatMax_eq]

private theorem cDeltaListSink_eq (q k R nCard hW loss mode : ℕ) :
    ∀ (ds : List ℕ) (f : ℕ → ℕ),
      cDeltaListSink q k R nCard hW loss mode ds ((List.range k).map f) =
        (List.range k).map (fun t =>
          ds.foldl (fun acc d =>
            let h := max hW (max 1 (nCard + d - (q + 1)))
            max acc (dpMonoSharp q d R (nCard - h) (cPVal q mode) t - billSink (q + 1) loss nCard hW d))
            (f t))
  | [], f => by simp [cDeltaListSink]
  | d :: rest, f => by
    unfold cDeltaListSink
    simp only [cForceNat_eq, cNatMax_eq, cBillSink_eq, cDpMonoList_eq, cSubList_map, cMaxLists_map]
    rw [cDeltaListSink_eq q k R nCard hW loss mode rest]; rfl

private theorem cSReachSink_eq (q R nCard hW loss : ℕ) :
    ∀ (ds : List ℕ) (acc : ℕ),
      cSReachSink q R nCard hW loss ds acc =
        ds.foldl (fun a d => max a (dpIter q d R 0 0 false - billSink (q + 1) loss nCard hW d)) acc
  | [], _ => rfl
  | d :: rest, acc => by
    unfold cSReachSink
    simp only [cForceNat_eq, cNatMax_eq, cDpIter_eq, cBillSink_eq]
    exact cSReachSink_eq q R nCard hW loss rest _

private theorem cCheckSink_sound {q k mode loss hW b : ℕ} {ds : List ℕ}
    (hk1 : 1 ≤ k) (hcert : cCheckSink q k mode loss hW b ds = true) :
    (cPVal q mode k + hW) * (cPVal q mode k + hW - 1) <
      (∑ j ∈ Icc 1 k, (cPVal q mode j - cPVal q mode (j - 1)) *
        gSink q (q + 1) k b (q + 1) hW loss (cPVal q mode) ds j) +
      hW * sSink q (q + 1) b (q + 1) hW loss ds := by
  unfold cCheckSink at hcert
  let fR : ℕ → ℕ → ℕ := fun R t =>
    ds.foldl (fun acc d =>
      let h := max hW (max 1 (q + 1 + d - (q + 1)))
      max acc (dpMonoSharp q d R (q + 1 - h) (cPVal q mode) t - billSink (q + 1) loss (q + 1) hW d)) 0
  have hda : cDeltaListSink q k (q - b) (q + 1) hW loss mode ds (cZeros k) =
      (List.range k).map (fR (q - b)) := by rw [cZeros_eq, cDeltaListSink_eq]
  have hdb : cDeltaListSink q k b (q + 1) hW loss mode ds (cZeros k) =
      (List.range k).map (fR b) := by rw [cZeros_eq, cDeltaListSink_eq]
  dsimp only at hcert
  rw [hda, hdb, cAccumSum_eq q k b (q + 1) hW loss mode (fR (q - b)) (fR b) k 1 0 0 (by omega) hk1] at hcert
  dsimp only at hcert
  simp only [cSReachSink_eq, blt_eq_decide, decide_eq_true_eq, Nat.zero_add] at hcert
  exact hcert

private theorem cSStepFullCollar_eq (q loss hW d R mode : ℕ) :
    cSStepFullCollar q loss hW d R mode = sStepFullCollar q loss hW d R (cPVal q mode) := by
  unfold cSStepFullCollar sStepFullCollar cBillFullCollar billFullCollar
  simp only [cNatMax_eq, cDpIter_eq, beq_eq_decide]
  by_cases h1 : R = 1 <;> by_cases h2 : R = 2 <;> simp [h1, h2]

private theorem cSReachFullCollar_eq (q loss hW R mode : ℕ) :
    ∀ (ds : List ℕ) (acc : ℕ),
      cSReachFullCollar q loss hW R mode ds acc =
        ds.foldl (fun a d => max a (sStepFullCollar q loss hW d R (cPVal q mode))) acc
  | [], _ => rfl
  | d :: rest, acc => by
    unfold cSReachFullCollar
    simp only [cNatMax_eq, cSStepFullCollar_eq]
    exact cSReachFullCollar_eq q loss hW R mode rest _

private theorem cCheckFullCollar_sound {q k mode loss hW b : ℕ} {ds : List ℕ}
    (hq1 : 1 ≤ q) (hk1 : 1 ≤ k) (hcert : cCheckFullCollar q k mode loss hW b ds = true) :
    (cPVal q mode k + hW) * (cPVal q mode k + hW - 1) <
      (∑ j ∈ Icc 1 k, (cPVal q mode j - cPVal q mode (j - 1)) *
        gNested q (q + 1) k b (q + 1) hW loss (cPVal q mode) ds j) +
      hW * sFullCollar q b loss hW (cPVal q mode) ds := by
  unfold cCheckFullCollar at hcert
  let fR : ℕ → ℕ → ℕ := fun R t =>
    ds.foldl (fun acc d =>
      let h := max hW (max 1 (q + 1 + d - (q + 1)))
      max acc (dpMonoSharp q d R (q + 1 - h) (cPVal q mode) t - billNested q (q + 1) loss (q + 1) hW d)) 0
  have hda : cDeltaListNested q k (q - b) (q + 1) hW loss mode ds (cZeros k) =
      (List.range k).map (fR (q - b)) := by rw [cZeros_eq, cDeltaListNested_eq hq1]
  have hdb : cDeltaListNested q k b (q + 1) hW loss mode ds (cZeros k) =
      (List.range k).map (fR b) := by rw [cZeros_eq, cDeltaListNested_eq hq1]
  dsimp only at hcert
  rw [hda, hdb, cAccumSum_eq q k b (q + 1) hW loss mode (fR (q - b)) (fR b) k 1 0 0 (by omega) hk1] at hcert
  dsimp only at hcert
  simp only [cSReachFullCollar_eq, blt_eq_decide, decide_eq_true_eq, Nat.zero_add] at hcert
  exact hcert

private theorem cSReachPivotB1_eq {q : ℕ} (hq1 : 1 ≤ q) (R hW loss mode : ℕ) :
    ∀ (ds : List ℕ) (acc : ℕ),
      cSReachPivotB1 q R hW loss mode ds acc =
        ds.foldl (fun a d =>
          let h := max hW (max 1 (q + 1 + d - (q + 1)))
          max a (1 + dpMonoSharp q d (R - 1) (q + 1 - h) (cPVal q mode) 1 -
            billNested q (q + 1) loss (q + 1) hW d)) acc
  | [], _ => rfl
  | d :: rest, acc => by
    unfold cSReachPivotB1
    dsimp only
    simp only [cNatMax_eq, cDpRawSharp_eq, cBillNested_eq hq1]
    exact cSReachPivotB1_eq hq1 R hW loss mode rest _

private theorem cDeltaMaxChordB2_eq {q : ℕ} (hq1 : 1 ≤ q) (R hW loss : ℕ) :
    ∀ (ds : List ℕ) (acc : ℕ),
      cDeltaMaxChordB2 q R hW loss ds acc =
        ds.foldl (fun a d =>
          max a (dpIter q d (R - 1) 0 (max d (q - 1)) false -
            billNested q (q + 1) loss (q + 1) hW d)) acc
  | [], _ => rfl
  | d :: rest, acc => by
    unfold cDeltaMaxChordB2
    dsimp only
    simp only [cNatMax_eq, cDpIter_eq, cBillNested_eq hq1]
    exact cDeltaMaxChordB2_eq hq1 R hW loss rest _

private theorem cCheckChordPivot_sound {q k mode loss hW b : ℕ} {ds : List ℕ}
    (hq1 : 1 ≤ q) (hk1 : 1 ≤ k) (hcert : cCheckChordPivot q k mode loss hW b ds = true) :
    (cPVal q mode k + hW) * (cPVal q mode k + hW - 1) <
      (∑ j ∈ Icc 1 k, (cPVal q mode j - cPVal q mode (j - 1)) *
        gNested q (q + 1) k b (q + 1) hW loss (cPVal q mode) ds j) +
      (hW - 1) * sNested q (q + 1) b (q + 1) hW loss ds +
      sPivotB1 q (q + 1) b hW loss (cPVal q mode) ds ∧
    (cPVal q mode k + hW) * (cPVal q mode k + hW - 1) <
      (∑ j ∈ Icc 1 k, (cPVal q mode j - cPVal q mode (j - 1)) *
        gNested q (q + 1) k b (q + 1) hW loss (cPVal q mode) ds j) -
      gNested q (q + 1) k b (q + 1) hW loss (cPVal q mode) ds k +
      max (gNested q (q + 1) k b (q + 1) hW loss (cPVal q mode) ds k)
        (gChordB2 q (q + 1) k b hW loss (cPVal q mode) ds) +
      hW * sNested q (q + 1) b (q + 1) hW loss ds := by
  unfold cCheckChordPivot at hcert
  let fR : ℕ → ℕ → ℕ := fun R t =>
    ds.foldl (fun acc d =>
      let h := max hW (max 1 (q + 1 + d - (q + 1)))
      max acc (dpMonoSharp q d R (q + 1 - h) (cPVal q mode) t - billNested q (q + 1) loss (q + 1) hW d)) 0
  have hda : cDeltaListNested q k (q - b) (q + 1) hW loss mode ds (cZeros k) =
      (List.range k).map (fR (q - b)) := by rw [cZeros_eq, cDeltaListNested_eq hq1]
  have hdb : cDeltaListNested q k b (q + 1) hW loss mode ds (cZeros k) =
      (List.range k).map (fR b) := by rw [cZeros_eq, cDeltaListNested_eq hq1]
  dsimp only at hcert
  rw [hda, hdb, cAccumSum_eq q k b (q + 1) hW loss mode (fR (q - b)) (fR b) k 1 0 0 (by omega) hk1] at hcert
  dsimp only at hcert
  simp only [cSReachNested_eq hq1, cSReachPivotB1_eq hq1, cDeltaMaxChordB2_eq hq1,
    cEllNested_eq, cNatMax_eq, blt_eq_decide, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at hcert
  have hgk0 : ∀ R, fR R 0 = deltaMaxNested q (q + 1) k R (q + 1) hW loss (cPVal q mode) ds k := by
    intro R; change fR R 0 = fR R (k - k); rw [Nat.sub_self]
  rw [hgk0 (q - b), hgk0 b] at hcert
  exact hcert

/-- Weapon 6A closure of the tight point `(q = 12, k = 5, mode = 2, e = 1, N = 13, x = 0)`. -/
private theorem w6a_q12_contradiction {D : CH.Digraph} {V : Finset ℕ} {u : ℕ}
    (free : QFree D V 12) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = 13)
    (low : ∀ v ∈ V, ∀ s, s ≤ 6 → cPVal 12 2 s ≤ (puncture D V v s).card)
    (hUcard : (puncture D V u 5).card = cPVal 12 2 5 + 0)
    (hNcard : (bfs D V u 6).card = 13)
    (hshort : (bfs D V u 7).card + 1 < 13) : False := by
  classical
  have hsub : ∀ i, 1 ≤ i → i ≤ 7 → bfs D V u i ⊆ V := fun i _ _ => bfs_sub hu i
  have hdisj : ∀ i j, 1 ≤ i → i ≤ 7 → 1 ≤ j → j ≤ 7 → i ≠ j → Disjoint (bfs D V u i) (bfs D V u j) :=
    fun i j _ _ _ _ hne => bfs_disj i j hne
  have hstepL : ∀ i, 1 ≤ i → i ≤ 6 → ∀ v ∈ bfs D V u i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion (bfs D V u) :=
    fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy
  have hPmono : ∀ s, cPVal 12 2 s ≤ cPVal 12 2 (s + 1) := cPVal_mono 12 2
  have hU : (puncture D V u 5).card = cPVal 12 2 5 := by simpa only [Nat.add_zero] using hUcard
  by_cases hsink : ∃ w0 ∈ bfs D V u 6, (outN D (bfs D V u 6) w0).card = 0
  · have hsum := closed_layer_sink_peel0_sum (L := bfs D V u) (q := 12) (k := 5) (b := 5) (hW := 4)
      (loss := 1) (P := cPVal 12 2) (ds := [2, 3, 4]) free (by decide) (by decide) (by decide) (by decide)
      hsub hdisj hstepL (fun v hv => (reg v hv).ge) hPmono low hshort hNcard (by decide) hsink
      (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega)
    have habel := abel_antitone_lower_nat (L := bfs D V u) (P := cPVal 12 2)
      (g := gSink 12 (12 + 1) 5 5 (12 + 1) 4 1 (cPVal 12 2) [2, 3, 4]) (k := 5) (x := 0)
      (by decide) (cPVal_zero 12 2) hPmono (fun a _ b _ hne => bfs_disj a b hne)
      (fun j _ hjk => low u hu j (by omega)) hUcard
      (fun j _ _ => gSink_antitone_j hPmono (by decide) (by omega))
    have hcert := cCheckSink_sound (by decide) cert_q12_w6a.1
    change (∑ j ∈ Icc 1 5, _) + 4 * _ ≤ ((puncture D V u 5).card + 4) * ((puncture D V u 5).card + 4 - 1) at hsum
    rw [hU] at hsum
    simp only [Nat.zero_mul, Nat.add_zero] at habel
    omega
  · have hmin1 : ∀ x ∈ bfs D V u 6, 1 ≤ (outN D (bfs D V u 6) x).card :=
      fun x hx => Nat.pos_of_ne_zero fun h0 => hsink ⟨x, hx, h0⟩
    have hsum := closed_layer_noSink_fullCollar_m3_sum (L := bfs D V u) (q := 12) (k := 5) (b := 6)
      (hW := 12) (loss := 1) (P := cPVal 12 2) (ds := [2]) free (by decide) (by decide) (by decide) (by decide)
      hsub hdisj hstepL (fun v hv => (reg v hv).ge) hPmono low (fun v hv => low v hv 2 (by decide))
      hshort (by decide) hNcard (by decide) (by decide) hmin1
      (by intro d hd; rw [List.mem_singleton.mp hd]; omega)
    have habel := abel_antitone_lower_nat (L := bfs D V u) (P := cPVal 12 2)
      (g := gNested 12 (12 + 1) 5 6 (12 + 1) 12 1 (cPVal 12 2) [2]) (k := 5) (x := 0)
      (by decide) (cPVal_zero 12 2) hPmono (fun a _ b _ hne => bfs_disj a b hne)
      (fun j _ hjk => low u hu j (by omega)) hUcard
      (fun j _ _ => gNested_antitone_j hPmono (by decide) (by omega))
    have hcert := cCheckFullCollar_sound (by decide) (by decide) cert_q12_w6a.2
    change (∑ j ∈ Icc 1 5, _) + 12 * _ ≤ ((puncture D V u 5).card + 12) * ((puncture D V u 5).card + 12 - 1) at hsum
    rw [hU] at hsum
    simp only [Nat.zero_mul, Nat.add_zero] at habel
    omega

/-- Weapon 6B closure of the tight point `(q = 14, k = 6, mode = 2, e = 1, N = 15, x = 0)`. -/
private theorem w6b_q14_contradiction {D : CH.Digraph} {V : Finset ℕ} {u : ℕ}
    (free : QFree D V 14) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = 15)
    (low : ∀ v ∈ V, ∀ s, s ≤ 7 → cPVal 14 2 s ≤ (puncture D V v s).card)
    (hUcard : (puncture D V u 6).card = cPVal 14 2 6 + 0)
    (hNcard : (bfs D V u 7).card = 15)
    (hshort : (bfs D V u 8).card + 1 < 15) : False := by
  classical
  have hsub : ∀ i, 1 ≤ i → i ≤ 8 → bfs D V u i ⊆ V := fun i _ _ => bfs_sub hu i
  have hdisj : ∀ i j, 1 ≤ i → i ≤ 8 → 1 ≤ j → j ≤ 8 → i ≠ j → Disjoint (bfs D V u i) (bfs D V u j) :=
    fun i j _ _ _ _ hne => bfs_disj i j hne
  have hstepL : ∀ i, 1 ≤ i → i ≤ 7 → ∀ v ∈ bfs D V u i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion (bfs D V u) :=
    fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy
  have hPmono : ∀ s, cPVal 14 2 s ≤ cPVal 14 2 (s + 1) := cPVal_mono 14 2
  have hU : (puncture D V u 6).card = cPVal 14 2 6 := by simpa only [Nat.add_zero] using hUcard
  by_cases hsink : ∃ w0 ∈ bfs D V u 7, (outN D (bfs D V u 7) w0).card = 0
  · have hsum := closed_layer_sink_peel0_sum (L := bfs D V u) (q := 14) (k := 6) (b := 7) (hW := 4)
      (loss := 1) (P := cPVal 14 2) (ds := [2, 4]) free (by decide) (by decide) (by decide) (by decide)
      hsub hdisj hstepL (fun v hv => (reg v hv).ge) hPmono low hshort hNcard (by decide) hsink
      (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> omega)
    have habel := abel_antitone_lower_nat (L := bfs D V u) (P := cPVal 14 2)
      (g := gSink 14 (14 + 1) 6 7 (14 + 1) 4 1 (cPVal 14 2) [2, 4]) (k := 6) (x := 0)
      (by decide) (cPVal_zero 14 2) hPmono (fun a _ b _ hne => bfs_disj a b hne)
      (fun j _ hjk => low u hu j (by omega)) hUcard
      (fun j _ _ => gSink_antitone_j hPmono (by decide) (by omega))
    have hcert := cCheckSink_sound (by decide) cert_q14_w6b.1
    change (∑ j ∈ Icc 1 6, _) + 4 * _ ≤ ((puncture D V u 6).card + 4) * ((puncture D V u 6).card + 4 - 1) at hsum
    rw [hU] at hsum
    simp only [Nat.zero_mul, Nat.add_zero] at habel
    omega
  · have hmin1 : ∀ x ∈ bfs D V u 7, 1 ≤ (outN D (bfs D V u 7) x).card :=
      fun x hx => Nat.pos_of_ne_zero fun h0 => hsink ⟨x, hx, h0⟩
    have hsum := closed_layer_noSink_chord_pivot_sum (L := bfs D V u) (q := 14) (k := 6) (b := 7)
      (hW := 4) (loss := 1) (P := cPVal 14 2) (ds := [2, 4]) free (by decide) (by decide) (by decide) (by decide)
      hsub hdisj hstepL (fun v hv => (reg v hv).ge) hPmono low hshort (by decide) hNcard (by decide) (by decide) hmin1
      (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> omega)
    have habel := abel_antitone_lower_nat (L := bfs D V u) (P := cPVal 14 2)
      (g := gNested 14 (14 + 1) 6 7 (14 + 1) 4 1 (cPVal 14 2) [2, 4]) (k := 6) (x := 0)
      (by decide) (cPVal_zero 14 2) hPmono (fun a _ b _ hne => bfs_disj a b hne)
      (fun j _ hjk => low u hu j (by omega)) hUcard
      (fun j _ _ => gNested_antitone_j hPmono (by decide) (by omega))
    simp only [Nat.zero_mul, Nat.add_zero] at habel
    obtain ⟨hc1, hc2⟩ := cCheckChordPivot_sound (by decide) (by decide) cert_q14_w6b.2
    rcases hsum with hB1 | ⟨hL6_pos, hB2⟩
    · change (∑ j ∈ Icc 1 6, _) + _ + _ ≤ ((puncture D V u 6).card + 4) * ((puncture D V u 6).card + 4 - 1) at hB1
      rw [hU] at hB1
      omega
    · change (∑ j ∈ Icc 1 5, _) + ((bfs D V u 6).card - 1) * _ + _ + 4 * _ ≤
          ((puncture D V u 6).card + 4) * ((puncture D V u 6).card + 4 - 1) at hB2
      rw [hU] at hB2
      set g := gNested 14 (14 + 1) 6 7 (14 + 1) 4 1 (cPVal 14 2) [2, 4]
      have hsplit : ∑ j ∈ Icc 1 6, (bfs D V u j).card * g j =
          (∑ j ∈ Icc 1 5, (bfs D V u j).card * g j) + ((bfs D V u 6).card - 1) * g 6 + g 6 := by
        rw [sum_Icc_succ_top (by decide : 1 ≤ 6)]
        change (∑ j ∈ Icc 1 5, (bfs D V u j).card * g j) + (bfs D V u 6).card * g 6 = _
        have hmul : (bfs D V u 6).card * g 6 = ((bfs D V u 6).card - 1) * g 6 + g 6 := by
          conv_lhs => rw [show (bfs D V u 6).card = ((bfs D V u 6).card - 1) + 1 by omega]
          ring
        omega
      have hgk_le : g 6 ≤ ∑ j ∈ Icc 1 6, (cPVal 14 2 j - cPVal 14 2 (j - 1)) * g j := by
        have h1 : (cPVal 14 2 6 - cPVal 14 2 5) * g 6 ≤
            ∑ j ∈ Icc 1 6, (cPVal 14 2 j - cPVal 14 2 (j - 1)) * g j :=
          single_le_sum (f := fun j => (cPVal 14 2 j - cPVal 14 2 (j - 1)) * g j)
            (fun _ _ => Nat.zero_le _) (mem_Icc.mpr (by decide : 1 ≤ 6 ∧ 6 ≤ 6))
        have hdiff : 1 ≤ cPVal 14 2 6 - cPVal 14 2 5 := by decide
        have h2 : g 6 ≤ (cPVal 14 2 6 - cPVal 14 2 5) * g 6 := Nat.le_mul_of_pos_left (g 6) hdiff
        exact h2.trans h1
      omega

/-! ### 7. Unified `cBisectEX`, `cCheckKDown`, & `cCheckQ` Soundness -/

private theorem cBisectEX_sound {D : CH.Digraph} {V : Finset ℕ} {u q k mode : ℕ} {ds : List ℕ}
    (hq9 : 9 ≤ q) (hk1 : 1 ≤ k) (hkb : k + 1 ≤ q / 2)
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noPairFan : ¬ IsCompleteFan D V q (bfs D V u (k + 1)) (bfs D V u (k + 2)))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → cPVal q mode s ≤ (puncture D V v s).card)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q)
    (hnx : cNxBase q k mode ≤ q + 1)
    (hpk1 : 1 ≤ cPVal q mode k)
    (hell_pos : ∀ j ∈ Icc 1 k, (q + 1) + cNxBase q k mode ≤ cPVal q mode (k - j + 2) + cLossBase q k mode + 1)
    {e x : ℕ}
    (hUcard : (puncture D V u k).card = cPVal q mode k + x)
    (hNcard : (bfs D V u (k + 1)).card + x = cNxBase q k mode + e)
    (hNpos : 1 ≤ (bfs D V u (k + 1)).card)
    (hshort : (bfs D V u (k + 2)).card + (e + cLossBase q k mode) < q + 1)
    (hsafe_or : ((bfs D V u (k + 1)).card - 1) / q ≤ e + cLossBase q k mode ∨
      (e + cLossBase q k mode = 0 ∧ (bfs D V u (k + 1)).card = q + 1)) :
    ∀ (fuel e0 e1 x0 x1 : ℕ),
      e1 + cLossBase q k mode ≤ q - 1 →
      e0 ≤ e → e ≤ e1 → x0 ≤ x → x ≤ x1 →
      cBisectEX q k (q / 2) (cNxBase q k mode) (cPVal q mode k) (cLossBase q k mode) mode
        (decide (q - q / 2 = q / 2))
        (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q - q / 2) (q + 1 - d) (cPVal q mode))).reverse)))
        (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q / 2) (q + 1 - d) (cPVal q mode))).reverse)))
        fuel e0 e1 x0 x1 = true →
      False
  | 0, _, _, _, _, _, _, _, _, _, hcert => by simp [cBisectEX] at hcert
  | fuel + 1, e0, e1, x0, x1, he1_bd, he0, he1, hx0, hx1, hcert => by
    set b := q / 2
    set nx := cNxBase q k mode
    set pk := cPVal q mode k
    set lb := cLossBase q k mode
    set N := bfs D V u (k + 1)
    set dpA := ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))
    set dpB := ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))
    have hxMax : x ≤ nx + e1 - 1 := by dsimp only [nx, N] at hNcard hNpos ⊢; omega
    have hnot_empty1 : ¬ (nx + e1 - 1 < x0) := by omega
    unfold cBisectEX at hcert
    simp only [cForceNat_eq, cNatMin_eq, blt_eq_decide, beq_eq_decide, ble_eq_decide,
      hnot_empty1, decide_false, Bool.false_eq_true, ↓reduceIte] at hcert
    set x1' := min x1 (nx + e1 - 1)
    have hx_le_x1' : x ≤ x1' := le_min hx1 hxMax
    have hcond_e : (decide (e1 < e0) || decide (x1' < x0)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact ⟨by omega, by omega⟩
    simp only [hcond_e, Bool.false_eq_true, ↓reduceIte] at hcert
    have hPmono : ∀ s, cPVal q mode s ≤ cPVal q mode (s + 1) := cPVal_mono q mode
    have hN2q : N.card ≤ 2 * q := by dsimp only [N, nx] at hNcard ⊢; omega
    have hnq : N.card ≤ q * q := by nlinarith only [hN2q, hq9]
    have hsub : ∀ i, 1 ≤ i → i ≤ k + 2 → bfs D V u i ⊆ V := fun i _ _ => bfs_sub hu i
    have hdisj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j →
        Disjoint (bfs D V u i) (bfs D V u j) := fun i j _ _ _ _ hne => bfs_disj i j hne
    have hstepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ bfs D V u i,
        outN D V v ⊆ (Icc 1 (i + 1)).biUnion (bfs D V u) :=
      fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy
    by_cases hbox : (!(cHasSpecialInEX q k mode e0 e1 x0 x1') &&
        cCheckShiftedBox q k b nx pk lb mode e0 e1 x0 x1' (decide (q - b = b)) dpA dpB) = true
    · have hsh : cCheckShiftedBox q k b nx pk lb mode e0 e1 x0 x1' (decide (q - b = b)) dpA dpB = true :=
        (Bool.and_eq_true _ _).mp hbox |>.2
      rcases cCheckShiftedBox_sound hq9 hk1 hkb hnx he1_bd hpk1 hell_pos hds hsh
          he0 he1 hx0 hx_le_x1' hNpos hNcard with hlow_bud | hstrict
      · have hbud : (puncture D V u k).card + billSubdiag q (q + 1) (e + lb) N.card b ≤ q * b := by
          rw [hUcard]; exact hlow_bud
        have hok := low_depth_local_noFan_step free (by omega) hu (fun v hv => (reg v hv).ge) noPairFan
          (by dsimp only [b]; omega) (by dsimp only [b]; omega) (by omega) hNpos hnq hsafe_or hbud
        omega
      · have hrel := closed_layer_super_relV_cap_sum (L := bfs D V u) (q := q) (k := k) (b := b)
          (loss := e + lb) (P := cPVal q mode) (ds := ds) free (by omega) (by dsimp only [b]; omega)
          (by dsimp only [b]; omega) hsub hdisj hstepL (fun v hv => (reg v hv).ge) noPairFan hPmono
          low hshort hNpos hnq hsafe_or hds
        have habel := abel_antitone_lower_nat (L := bfs D V u) (P := cPVal q mode)
          (g := gCapSharp q k b N.card (e + lb) (cPVal q mode) ds) (k := k) (x := x)
          hk1 (cPVal_zero q mode) hPmono (fun a _ b' _ hne => bfs_disj a b' hne)
          (fun j _ hjk => low u hu j (by omega)) hUcard
          (fun j _ _ => gCapSharp_antitone_j hPmono (by omega) (by omega))
        change ∑ j ∈ Icc 1 k, _ ≤ (puncture D V u k).card * ((puncture D V u k).card - 1) at hrel
        rw [hUcard] at hrel
        dsimp only [N] at hstrict
        dsimp only [b, N] at habel
        dsimp only [b, pk] at hrel
        omega
    · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hcert
      by_cases hleaf : (decide (e0 = e1) && decide (x0 = x1')) = true
      · simp only [hleaf, ↓reduceIte] at hcert
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hleaf
        obtain ⟨heEq, hxEq⟩ := hleaf
        have he_val : e = e0 := by omega
        have hx_val : x = x0 := by omega
        have hN_val : nx + e0 - x0 = N.card := by dsimp only [nx, N] at hNcard ⊢; omega
        unfold cCheckLeaf at hcert
        simp only [cForceNat_eq, hN_val] at hcert
        by_cases hw6 : cIsW6Special q k mode e0 N.card = true
        · unfold cIsW6Special at hw6
          simp only [beq_eq_decide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw6
          obtain ⟨hmode2, ⟨⟨⟨hq12, hk5⟩, he1'⟩, hN13⟩ | ⟨⟨⟨hq14, hk6⟩, he1'⟩, hN15⟩⟩ := hw6
          · subst hmode2 hq12 hk5
            have hnx12 : nx = 12 := by dsimp only [nx]; decide
            have hlb0 : lb = 0 := by dsimp only [lb]; decide
            have hx0_eq : x = 0 := by omega
            rw [hx0_eq] at hUcard
            rw [he_val, he1', hlb0, Nat.add_zero] at hshort
            exact w6a_q12_contradiction free hu reg low hUcard hN13 hshort
          · subst hmode2 hq14 hk6
            have hnx14 : nx = 14 := by dsimp only [nx]; decide
            have hlb0 : lb = 0 := by dsimp only [lb]; decide
            have hx0_eq : x = 0 := by omega
            rw [hx0_eq] at hUcard
            rw [he_val, he1', hlb0, Nat.add_zero] at hshort
            exact w6b_q14_contradiction free hu reg low hUcard hN15 hshort
        · simp only [hw6, Bool.false_eq_true, ↓reduceIte] at hcert
          by_cases hpre : cCheckLeafPrecomp q k b nx pk lb mode e0 x0 (decide (q - b = b)) dpA dpB = true
          · have hstrict := cCheckLeafPrecomp_sound (by omega) hk1 hpre (by rw [← he_val, ← hx_val]; exact hNcard)
            rw [← he_val, ← hx_val] at hstrict
            have hrel := closed_layer_super_relV_cap_sum (L := bfs D V u) (q := q) (k := k) (b := b)
              (loss := e + lb) (P := cPVal q mode) (ds := ds) free (by omega) (by dsimp only [b]; omega)
              (by dsimp only [b]; omega) hsub hdisj hstepL (fun v hv => (reg v hv).ge) noPairFan hPmono
              low hshort hNpos hnq hsafe_or hds
            have habel := abel_antitone_lower_nat (L := bfs D V u) (P := cPVal q mode)
              (g := gCapSharp q k b N.card (e + lb) (cPVal q mode) ds) (k := k) (x := x)
              hk1 (cPVal_zero q mode) hPmono (fun a _ b' _ hne => bfs_disj a b' hne)
              (fun j _ hjk => low u hu j (by omega)) hUcard
              (fun j _ _ => gCapSharp_antitone_j hPmono (by omega) (by omega))
            change ∑ j ∈ Icc 1 k, _ ≤ (puncture D V u k).card * ((puncture D V u k).card - 1) at hrel
            rw [hUcard] at hrel
            dsimp only [N] at hstrict
            dsimp only [b, N] at habel
            dsimp only [b, pk] at hrel
            omega
          · simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hcert
            have hex_pt : ∃ hW bH dsH, cCheckPointWith q k mode e N.card hW bH dsH = true := by
              rw [he_val]
              cases hl : lookupHint q k e0 N.card (if mode.beq 0 then paltHints else biregHints) with
              | none =>
                rw [hl] at hcert
                exact ⟨0, b, cQuickDs q (e0 + lb), hcert⟩
              | some v =>
                rcases v with ⟨hW, bH, dsH⟩
                rw [hl] at hcert
                exact ⟨hW, bH, dsH, hcert⟩
            obtain ⟨hW, bH, dsH, hpt⟩ := hex_pt
            obtain ⟨hhW, hvalid, hbH1, hbHq, hdsH, hstrict⟩ := cCheckPointWith_sound (by omega) hk1 hNcard hpt
            have hrel := closed_layer_nested_super_relV_sum (L := bfs D V u) (q := q) (k := k) (b := bH)
              (hW := hW) (loss := e + lb) (P := cPVal q mode) (ds := dsH) free (by omega) hk1 hbH1 hbHq
              hsub hdisj hstepL (fun v hv => (reg v hv).ge) noPairFan hPmono low hshort hNpos hnq
              hhW hvalid hsafe_or hdsH
            have habel := abel_antitone_lower_nat (L := bfs D V u) (P := cPVal q mode)
              (g := gNested q (q + 1) k bH N.card hW (e + lb) (cPVal q mode) dsH) (k := k) (x := x)
              hk1 (cPVal_zero q mode) hPmono (fun a _ b' _ hne => bfs_disj a b' hne)
              (fun j _ hjk => low u hu j (by omega)) hUcard
              (fun j _ _ => gNested_antitone_j hPmono (by omega) (by omega))
            change (∑ j ∈ Icc 1 k, _) + hW * _ ≤
                ((puncture D V u k).card + hW) * ((puncture D V u k).card + hW - 1) at hrel
            rw [hUcard] at hrel
            dsimp only [N] at hstrict
            dsimp only [N, lb] at habel
            dsimp only [pk, lb] at hrel
            omega
      · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hcert
        by_cases he_lt : e0 < e1
        · simp only [he_lt, decide_true, ↓reduceIte, Bool.and_eq_true] at hcert
          set em := (e0 + e1) / 2
          by_cases hside : e ≤ em
          · exact cBisectEX_sound hq9 hk1 hkb free hu reg noPairFan low hds hnx hpk1 hell_pos
              hUcard hNcard hNpos hshort hsafe_or fuel e0 em x0 x1' (by omega) he0 hside hx0 hx_le_x1' hcert.1
          · exact cBisectEX_sound hq9 hk1 hkb free hu reg noPairFan low hds hnx hpk1 hell_pos
              hUcard hNcard hNpos hshort hsafe_or fuel (em + 1) e1 x0 x1' he1_bd (by omega) he1 hx0 hx_le_x1' hcert.2
        · simp only [he_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hcert
          by_cases hx_peel : (decide (x0 = 0) && decide (2 ≤ x1')) = true
          · simp only [hx_peel, ↓reduceIte, Bool.and_eq_true] at hcert
            by_cases hx_zero : x = 0
            · exact cBisectEX_sound hq9 hk1 hkb free hu reg noPairFan low hds hnx hpk1 hell_pos
                hUcard hNcard hNpos hshort hsafe_or fuel e0 e1 0 0 he1_bd he0 he1 (by omega) (by omega) hcert.1
            · exact cBisectEX_sound hq9 hk1 hkb free hu reg noPairFan low hds hnx hpk1 hell_pos
                hUcard hNcard hNpos hshort hsafe_or fuel e0 e1 1 x1' he1_bd he0 he1 (by omega) hx_le_x1' hcert.2
          · simp only [hx_peel, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
            set xm := (x0 + x1') / 2
            by_cases hside : x ≤ xm
            · exact cBisectEX_sound hq9 hk1 hkb free hu reg noPairFan low hds hnx hpk1 hell_pos
                hUcard hNcard hNpos hshort hsafe_or fuel e0 e1 x0 xm he1_bd he0 he1 hx0 hside hcert.1
            · exact cBisectEX_sound hq9 hk1 hkb free hu reg noPairFan low hds hnx hpk1 hell_pos
                hUcard hNcard hNpos hshort hsafe_or fuel e0 e1 (xm + 1) x1' he1_bd he0 he1 (by omega) hx_le_x1' hcert.2

private theorem cCheckKDown_extract {q mode b : ℕ} (ds : List ℕ) :
    ∀ (m : ℕ),
      cCheckKDown q mode b (decide (q - b = b)) m
        (ds.map (fun d => (d, ((List.range m).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
        (ds.map (fun d => (d, ((List.range m).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))) = true →
      ∀ k, 1 ≤ k → k ≤ m →
        cCheckQKWithDP q k mode b (decide (q - b = b))
          (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
          (ds.map (fun d => (d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))) = true
  | 0, _, _, hk1, hkm => by omega
  | m + 1, hcert, k, hk1, hkm => by
    unfold cCheckKDown at hcert
    rw [Bool.and_eq_true] at hcert
    by_cases htop : k = m + 1
    · subst htop; exact hcert.1
    · have hkm' : k ≤ m := by omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hrest := hcert.2
      dsimp only at hrest
      rw [cForceTailTbl_eq] at hrest
      have htailA : (ds.map (fun d => (d, ((List.range (m' + 1 + 1)).map
            (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse))).map (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (d, ((List.range (m' + 1)).map
            (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_b]
      have htailB : (ds.map (fun d => (d, ((List.range (m' + 1 + 1)).map
            (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))).map (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (d, ((List.range (m' + 1)).map
            (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_b]
      rw [htailA] at hrest
      have hdown : cCheckKDown q mode b (decide (q - b = b)) (m' + 1)
          (ds.map (fun d => (d, ((List.range (m' + 1)).map
            (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)))
          (ds.map (fun d => (d, ((List.range (m' + 1)).map
            (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse))) = true := by
        by_cases hEq : q - b = b
        · have hAB :
            ds.map (fun d => (d, ((List.range (m' + 1)).map
              (dpMonoSharp q d (q - b) (q + 1 - d) (cPVal q mode))).reverse)) =
            ds.map (fun d => (d, ((List.range (m' + 1)).map
              (dpMonoSharp q d b (q + 1 - d) (cPVal q mode))).reverse)) := by
            rw [hEq]
          rw [ite_eq_left (decide_eq_true hEq), hAB] at hrest
          rwa [hAB]
        · rw [ite_eq_right (by rw [decide_eq_false hEq]; exact Bool.false_ne_true), cForceTailTbl_eq, htailB] at hrest
          exact hrest
      exact cCheckKDown_extract ds (m' + 1) hdown k hk1 hkm'

private theorem cCheckQ_extract {q mode kMax : ℕ} (hcert : cCheckQ q mode kMax = true) :
    ∀ k, 1 ≤ k → k ≤ kMax →
      cCheckQKWithDP q k mode (q / 2) (decide (q - q / 2 = q / 2))
        ((cRectDs q).map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q - q / 2) (q + 1 - d) (cPVal q mode))).reverse)))
        ((cRectDs q).map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q / 2) (q + 1 - d) (cPVal q mode))).reverse))) = true := by
  unfold cCheckQ at hcert
  simp only [cForceNat_eq, cForceTbl_eq, beq_eq_decide, cDpMonoList_eq] at hcert
  have hdown : cCheckKDown q mode (q / 2) (decide (q - q / 2 = q / 2)) kMax
      ((cRectDs q).map (fun d => (d, ((List.range kMax).map
        (dpMonoSharp q d (q - q / 2) (q + 1 - d) (cPVal q mode))).reverse)))
      ((cRectDs q).map (fun d => (d, ((List.range kMax).map
        (dpMonoSharp q d (q / 2) (q + 1 - d) (cPVal q mode))).reverse))) = true := by
    by_cases hEq : q - q / 2 = q / 2
    · have hAB :
        (cRectDs q).map (fun d => (d, ((List.range kMax).map
          (dpMonoSharp q d (q - q / 2) (q + 1 - d) (cPVal q mode))).reverse)) =
        (cRectDs q).map (fun d => (d, ((List.range kMax).map
          (dpMonoSharp q d (q / 2) (q + 1 - d) (cPVal q mode))).reverse)) := by
        rw [hEq]
      rw [decide_eq_true hEq, ite_eq_left rfl, hAB] at hcert
      rw [decide_eq_true hEq, hAB]
      exact hcert
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true] at hcert
      rw [decide_eq_false hEq]
      exact hcert
  exact cCheckKDown_extract (cRectDs q) kMax hdown

private theorem cRectDs_valid {q : ℕ} (hq9 : 9 ≤ q) : ∀ d ∈ cRectDs q, 2 ≤ d ∧ d ≤ q := by
  intro d hd
  unfold cRectDs at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> omega

/-- Unified induction step from `cCheckQKWithDP`: proves
`cPVal q mode (k + 1) + ((q + 1) - cLossBase q k mode) ≤ (puncture D V u (k + 2)).card`! -/
private theorem cCheckQKWithDP_step {D : CH.Digraph} {V : Finset ℕ} {u q k mode : ℕ}
    (hq9 : 9 ≤ q) (hk1 : 1 ≤ k) (hkb : k + 1 ≤ q / 2)
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hmode_nf : mode = 0 ∨ ∀ N T, ¬ IsCompleteFan D V q N T)
    (hmode_ok : mode = 0 ∨ mode = 1 ∨ mode = 2)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → cPVal q mode s ≤ (puncture D V v s).card)
    (hcert : cCheckQKWithDP q k mode (q / 2) (decide (q - q / 2 = q / 2))
      ((cRectDs q).map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q - q / 2) (q + 1 - d) (cPVal q mode))).reverse)))
      ((cRectDs q).map (fun d => (d, ((List.range k).map (dpMonoSharp q d (q / 2) (q + 1 - d) (cPVal q mode))).reverse))) = true) :
    cPVal q mode (k + 1) + ((q + 1) - cLossBase q k mode) ≤ (puncture D V u (k + 2)).card := by
  classical
  have hnx_eq : cPVal q mode (k + 1) = cPVal q mode k + cNxBase q k mode := by
    rcases hmode_ok with rfl | rfl | rfl
    · rw [cPVal_mode0_eq, cPVal_mode0_eq, cNxBase_mode0]; unfold pAlt
      have hmul : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
      have hd1 : k / 2 ≤ (q + 1) * k := (Nat.div_le_self k 2).trans (Nat.le_mul_of_pos_left k (by omega))
      have hd2 : (k + 1) / 2 ≤ (q + 1) * (k + 1) :=
        (Nat.div_le_self (k + 1) 2).trans (Nat.le_mul_of_pos_left (k + 1) (by omega))
      omega
    · rw [cPVal_mode1_eq, cPVal_mode1_eq, cNxBase_mode1]; ring
    · rw [cPVal_mode2_eq, cPVal_mode2_eq, cNxBase_mode2]
      have hmul : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
      have hpos : 1 ≤ (q + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
      split_ifs <;> omega
  have hnx_le : cNxBase q k mode ≤ q + 1 := by
    rcases hmode_ok with rfl | rfl | rfl
    · rw [cNxBase_mode0]; omega
    · rw [cNxBase_mode1]
    · rw [cNxBase_mode2]; split_ifs <;> omega
  have hlb_le : cLossBase q k mode ≤ 1 := by
    rcases hmode_ok with rfl | rfl | rfl
    · rw [cLossBase_mode0]; omega
    · rw [cLossBase_mode1]; split_ifs <;> omega
    · rw [cLossBase_mode2]; split_ifs <;> omega
  have hpk1 : 1 ≤ cPVal q mode k := by
    have h1 : cPVal q mode 1 ≤ cPVal q mode k := by
      have : ∀ n, cPVal q mode 1 ≤ cPVal q mode (1 + n) := fun n =>
        Nat.rec le_rfl (fun m ih => ih.trans (cPVal_mono q mode (1 + m))) n
      have h := this (k - 1); rwa [show 1 + (k - 1) = k by omega] at h
    have hp1 : cPVal q mode 1 = q + 1 := by
      rcases hmode_ok with rfl | rfl | rfl
      · rw [cPVal_mode0_eq, pAlt_one]
      · rw [cPVal_mode1_eq, Nat.mul_one]
      · rw [cPVal_mode2_eq, Nat.mul_one, ite_eq_right (by omega), Nat.sub_zero]
    omega
  have hP2_ge : 2 * q + 1 ≤ cPVal q mode 2 := by
    rcases hmode_ok with rfl | rfl | rfl
    · rw [cPVal_mode0_eq, pAlt_two]
    · rw [cPVal_mode1_eq]; omega
    · rw [cPVal_mode2_eq, ite_eq_right (by omega)]; omega
  have hP_k1_ge : 2 * q + 1 ≤ cPVal q mode (k + 1) := by
    have : ∀ n, cPVal q mode 2 ≤ cPVal q mode (2 + n) := fun n =>
      Nat.rec le_rfl (fun m ih => ih.trans (cPVal_mono q mode (2 + m))) n
    have h := this (k - 1); rw [show 2 + (k - 1) = k + 1 by omega] at h; omega
  have hell_pos : ∀ j ∈ Icc 1 k,
      (q + 1) + cNxBase q k mode ≤ cPVal q mode (k - j + 2) + cLossBase q k mode + 1 := by
    intro j _
    have hmono2 : cPVal q mode 2 ≤ cPVal q mode (k - j + 2) := by
      have : ∀ n, cPVal q mode 2 ≤ cPVal q mode (2 + n) := fun n =>
        Nat.rec le_rfl (fun m ih => ih.trans (cPVal_mono q mode (2 + m))) n
      have h := this (k - j); rwa [Nat.add_comm] at h
    rcases hmode_ok with rfl | rfl | rfl
    · rw [cPVal_mode0_eq, pAlt_two] at hmono2
      rw [cNxBase_mode0, cLossBase_mode0]; omega
    · rw [cPVal_mode1_eq] at hmono2
      rw [cNxBase_mode1, cLossBase_mode1]; split_ifs <;> omega
    · rw [cPVal_mode2_eq, ite_eq_right (by omega)] at hmono2
      rw [cNxBase_mode2, cLossBase_mode2]; split_ifs <;> omega
  have hnxt := puncture_next_card D V u (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega] at hnxt
  by_contra! hfail
  obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) le_rfl)
  have he_lt_dP2 : e < (q + 1) - cLossBase q k mode := by omega
  have hTpos : 1 ≤ (bfs D V u (k + 2)).card :=
    layer_k2_pos_of_closed free hu (by omega) (fun v hv => low v hv (k + 1) le_rfl)
      prev (by omega) (by omega)
  have he_bd : e + cLossBase q k mode ≤ q - 1 := by omega
  have hshort : (bfs D V u (k + 2)).card + (e + cLossBase q k mode) < q + 1 := by omega
  obtain ⟨x, hUcard⟩ := Nat.exists_eq_add_of_le (low u hu k (by omega))
  set N := bfs D V u (k + 1)
  have hNcard : N.card + x = cNxBase q k mode + e := by
    have := puncture_next_card D V u k; dsimp only [N]; omega
  have hNpos : 1 ≤ N.card :=
    layer_next_pos_subdiag (P := cPVal q mode) (r := q + 1) free hu hk1 (by omega)
      (fun v hv => low v hv (k + 1) le_rfl) prev (by omega) (by omega) (by omega)
  have hsafe_or : (N.card - 1) / q ≤ e + cLossBase q k mode ∨
      (e + cLossBase q k mode = 0 ∧ N.card = q + 1) := by
    by_cases hl0 : e + cLossBase q k mode = 0
    · by_cases hNq : N.card ≤ q
      · left; rw [Nat.div_eq_of_lt (by omega)]; omega
      · right; exact ⟨hl0, by omega⟩
    · left
      have hlt2q : N.card - 1 < 2 * q := by omega
      have hdiv2 : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr hlt2q
      omega
  have noPairFan : ¬ IsCompleteFan D V q N (bfs D V u (k + 2)) := by
    rcases hmode_nf with rfl | noFan
    · intro fan
      obtain ⟨_, _, _, hN_q1, hT_q, _⟩ := fan
      have hl0 : e + cLossBase q k 0 = 0 := by omega
      rw [cLossBase_mode0] at hl0
      have hnx_q : cNxBase q k 0 = q := by rw [cNxBase_mode0]; omega
      omega
    · exact noFan N (bfs D V u (k + 2))
  unfold cCheckQKWithDP at hcert
  simp only [cForceNat_eq, ble_eq_decide, show ¬ q ≤ cLossBase q k mode by omega,
    decide_false, Bool.false_eq_true, ↓reduceIte] at hcert
  exact cBisectEX_sound hq9 hk1 hkb free hu reg noPairFan low (cRectDs_valid hq9) hnx_le hpk1
    hell_pos hUcard hNcard hNpos hshort hsafe_or 18 0 (q - 1 - cLossBase q k mode) 0
    (cNxBase q k mode + (q - 1 - cLossBase q k mode) - 1) (by omega) (Nat.zero_le e)
    (by omega) (Nat.zero_le x) (by omega) hcert

/-! ### 8. Per-`q` Induction Floors for `P_alt` (`9..45`) & Complete-Fan Forcing (`9..44`) -/

private theorem cCheckQPAlt_floor {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq9 : 9 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hcert : cCheckQPAlt q = true) :
    ∀ j ≤ q - q / 2, ∀ u ∈ V, (q + 1) * j - j / 2 ≤ (puncture D V u j).card := by
  unfold cCheckQPAlt at hcert
  simp only [cForceNat_eq] at hcert
  have hExt := cCheckQ_extract hcert
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u hu
    by_cases hj2 : j ≤ 2
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [puncture_zero]
      · rw [Nat.mul_one, puncture_card, Icc_self, sum_singleton,
            bfs_one_eq_outN free (by omega) hu, reg u hu]; omega
      · have h1 : (bfs D V u 1).card = q + 1 := by
          rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
        have h2 := bfs_layer2_ge_subdiag free (by omega) (by omega) (by omega) hu reg
        rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → cPVal q 0 s ≤ (puncture D V v s).card := fun v hv s hs => by
        rw [cPVal_mode0_eq]; exact ih s (by omega) (by omega) v hv
      have hstep := cCheckQKWithDP_step hq9 (by omega) (by omega) free hu reg (Or.inl rfl)
        (Or.inl rfl) low (hExt k (by omega) (by omega))
      rw [cPVal_mode0_eq, cLossBase_mode0] at hstep
      unfold pAlt at hstep
      have hmul : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
      have hd1 : (k + 1) / 2 ≤ (q + 1) * (k + 1) :=
        (Nat.div_le_self (k + 1) 2).trans (Nat.le_mul_of_pos_left (k + 1) (by omega))
      omega

private theorem cCheckQBireg_order {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq9 : 9 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N T, ¬ IsCompleteFan D V q N T)
    (hcert : cCheckQBireg q = true) :
    q * (q + 1) < V.card := by
  unfold cCheckQBireg at hcert
  have hExt := cCheckQ_extract hcert
  by_cases hm2 : q % 2 = 0 ∧ 12 ≤ q ∧ q ≤ 20
  · -- Mode 2 (even `q ∈ {12, 14, 16, 18, 20}`): induct `cPVal q 2` up to `q / 2 + 1`, close via `even_shift_tight_pair`!
    obtain ⟨heven, hq12, hq20⟩ := hm2
    have hmode_eq : cBiregMode q = 2 := by
      unfold cBiregMode; simp [ble_eq_decide, heven, hq12, hq20]
    have hkMax_eq : cBiregKMax q = q / 2 - 1 := by
      unfold cBiregKMax; simp [beq_eq_decide, ble_eq_decide, hq12, hq20]
    rw [hmode_eq, hkMax_eq] at hExt
    have hfloor : ∀ j ≤ q / 2 + 1, ∀ u ∈ V, cPVal q 2 j ≤ (puncture D V u j).card := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj u hu
        by_cases hj2 : j ≤ 2
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · rw [cPVal_zero]; exact Nat.zero_le _
          · rw [cPVal_mode2_eq, ite_eq_right (by omega), Nat.mul_one, Nat.sub_zero,
                puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hu, reg u hu]
          · have h1 : (bfs D V u 1).card = q + 1 := by
              rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
            have h2 := noFan_layer2_ge (by omega) free hu reg noFan
            rw [cPVal_mode2_eq, ite_eq_right (by omega), Nat.sub_zero,
                puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
            omega
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
          have low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → cPVal q 2 s ≤ (puncture D V v s).card :=
            fun v hv s hs => ih s (by omega) (by omega) v hv
          have hstep := cCheckQKWithDP_step hq9 (by omega) (by omega) free hu reg (Or.inr noFan)
            (Or.inr (Or.inr rfl)) low (hExt k (by omega) (by omega))
          have htgt : cPVal q 2 (k + 2) = cPVal q 2 (k + 1) + ((q + 1) - cLossBase q k 2) := by
            rw [cPVal_mode2_eq, cPVal_mode2_eq, cLossBase_mode2]
            have hmul : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
            have hpos : 1 ≤ (q + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
            split_ifs <;> omega
          omega
    apply even_shift_tight_pair (by omega) heven ne free reg noFan
    · intro v hv
      have h := hfloor (q / 2 - 1) (by omega) v hv
      rw [cPVal_mode2_eq, ite_eq_right (by omega), Nat.sub_zero] at h; exact h
    · intro v hv
      have h := hfloor (q / 2 + 1) le_rfl v hv
      rw [cPVal_mode2_eq, ite_eq_left (by omega)] at h; exact h
  · -- Mode 1 (odd `q` or even `q ∉ 12..20`): induct `(q + 1) * j ≤ |P(u, j)| + allowance q j`, close via `subdiag1_order_of_ideal_floor_allow`!
    have hmode_eq : cBiregMode q = 1 := by
      unfold cBiregMode
      simp only [beq_eq_decide, ble_eq_decide]
      have hfalse : (decide (q % 2 = 0) && decide (12 ≤ q) && decide (q ≤ 20)) = false := by
        rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
            decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : q % 2 = 0
        · by_cases h2 : 12 ≤ q
          · exact Or.inr fun h3 => hm2 ⟨h1, h2, h3⟩
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hkMax_eq : cBiregKMax q = q - q / 2 - 2 := by
      unfold cBiregKMax
      simp only [beq_eq_decide, ble_eq_decide]
      by_cases hodd : q % 2 = 1
      · simp only [hodd, decide_true, Bool.true_or, ↓reduceIte]; omega
      · have heven : q % 2 = 0 := by omega
        have hnot1220 : (decide (12 ≤ q) && decide (q ≤ 20)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_cases h2 : 12 ≤ q
          · exact Or.inr fun h3 => hm2 ⟨heven, h2, h3⟩
          · exact Or.inl h2
        simp only [hodd, decide_false, Bool.false_or, hnot1220, Bool.false_eq_true, ↓reduceIte]
        omega
    rw [hmode_eq, hkMax_eq] at hExt
    have hfloors : ∀ j ≤ q - q / 2, ∀ u ∈ V,
        (q + 1) * j ≤ (puncture D V u j).card + allowance q j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj u hu
        by_cases hj2 : j ≤ 2
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · simp [puncture_zero]
          · rw [Nat.mul_one, puncture_card, Icc_self, sum_singleton,
                bfs_one_eq_outN free (by omega) hu, reg u hu]; omega
          · have h1 : (bfs D V u 1).card = q + 1 := by
              rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
            have h2 := noFan_layer2_ge (by omega) free hu reg noFan
            rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
            omega
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
          have low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → cPVal q 1 s ≤ (puncture D V v s).card := by
            intro v hv s hs
            rw [cPVal_mode1_eq]
            have h1 := ih s (by omega) (by omega) v hv
            have ha : allowance q s = 0 := by unfold allowance; split_ifs <;> omega
            omega
          have hstep := cCheckQKWithDP_step hq9 (by omega) (by omega) free hu reg (Or.inr noFan)
            (Or.inr (Or.inl rfl)) low (hExt k (by omega) (by omega))
          rw [cPVal_mode1_eq] at hstep
          have hlb_eq : cLossBase q k 1 = allowance q (k + 2) := by
            rw [cLossBase_mode1]; unfold allowance; split_ifs <;> omega
          have hmul : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
          rw [hlb_eq] at hstep
          have ha_le : allowance q (k + 2) ≤ 1 := by unfold allowance; split_ifs <;> omega
          omega
    exact subdiag1_order_of_ideal_floor_allow (by omega) ne free reg hfloors

/-! ### 9. Unconditional All-`q` Headline Theorems -/

/-- **Theorem 1 (Unconditional All-`q` Sharp `P_alt` Collar Floor, ALL `q ≥ 9`):**
In EVERY `q`-free `(q + 1)`-out-regular digraph (`q ≥ 9`) of arbitrary order,
`(q + 1) * j - j / 2 ≤ (puncture D V u j).card` for every `j ≤ q - q / 2` and every `u ∈ V`! -/
theorem pAlt_all_ge_9 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq9 : 9 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    ∀ j ≤ q - q / 2, ∀ u ∈ V, (q + 1) * j - j / 2 ≤ (puncture D V u j).card := by
  by_cases h46 : 46 ≤ q
  · exact subdiag1_collar_floor_ge_46 h46 free reg
  · apply cCheckQPAlt_floor hq9 free reg
    by_cases h21 : q < 21
    · exact cCheckRange_sound cert_palt_9_20 hq9 (by omega)
    · by_cases h33 : q < 33
      · exact cCheckRange_sound cert_palt_21_32 (by omega) (by omega)
      · exact cCheckRange_sound cert_palt_33_45 (by omega) (by omega)

/-- **Theorem 2 (Unconditional All-`q` Complete-Fan Dichotomy, ALL `q ≥ 9`):**
Every nonempty `q`-free `(q + 1)`-out-regular digraph (`q ≥ 9`) with `V.card ≤ q * (q + 1)`
MUST contain a `C_{q+1}` complete fan `(N, T)`! -/
theorem subdiag1_forces_complete_fan_all_ge_9 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq9 : 9 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hV : V.card ≤ q * (q + 1)) :
    ∃ N T, IsCompleteFan D V q N T := by
  by_cases h45 : 45 ≤ q
  · exact subdiag1_forces_complete_fan_ge_45 h45 ne free reg hV
  · by_contra! noFan
    have hcert : cCheckQBireg q = true := by
      by_cases h19 : q < 19
      · exact cCheckRange_sound cert_bireg_9_18 hq9 (by omega)
      · by_cases h29 : q < 29
        · exact cCheckRange_sound cert_bireg_19_28 (by omega) (by omega)
        · by_cases h37 : q < 37
          · exact cCheckRange_sound cert_bireg_29_36 (by omega) (by omega)
          · exact cCheckRange_sound cert_bireg_37_44 (by omega) (by omega)
    have hgt := cCheckQBireg_order hq9 ne free reg noFan hcert
    omega

/-- Unconditional `CHdegAt q r` for ALL `1 ≤ q` and ALL `1 ≤ r ≤ 9` (above AND below the diagonal!),
removing the unused `r ≤ q` hypothesis from `Core.ch_base_r_le_9`. Immediately closes `r = q + 1`
for all `q ∈ {1, ..., 8}` (non-biregular included!). -/
theorem chdegAt_r_le_9_all {q r : ℕ} (hq : 1 ≤ q) (r1 : 1 ≤ r) (r9 : r ≤ 9) : CHdegAt q r := by
  apply chdegAt_of_range hq
  intro n D hn hle hloop hdeg
  have hceil : CH.ceilDiv n r ≤ q := by
    unfold CH.ceilDiv
    exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r)).mpr (by
      have := Nat.mul_comm q r; omega)
  obtain ⟨L, hL, hlen⟩ := LeanCH.Results.degree_one_to_nine D hn r1 r9 hloop hdeg
  exact ⟨L, hL, hlen.trans hceil⟩

/-- **Theorem 3 (Unconditional All-`q` Bi-Regular Subdiagonal CH, ALL `q ≥ 1`):**
Every nonempty `q`-free `(q + 1)`-bi-regular digraph (`q ≥ 1`) has strictly more than
`q * (q + 1)` vertices! -/
theorem biregular_subdiag1_ch_all {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq1 : 1 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (outReg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (inReg : ∀ v ∈ V, (inN D V v).card = q + 1) :
    q * (q + 1) < V.card := by
  by_cases h8 : q ≤ 8
  · exact chdegAt_r_le_9_all hq1 (by omega) (by omega) D V ne
      (fun v hv => (outReg v hv).ge) free
  · by_contra! hV
    obtain ⟨N, T, fan⟩ := subdiag1_forces_complete_fan_all_ge_9 (by omega) ne free outReg hV
    have hge := subdiag1_biregular_complete_fan_order hq1 free outReg inReg fan
    omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.pAlt_all_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.pAlt_all_ge_9

/-- info: 'LeanCH.Subdiagonal.subdiag1_forces_complete_fan_all_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag1_forces_complete_fan_all_ge_9

/-- info: 'LeanCH.Subdiagonal.biregular_subdiag1_ch_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.biregular_subdiag1_ch_all
