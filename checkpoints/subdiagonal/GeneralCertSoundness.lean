import checkpoints.subdiagonal.GeneralSubdiagCerts
import checkpoints.subdiagonal.FanBudgetRelV
import checkpoints.subdiagonal.BiregularAllQ
import checkpoints.subdiagonal.RootStratifiedAllQ

/-!
# Soundness Bridge for `GeneralSubdiagCerts` & Unconditional `CHdegAt q (q + 1)` (`88 ≤ q ≤ 363`)
(`checkpoints/subdiagonal/GeneralCertSoundness.lean`)

Proves 100% of the pure-`Nat` evaluator equivalences and certificate extraction theorems for
`checkpoints/subdiagonal/GeneralSubdiagCerts.lean` (zero `sorry`, zero `native_decide`,
axioms strictly `[propext, Classical.choice, Quot.sound]`):

1. **Core Pure-`Nat` Bridge & Two-Cap `NestedSuperRelV` Engine:**
   - Exact equivalences for `cForce*`, `cNatMax`, `cNatMin`, `cPeelCap`, `cPeelSharp`, `cDpStep`,
     `cDpIter`, `cPAlt`, `cAVal`, `cPReg`, `cPFan`, `cPVal`, `cPMin`, `cDPMin`, `cDpRaw`,
     `cDpMonoList`, `cEllGen`, `cBillNested`, `cAllDsValid`, `cCheckRange`, `cCheckList`,
     `cMaxConcProd`, `cBillBoxCoupled`, `cBillPlusXBox`.
   - `dpMonoTwoCap` / `ellThreeCap` / `gNestedTwoCap` / `gCapTwoCap` plus
     `closed_layer_nested_twoCap_pointwise`, rigorously handling BOTH `cap0 = cap1` and `dcF = 1`
     (`cap0 = ck < q = cap1`) as well as exact `nCard - h_d` and capped `q + 1 - d` jumps.
2. **Tier 0A (`112 ≤ q ≤ 363`) & Tier 0B (`88 ≤ q ≤ 111`) Complete Soundness:**
   - Proves `cDpLinPAlt_le_dpRawSubdiag`, `cLowDepthEndRS_sound`, `cO1LazyRS_sound`,
     `cCheckO1LimRS_step`, `rootStrat_floor_of_fastRS`, and directly proves the unconditional
     theorem **`chdegAt_subdiag1_88_363 : ∀ {q : ℕ}, 88 ≤ q → q ≤ 363 → CHdegAt q (q + 1)`**!
3. **Tier 1 (`30, 32..87`) Complete Soundness (`tier1_cert_sound`):**
   - Full soundness of `cCheckShiftedBox`, `cCheckLeafPrecomp`, `cCheckPointWith`, `cBisectT1`,
     `cCheckT1K`, `cCheckT1KDown`, and `cCheckTier1Q` for `cert_tier1_30_45`, `cert_tier1_46_66`,
     and `cert_tier1_67_87`.
4. **Tier 2 (`9..29, 31`) Complete Soundness (`tier2_cert_sound`):**
   - Full soundness of `cBuildCkList`, `cForceTailCkList`, `cCheckT2Leaf`, `cBisectT2`,
     `cCheckT2Dc2`, `cCheckT2Dc`, `cCheckT2CkList`, `cCheckT2K`, `cCheckT2KDown`, and `cCheckTier2Q`
     for `cert_tier2_9_13` through `cert_tier2_26_31`, cleanly exposing the 13-singleton special
     whitelist, low-depth kill, `useP0 = true` `D(D+1)` fast path, precomputed `gCapTwoCap`,
     and exact `gNestedTwoCap` (with sound `min_{1 ≤ j ≤ k-1}` `P_boost` and `caseA` flag).
5. **Standalone Specials Soundness (All 5 Families):**
   - `cCheckDual3Line_sound` & `dual3Line_certs` (3-line LP-dual, 4 singletons),
   - `cCheckI1Std_sound` & `i1Std_certs_q14` / `q16` / `q19` (`i₁`-split standard, 3 singletons),
   - `cCheckW6DSink_sound`, `cCheckW6DBranch_sound`, `cCheckW6DBranch_i1_sound` & packaged Weapon 6D
     certificates (`q = 12, 14, 16, 18`, 6 singletons),
   - `cCheckCaseBHighM_sound` & `caseB_high_m_certs` (Subcase B2b on `q ∈ [12, 14, 16, 18, 20, 22, 24]`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results
open LeanCH.Subdiagonal.GeneralCerts

/-! ### 1. Core Pure-`Nat` Equivalences & Primitives -/

private theorem gcForceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : cForceNat x f = f x := by
  cases x <;> rfl

private theorem gcForceBool_eq {α : Type} (b : Bool) (f : Bool → α) : cForceBool b f = f b := by
  cases b <;> rfl

private theorem gcForceNatList_eq {α : Type} :
    ∀ (xs : List ℕ) (f : List ℕ → α), cForceNatList xs f = f xs
  | [], _ => rfl
  | x :: xs, f => by simp only [cForceNatList, gcForceNat_eq, gcForceNatList_eq]

private theorem gcForceTbl_eq {α : Type} :
    ∀ (tbl : List (ℕ × List ℕ)) (f : List (ℕ × List ℕ) → α), cForceTbl tbl f = f tbl
  | [], _ => rfl
  | (a, xs) :: rest, f => by simp only [cForceTbl, gcForceNat_eq, gcForceNatList_eq, gcForceTbl_eq]

private theorem gcForcePairSpine_eq {α : Type} :
    ∀ (tbl : List (ℕ × List ℕ)) (f : List (ℕ × List ℕ) → α), cForcePairSpine tbl f = f tbl
  | [], _ => rfl
  | (a, xs) :: rest, f => by simp only [cForcePairSpine, gcForceNat_eq, gcForcePairSpine_eq]

private theorem gcForceTailTbl_eq {α : Type} :
    ∀ (tbl : List (ℕ × List ℕ)) (f : List (ℕ × List ℕ) → α),
      cForceTailTbl tbl f = f (tbl.map (fun p => (p.1, p.2.tail)))
  | [], _ => rfl
  | (_, []) :: rest, _f => gcForceTailTbl_eq rest _
  | (_, _ :: _) :: rest, _f => gcForceTailTbl_eq rest _

private theorem gble_eq_decide (a b : ℕ) : a.ble b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hb : a.ble b with
    | false => rfl
    | true => exact (h (Nat.ble_eq.mp hb)).elim

private theorem gblt_eq_decide (a b : ℕ) : a.blt b = decide (a < b) := by
  by_cases h : a < b
  · rw [Nat.blt_eq.mpr h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hb : a.blt b with
    | false => rfl
    | true => exact (h (Nat.blt_eq.mp hb)).elim

private theorem gbeq_eq_decide : ∀ (a b : ℕ), a.beq b = decide (a = b)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => by
    change a.beq b = decide (a + 1 = b + 1)
    rw [gbeq_eq_decide a b]
    by_cases h : a = b <;> simp [h]

private theorem gcNatMax_eq (a b : ℕ) : cNatMax a b = max a b := by
  unfold cNatMax; simp only [gcForceNat_eq, gble_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · have : b ≤ a := by omega
    simp [h, this]

private theorem gcNatMin_eq (a b : ℕ) : cNatMin a b = min a b := by
  unfold cNatMin; simp only [gcForceNat_eq, gble_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · have : b ≤ a := by omega
    simp [h, this]

private theorem gcPeelCap_eq {q : ℕ} (hq : 1 ≤ q) : ∀ m, cPeelCap q m = peelCap q m
  | 0 => by unfold cPeelCap peelCap; simp [gcForceNat_eq]
  | m + 1 => by
    rw [peelCap, ← gcPeelCap_eq hq m]
    unfold cPeelCap
    simp only [gcForceNat_eq]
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

private theorem gcPeelSharpAux_eq {q : ℕ} (hq : 1 ≤ q) :
    ∀ (fuel n h : ℕ), h ≤ fuel → cPeelSharpAux fuel q n h = peelSharp q n h
  | 0, _, 0, _ => by simp [cPeelSharpAux, peelSharp]
  | 0, _, _ + 1, hf => by omega
  | _ + 1, _, 0, _ => by simp [cPeelSharpAux, peelSharp]
  | fuel + 1, n, h + 1, hf => by
    unfold cPeelSharpAux
    conv_rhs => unfold peelSharp
    simp only [gcForceNat_eq, gble_eq_decide, gblt_eq_decide, gbeq_eq_decide,
      gcNatMax_eq, gcNatMin_eq, gcPeelCap_eq hq]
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
            rw [gcPeelSharpAux_eq hq fuel (n - 1) h (by omega),
                gcPeelSharpAux_eq hq fuel (n - min (h + 1) (max 1 (q / (2 * (n - q) - 1))))
                  (h + 1 - min (h + 1) (max 1 (q / (2 * (n - q) - 1)))) (by omega)]

private theorem gcPeelSharp_eq {q : ℕ} (hq : 1 ≤ q) (n h : ℕ) :
    cPeelSharp q n h = peelSharp q n h :=
  gcPeelSharpAux_eq hq h n h le_rfl

private theorem gcDpStep_eq (q d Mp Mc : ℕ) : cDpStep q d Mp Mc = dpStep q d Mp Mc false := by
  unfold cDpStep dpStep
  simp only [gcForceNat_eq, gble_eq_decide, gblt_eq_decide, gcNatMax_eq, gcNatMin_eq,
    Nat.le_zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.max_zero]
  by_cases h0 : Mc = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : Mc ≤ q * d <;> by_cases h2 : 0 < Mc - Mp <;> simp [h1, h2]

private theorem gdpStep_zero_of_gt {q d Mp Mc : ℕ} (hq : 0 < q) (hgt : q * d < Mc) :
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

private theorem gdpIter_self_of_step_zero {q d : ℕ} :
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
      exact gdpIter_self_of_step_zero steps Mc Mc hself

private theorem gcDpIter_eq (q d : ℕ) :
    ∀ steps Mp Mc, cDpIter q d steps Mp Mc = dpIter q d steps Mp Mc false
  | 0, _, _ => rfl
  | steps + 1, Mp, Mc => by
    unfold cDpIter dpIter
    rw [gcForceNat_eq, gcDpStep_eq, gble_eq_decide]
    by_cases hgt : 0 < q ∧ q * d < Mc
    · have hz := gdpStep_zero_of_gt (Mp := Mp) hgt.1 hgt.2
      rw [ite_eq_left hgt]; simp [hz]
    · rw [ite_eq_right hgt]
      by_cases h0 : dpStep q d Mp Mc false = 0
      · simp only [Nat.le_zero, h0, decide_true, ↓reduceIte, Nat.add_zero]
        exact (gdpIter_self_of_step_zero steps Mp Mc h0).symm
      · simp only [Nat.le_zero, h0, decide_false, Bool.false_eq_true, ↓reduceIte, gcForceNat_eq]
        exact gcDpIter_eq q d steps Mc (Mc + dpStep q d Mp Mc false)

private theorem gcBillNested_eq {q : ℕ} (hq : 1 ≤ q) (loss nCard hW d : ℕ) :
    cBillNested q loss nCard hW d = billNested q (q + 1) loss nCard hW d := by
  unfold cBillNested billNested
  simp only [gcForceNat_eq, gcNatMax_eq, gbeq_eq_decide, gcPeelSharp_eq hq]
  by_cases h1 : loss = 0 <;> by_cases h2 : nCard = q + 1 <;> simp [h1, h2]

private theorem gbillNested_zero_eq_billSharp (q r loss nCard d : ℕ) :
    billNested q r loss nCard 0 d = billSharp q r loss nCard d := by
  unfold billNested billSharp; simp

private theorem gbillSharp_le_billSubdiag (q r loss nCard d : ℕ) :
    billSharp q r loss nCard d ≤ billSubdiag q r loss nCard d := by
  unfold billSharp billSubdiag; dsimp only
  split_ifs
  · omega
  · have := peelSharp_le_peelCap q nCard (max 1 (nCard + d - r)); omega

theorem cAllDsValid_sound {q nCard hW : ℕ} :
    ∀ {ds : List ℕ}, cAllDsValid q nCard hW ds = true →
      ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q ∧ max hW (max 1 (nCard + d - (q + 1))) ≤ nCard
  | [], _, _, h => by simp at h
  | d :: rest, hcert, d', hd' => by
    unfold cAllDsValid at hcert
    simp only [gble_eq_decide, gcNatMax_eq, Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases List.mem_cons.mp hd' with rfl | hm
    · exact ⟨hcert.1.1.1, hcert.1.1.2, hcert.1.2⟩
    · exact cAllDsValid_sound hcert.2 d' hm

theorem cCheckRange_sound {f : ℕ → Bool} :
    ∀ {rem q0 q : ℕ}, cCheckRange f rem q0 = true → q0 ≤ q → q < q0 + rem → f q = true
  | 0, _, _, _, _, hlt => by omega
  | rem + 1, q0, q, hcert, hlo, hhi => by
    unfold cCheckRange at hcert
    rw [Bool.and_eq_true] at hcert
    by_cases hEq : q = q0
    · exact hEq ▸ hcert.1
    · exact cCheckRange_sound hcert.2 (by omega) (by omega)

theorem cCheckList_sound {f : ℕ → Bool} :
    ∀ {qs : List ℕ} {q : ℕ}, cCheckList f qs = true → q ∈ qs → f q = true
  | [], _, _, h => by simp at h
  | q0 :: rest, q, hcert, hmem => by
    unfold cCheckList at hcert
    rw [Bool.and_eq_true] at hcert
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hcert.1
    · exact cCheckList_sound hcert.2 hm

private theorem cDedupDs_mem :
    ∀ (l acc : List ℕ) (d : ℕ), d ∈ cDedupDs l acc → d ∈ l ∨ d ∈ acc
  | [], acc, d, hd => by unfold cDedupDs at hd; exact Or.inr (List.mem_reverse.mp hd)
  | x :: rest, acc, d, hd => by
    unfold cDedupDs at hd
    by_cases ha : acc.any (fun y => y.beq x) = true
    · simp only [ha, ↓reduceIte] at hd
      rcases cDedupDs_mem rest acc d hd with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem x h1)
      · exact Or.inr h2
    · simp only [ha] at hd
      rcases cDedupDs_mem rest (x :: acc) d hd with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem x h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3

theorem cRectDsT1_valid {q : ℕ} (hq : 4 ≤ q) :
    ∀ d ∈ cRectDsT1 q, 2 ≤ d ∧ d ≤ q := by
  intro d hd
  unfold cRectDsT1 at hd
  rw [gble_eq_decide] at hd
  by_cases h46 : 46 ≤ q
  · simp only [h46, decide_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  · simp only [h46, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega

theorem cRectDsT2_valid {q : ℕ} (hq : 4 ≤ q) :
    ∀ d ∈ cRectDsT2 q, 2 ≤ d ∧ d ≤ q := by
  intro d hd
  unfold cRectDsT2 at hd
  rcases cDedupDs_mem _ [] d hd with hm | hnil
  · simp only [gcNatMax_eq, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> omega
  · simp at hnil

/-! ### 1B. Floor Functions (`cPAlt`, `cAVal`, `cPReg`, `cPFan`, `cPVal`, `cPMin`, `cDPMin`) -/

theorem cPAlt_eq (q s : ℕ) : cPAlt q s = pAlt q s := rfl

theorem cAVal_le_one (q strat s : ℕ) : cAVal q strat s ≤ 1 := by
  unfold cAVal
  simp only [gbeq_eq_decide, gble_eq_decide]
  split_ifs <;> omega

theorem cAVal_mono (q strat s : ℕ) : cAVal q strat s ≤ cAVal q strat (s + 1) := by
  unfold cAVal
  simp only [gbeq_eq_decide, gble_eq_decide, decide_eq_true_eq]
  split_ifs <;> omega

theorem cPReg_zero (q strat cap : ℕ) : cPReg q strat cap 0 = 0 := rfl

theorem cPFan_zero (q strat cap : ℕ) : cPFan q strat cap 0 = 0 := rfl

theorem cPVal_zero (q strat cap : ℕ) (isFan : Bool) : cPVal q strat cap isFan 0 = 0 := by
  cases isFan <;> rfl

private theorem gcPVal_false (q strat cap : ℕ) : cPVal q strat cap false = cPReg q strat cap := rfl

private theorem gcPVal_true (q strat cap : ℕ) : cPVal q strat cap true = cPFan q strat cap := rfl

theorem cPReg_ge_pAlt (q strat cap s : ℕ) : pAlt q s ≤ cPReg q strat cap s := by
  cases s with
  | zero => simp [cPReg, pAlt]
  | succ s' =>
    unfold cPReg
    simp only [gbeq_eq_decide, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      gcNatMax_eq]
    exact le_max_right _ _

theorem cPReg_cap_q_eq_pAlt {q strat s : ℕ} (hs : s ≤ 2 * q) :
    cPReg q strat q s = pAlt q s := by
  cases s with
  | zero => simp [cPReg, pAlt]
  | succ s' =>
    unfold cPReg cPAlt pAlt
    simp only [gbeq_eq_decide, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      gcNatMax_eq, gcNatMin_eq]
    have hmin : min ((s' + 1) / 2) q = (s' + 1) / 2 := by omega
    rw [hmin]
    omega

theorem cPReg_mono {q : ℕ} (hq1 : 1 ≤ q) (strat cap s : ℕ) :
    cPReg q strat cap s ≤ cPReg q strat cap (s + 1) := by
  cases s with
  | zero => simp [cPReg_zero]
  | succ s' =>
    unfold cPReg cPAlt
    simp only [gbeq_eq_decide, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      gcNatMax_eq, gcNatMin_eq]
    have hmul : (q + 1) * (s' + 1 + 1) = (q + 1) * (s' + 1) + (q + 1) := by ring
    have ha1 := cAVal_le_one q strat (s' + 1)
    have ha2 := cAVal_le_one q strat (s' + 1 + 1)
    omega

theorem cPFan_mono {q : ℕ} (hq1 : 1 ≤ q) (strat cap s : ℕ) :
    cPFan q strat cap s ≤ cPFan q strat cap (s + 1) := by
  cases s with
  | zero => simp [cPFan_zero]
  | succ s' =>
    unfold cPFan
    simp only [gbeq_eq_decide, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      gcNatMin_eq]
    have hmul : (q + 1) * (s' + 1 + 1) = (q + 1) * (s' + 1) + (q + 1) := by ring
    have ha1 := cAVal_le_one q strat (s' + 1)
    have ha2 := cAVal_le_one q strat (s' + 1 + 1)
    omega

theorem cPVal_mono {q : ℕ} (hq1 : 1 ≤ q) (strat cap : ℕ) (isFan : Bool) (s : ℕ) :
    cPVal q strat cap isFan s ≤ cPVal q strat cap isFan (s + 1) := by
  cases isFan
  · exact cPReg_mono hq1 strat cap s
  · exact cPFan_mono hq1 strat cap s

theorem cPReg_anti_cap {q strat cap1 cap2 : ℕ} (hcap : cap1 ≤ cap2) (s : ℕ) :
    cPReg q strat cap2 s ≤ cPReg q strat cap1 s := by
  cases s with
  | zero => simp [cPReg_zero]
  | succ s' =>
    unfold cPReg
    simp only [gbeq_eq_decide, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      gcNatMax_eq, gcNatMin_eq]
    omega

theorem cPFan_anti_cap {q strat cap1 cap2 : ℕ} (hcap : cap1 ≤ cap2) (s : ℕ) :
    cPFan q strat cap2 s ≤ cPFan q strat cap1 s := by
  cases s with
  | zero => simp [cPFan_zero]
  | succ s' =>
    unfold cPFan
    simp only [gbeq_eq_decide, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      gcNatMin_eq]
    omega

theorem cPVal_anti_cap {q strat cap1 cap2 : ℕ} (hcap : cap1 ≤ cap2) (isFan : Bool) (s : ℕ) :
    cPVal q strat cap2 isFan s ≤ cPVal q strat cap1 isFan s := by
  cases isFan
  · exact cPReg_anti_cap hcap s
  · exact cPFan_anti_cap hcap s

theorem cPFan_one_eq {q strat cap : ℕ} (hq4 : 4 ≤ q) :
    cPFan q strat cap 1 = q + 1 := by
  unfold cPFan cAVal
  simp only [gbeq_eq_decide, gble_eq_decide, gcNatMin_eq]
  have h1 : ¬ q / 2 + 1 ≤ 1 := by omega
  have h2 : ¬ q / 2 ≤ 1 := by omega
  simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.sub_self,
    Nat.add_zero, Nat.zero_div, Nat.zero_min, Nat.sub_zero]
  split_ifs <;> omega

theorem cPMin_zero (q ck : ℕ) : cPMin q ck 0 = 0 := rfl

theorem cPMin_pos (q ck j : ℕ) (hj : 1 ≤ j) :
    cPMin q ck j = (q + 1) * j - min ck (j / 2) := by
  unfold cPMin
  simp only [gbeq_eq_decide, show j ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
    gcNatMin_eq]

theorem cPMin_mono (q ck j : ℕ) : cPMin q ck j ≤ cPMin q ck (j + 1) := by
  cases j with
  | zero => simp [cPMin_zero]
  | succ j' =>
    rw [cPMin_pos q ck (j' + 1) (by omega), cPMin_pos q ck (j' + 2) (by omega)]
    have hmul : (q + 1) * (j' + 2) = (q + 1) * (j' + 1) + (q + 1) := by ring
    omega

theorem cPMin_le_p0 (q ck j : ℕ) : cPMin q ck j ≤ (q + 1) * j := by
  cases j with
  | zero => simp [cPMin_zero]
  | succ j' => rw [cPMin_pos q ck (j' + 1) (by omega)]; exact Nat.sub_le _ _

theorem cPMin_ge_one {q ck k : ℕ} (hq1 : 1 ≤ q) (hk1 : 1 ≤ k) : 1 ≤ cPMin q ck k := by
  rw [cPMin_pos q ck k hk1]
  have h1 : 2 * k ≤ (q + 1) * k := Nat.mul_le_mul_right k (by omega)
  omega

theorem sum_Icc_cDPMin (q ck : ℕ) :
    ∀ k, ∑ j ∈ Icc 1 k, cDPMin q ck j = cPMin q ck k
  | 0 => by simp [cPMin_zero]
  | k + 1 => by
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), sum_Icc_cDPMin q ck k]
    unfold cDPMin
    rw [Nat.add_sub_cancel]
    have hle := cPMin_mono q ck k
    omega

/-! ### 1C. Two-Cap / Three-Cap `NestedSuperRelV` Definitions & Pointwise Soundness -/

/-- Two-cap raw DP reach lower bound (`P0` up to depth `t`, `P1` at depth `t + 1`).
Reduces definitionally to `dpRawSharp q d R nMinusH P t` when `P0 = P1 = P`. -/
def dpRawTwoCap (q d R nMinusH : ℕ) (P0 P1 : ℕ → ℕ) (t : ℕ) : ℕ :=
  if R ≤ t then P0 R
  else
    let Mp := if 1 ≤ t then P0 (t - 1) else 0
    let Mc := P0 t
    let Mc1 := max (Mc + dpStep q d Mp Mc false) (max Mc (P1 (t + 1) - nMinusH))
    dpIter q d (R - (t + 1)) Mc Mc1 false

/-- Monotone envelope of `dpRawTwoCap` over prefix depths `0..t`. -/
def dpMonoTwoCap (q d R nMinusH : ℕ) (P0 P1 : ℕ → ℕ) : ℕ → ℕ
  | 0 => dpRawTwoCap q d R nMinusH P0 P1 0
  | t + 1 => max (dpMonoTwoCap q d R nMinusH P0 P1 t) (dpRawTwoCap q d R nMinusH P0 P1 (t + 1))

theorem dpRawTwoCap_same (q d R nMinusH : ℕ) (P : ℕ → ℕ) (t : ℕ) :
    dpRawTwoCap q d R nMinusH P P t = dpRawSharp q d R nMinusH P t := rfl

theorem dpMonoTwoCap_same (q d R nMinusH : ℕ) (P : ℕ → ℕ) :
    ∀ t, dpMonoTwoCap q d R nMinusH P P t = dpMonoSharp q d R nMinusH P t
  | 0 => rfl
  | t + 1 => by unfold dpMonoTwoCap dpMonoSharp; rw [dpMonoTwoCap_same q d R nMinusH P t]; rfl

theorem dpMonoTwoCap_mono_t (q d R nMinusH : ℕ) (P0 P1 : ℕ → ℕ) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → dpMonoTwoCap q d R nMinusH P0 P1 t₁ ≤ dpMonoTwoCap q d R nMinusH P0 P1 t₂ := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

private theorem max_max_sub_eq (a b c : ℕ) : max a (max a b - c) = max a (b - c) := by
  omega

theorem dpRawTwoCap_sound {F : CH.Digraph} {U : Finset ℕ} {z q d R nMinusH t : ℕ}
    {P0 P1 : ℕ → ℕ}
    (free : QFree F U q) (hz : z ∈ U) (deg : ∀ x ∈ U, d ≤ (outN F U x).card)
    (hP0_mono : ∀ s, P0 s ≤ P0 (s + 1)) (hP1_mono : ∀ s, P1 s ≤ P1 (s + 1))
    (pref : ∀ s ≤ min t R, P0 s ≤ (puncture F U z s).card)
    (jump : t + 1 ≤ R → P1 (t + 1) - nMinusH ≤ (puncture F U z (t + 1)).card)
    (d2 : 2 ≤ d) (dq : d ≤ q) (Rq : R ≤ q) :
    dpRawTwoCap q d R nMinusH P0 P1 t ≤ (puncture F U z R).card := by
  let Q : ℕ → ℕ := fun r => if r ≤ t then P0 r else max (P0 t) (P1 r)
  have hQ_mono : ∀ s, Q s ≤ Q (s + 1) := by
    intro s
    dsimp only [Q]
    by_cases h1 : s + 1 ≤ t
    · rw [ite_eq_left (by omega), ite_eq_left h1]; exact hP0_mono s
    · by_cases h2 : s ≤ t
      · have hst : s = t := by omega
        subst hst; rw [ite_eq_left le_rfl, ite_eq_right (by omega)]; exact le_max_left _ _
      · rw [ite_eq_right h2, ite_eq_right h1]; exact max_le_max le_rfl (hP1_mono s)
  have hQ_pref : ∀ s ≤ min t R, Q s ≤ (puncture F U z s).card := fun s hs => by
    dsimp only [Q]; rw [ite_eq_left (by omega)]; exact pref s hs
  have hQ_jump : t + 1 ≤ R → Q (t + 1) - nMinusH ≤ (puncture F U z (t + 1)).card := fun hR => by
    dsimp only [Q]; rw [ite_eq_right (by omega)]
    have h1 : P0 t ≤ (puncture F U z (t + 1)).card :=
      (pref t (by omega)).trans (card_le_card (puncture_mono (Nat.le_succ t)))
    have h2 := jump hR
    by_cases hcmp : P0 t ≤ P1 (t + 1)
    · rw [max_eq_right hcmp]; exact h2
    · rw [max_eq_left (by omega)]; omega
  have heq : dpRawSharp q d R nMinusH Q t = dpRawTwoCap q d R nMinusH P0 P1 t := by
    unfold dpRawSharp dpRawTwoCap
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt, ite_eq_left hRt]; dsimp only [Q]; rw [ite_eq_left hRt]
    · rw [ite_eq_right hRt, ite_eq_right hRt]
      have hQt : Q t = P0 t := by dsimp only [Q]; rw [ite_eq_left le_rfl]
      have hQprev : (if 1 ≤ t then Q (t - 1) else 0) = (if 1 ≤ t then P0 (t - 1) else 0) := by
        split_ifs with ht1
        · dsimp only [Q]; rw [ite_eq_left (by omega)]
        · rfl
      have hQsucc : Q (t + 1) = max (P0 t) (P1 (t + 1)) := by dsimp only [Q]; rw [ite_eq_right (by omega)]
      dsimp only
      rw [hQprev, hQt, hQsucc, max_max_sub_eq]
  rw [← heq]
  exact dpRawSharp_sound free hz deg hQ_mono hQ_pref hQ_jump d2 dq Rq

theorem dpMonoTwoCap_sound {F : CH.Digraph} {U : Finset ℕ} {z q d R nMinusH t : ℕ}
    {P0 P1 : ℕ → ℕ}
    (free : QFree F U q) (hz : z ∈ U) (deg : ∀ x ∈ U, d ≤ (outN F U x).card)
    (hP0_mono : ∀ s, P0 s ≤ P0 (s + 1)) (hP1_mono : ∀ s, P1 s ≤ P1 (s + 1))
    (hP1_le_P0 : ∀ s, P1 s ≤ P0 s)
    (pref : ∀ s ≤ min t R, P0 s ≤ (puncture F U z s).card)
    (jump : t + 1 ≤ R → P1 (t + 1) - nMinusH ≤ (puncture F U z (t + 1)).card)
    (d2 : 2 ≤ d) (dq : d ≤ q) (Rq : R ≤ q) :
    dpMonoTwoCap q d R nMinusH P0 P1 t ≤ (puncture F U z R).card := by
  induction t with
  | zero => exact dpRawTwoCap_sound free hz deg hP0_mono hP1_mono pref jump d2 dq Rq
  | succ t ih =>
    apply max_le
    · apply ih (fun s hs => pref s (by omega))
      intro fit
      exact ((Nat.sub_le _ _).trans (hP1_le_P0 (t + 1))).trans (pref (t + 1) (by omega))
    · exact dpRawTwoCap_sound free hz deg hP0_mono hP1_mono pref jump d2 dq Rq

/-- Three-cap nested `ell` bound for `z ∈ L j` (`t = k - j`), using `P0` inside `U`, `P1` at `U ∪ N`,
and `P2` at `U ∪ N ∪ T`. Reduces definitionally to `ellNested` when `P0 = P1 = P2`. -/
def ellThreeCap (r k R nCard hW loss : ℕ) (P0 P1 P2 : ℕ → ℕ) (j : ℕ) : ℕ :=
  let t := k - j
  if R ≤ t then P0 R
  else
    let v0 := P0 t
    let v1 := if t + 1 ≤ R then max v0 (P1 (t + 1) - (nCard - hW)) else v0
    if t + 2 ≤ R then max v1 (P2 (t + 2) + loss + 1 - r - (nCard - hW)) else v1

theorem ellThreeCap_same (r k R nCard hW loss : ℕ) (P : ℕ → ℕ) (j : ℕ) :
    ellThreeCap r k R nCard hW loss P P P j = ellNested r k R nCard hW loss P j := rfl

theorem ellThreeCap_antitone_j {r k R nCard hW loss : ℕ} {P0 P1 P2 : ℕ → ℕ}
    (hP0_mono : ∀ s, P0 s ≤ P0 (s + 1)) (hP1_mono : ∀ s, P1 s ≤ P1 (s + 1))
    (hP2_mono : ∀ s, P2 s ≤ P2 (s + 1))
    (hP10 : ∀ s, P1 s ≤ P0 s) (hP21 : ∀ s, P2 s ≤ P1 s)
    (hloss : loss + 1 ≤ r) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    ellThreeCap r k R nCard hW loss P0 P1 P2 j₂ ≤ ellThreeCap r k R nCard hW loss P0 P1 P2 j₁ := by
  have hmono : ∀ (P : ℕ → ℕ), (∀ s, P s ≤ P (s + 1)) → ∀ {a b}, a ≤ b → P a ≤ P b :=
    fun _ hP _ _ hab => monotone_nat_of_le_succ hP hab
  unfold ellThreeCap
  set t₁ := k - j₁
  set t₂ := k - j₂
  have ht : t₂ ≤ t₁ := by dsimp only [t₁, t₂]; omega
  by_cases hR2 : R ≤ t₂
  · rw [ite_eq_left hR2, ite_eq_left (by omega : R ≤ t₁)]
  · rw [ite_eq_right hR2]
    by_cases hR1 : R ≤ t₁
    · rw [ite_eq_left hR1]; dsimp only
      have h0 : P0 t₂ ≤ P0 R := hmono P0 hP0_mono (by omega)
      have h1 : t₂ + 1 ≤ R → P1 (t₂ + 1) - (nCard - hW) ≤ P0 R := fun h => by
        have := (hP10 (t₂ + 1)).trans (hmono P0 hP0_mono h); omega
      have h2 : t₂ + 2 ≤ R → P2 (t₂ + 2) + loss + 1 - r - (nCard - hW) ≤ P0 R := fun h => by
        have := ((hP21 (t₂ + 2)).trans (hP10 (t₂ + 2))).trans (hmono P0 hP0_mono h); omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le h0 (h1 c2)) (h2 c1)
      · exact max_le h0 (h2 c1)
      · exact max_le h0 (h1 c3)
      · exact h0
    · rw [ite_eq_right hR1]; dsimp only
      have h0 : P0 t₂ ≤ P0 t₁ := hmono P0 hP0_mono ht
      have h1 : P1 (t₂ + 1) - (nCard - hW) ≤ P1 (t₁ + 1) - (nCard - hW) :=
        Nat.sub_le_sub_right (hmono P1 hP1_mono (by omega)) _
      have h2 : P2 (t₂ + 2) + loss + 1 - r - (nCard - hW) ≤
          P2 (t₁ + 2) + loss + 1 - r - (nCard - hW) :=
        Nat.sub_le_sub_right (Nat.sub_le_sub_right
          (Nat.add_le_add_right (Nat.add_le_add_right (hmono P2 hP2_mono (by omega)) loss) 1) r) _
      have h21 : t₂ + 2 ≤ t₁ + 1 → P2 (t₂ + 2) + loss + 1 - r - (nCard - hW) ≤ P1 (t₁ + 1) - (nCard - hW) :=
        fun h => by have := (hP21 (t₂ + 2)).trans (hmono P1 hP1_mono h); omega
      split_ifs with c2a c2b c1a c1b c1c c1d <;> omega

/-- Two-cap nested `delta` (exact `nCard - h_d` jump). -/
def deltaNestedTwoCap (q r k R nCard hW loss d : ℕ) (Q0 Q1 : ℕ → ℕ) (j : ℕ) : ℕ :=
  let h_d := max hW (max 1 (nCard + d - r))
  dpMonoTwoCap q d R (nCard - h_d) Q0 Q1 (k - j) - billNested q r loss nCard hW d

def deltaMaxNestedTwoCap (q r k R nCard hW loss : ℕ) (Q0 Q1 : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaNestedTwoCap q r k R nCard hW loss d Q0 Q1 j)) 0

/-- Three-cap / two-cap symmetric nested pair-reach lower bound (`gNestedTwoCap`). -/
def gNestedTwoCap (q r k b nCard hW loss : ℕ) (P0 P1 P2 Q0 Q1 : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  max (ellThreeCap r k (q - b) nCard hW loss P0 P1 P2 j)
      (deltaMaxNestedTwoCap q r k (q - b) nCard hW loss Q0 Q1 ds j) +
  max (ellThreeCap r k b nCard hW loss P0 P1 P2 j)
      (deltaMaxNestedTwoCap q r k b nCard hW loss Q0 Q1 ds j)

/-- Two-cap capped-jump `delta` (`nMinusH = q + 1 - d`, `hW = 0`, `billSharp`). -/
def deltaCapTwoCap (q k R nCard loss d : ℕ) (Q0 Q1 : ℕ → ℕ) (j : ℕ) : ℕ :=
  dpMonoTwoCap q d R (q + 1 - d) Q0 Q1 (k - j) - billSharp q (q + 1) loss nCard d

def deltaMaxCapTwoCap (q k R nCard loss : ℕ) (Q0 Q1 : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaCapTwoCap q k R nCard loss d Q0 Q1 j)) 0

/-- Three-cap / two-cap capped-jump symmetric pair-reach lower bound (`gCapTwoCap`). -/
def gCapTwoCap (q k b nCard loss : ℕ) (P0 P1 P2 Q0 Q1 : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  max (ellThreeCap (q + 1) k (q - b) nCard 0 loss P0 P1 P2 j)
      (deltaMaxCapTwoCap q k (q - b) nCard loss Q0 Q1 ds j) +
  max (ellThreeCap (q + 1) k b nCard 0 loss P0 P1 P2 j)
      (deltaMaxCapTwoCap q k b nCard loss Q0 Q1 ds j)

theorem deltaMaxNestedTwoCap_same (q r k R nCard hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) :
    deltaMaxNestedTwoCap q r k R nCard hW loss P P ds j =
      deltaMaxNested q r k R nCard hW loss P ds j := by
  unfold deltaMaxNestedTwoCap deltaMaxNested
  suffices ∀ (acc : ℕ),
      ds.foldl (fun a d => max a (deltaNestedTwoCap q r k R nCard hW loss d P P j)) acc =
      ds.foldl (fun a d => max a (deltaNested q r k R nCard hW loss d P j)) acc from this 0
  induction ds with
  | nil => intro _; rfl
  | cons d rest ih =>
    intro acc; simp only [List.foldl_cons]
    have hpt : deltaNestedTwoCap q r k R nCard hW loss d P P j =
        deltaNested q r k R nCard hW loss d P j := by
      unfold deltaNestedTwoCap deltaNested; dsimp only; rw [dpMonoTwoCap_same]
    rw [hpt]; exact ih _

theorem gNestedTwoCap_same (q r k b nCard hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) :
    gNestedTwoCap q r k b nCard hW loss P P P P P ds j =
      gNested q r k b nCard hW loss P ds j := by
  unfold gNestedTwoCap gNested
  rw [ellThreeCap_same, ellThreeCap_same, deltaMaxNestedTwoCap_same, deltaMaxNestedTwoCap_same]

theorem deltaMaxNestedTwoCap_antitone_j {q r k R nCard hW loss : ℕ} {Q0 Q1 : ℕ → ℕ} {ds : List ℕ}
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    deltaMaxNestedTwoCap q r k R nCard hW loss Q0 Q1 ds j₂ ≤
      deltaMaxNestedTwoCap q r k R nCard hW loss Q0 Q1 ds j₁ := by
  unfold deltaMaxNestedTwoCap
  suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
      ds.foldl (fun acc d => max acc (deltaNestedTwoCap q r k R nCard hW loss d Q0 Q1 j₂)) a₂ ≤
      ds.foldl (fun acc d => max acc (deltaNestedTwoCap q r k R nCard hW loss d Q0 Q1 j₁)) a₁ from
    this 0 0 le_rfl
  induction ds with
  | nil => intro _ _ ha; exact ha
  | cons d rest ih =>
    intro a₁ a₂ ha
    exact ih _ _ (max_le_max ha (Nat.sub_le_sub_right (dpMonoTwoCap_mono_t _ _ _ _ _ _ (by omega)) _))

theorem gNestedTwoCap_antitone_j {q r k b nCard hW loss : ℕ} {P0 P1 P2 Q0 Q1 : ℕ → ℕ} {ds : List ℕ}
    (hP0 : ∀ s, P0 s ≤ P0 (s + 1)) (hP1 : ∀ s, P1 s ≤ P1 (s + 1)) (hP2 : ∀ s, P2 s ≤ P2 (s + 1))
    (hP10 : ∀ s, P1 s ≤ P0 s) (hP21 : ∀ s, P2 s ≤ P1 s)
    (hloss : loss + 1 ≤ r) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gNestedTwoCap q r k b nCard hW loss P0 P1 P2 Q0 Q1 ds j₂ ≤
      gNestedTwoCap q r k b nCard hW loss P0 P1 P2 Q0 Q1 ds j₁ := by
  unfold gNestedTwoCap
  exact Nat.add_le_add
    (max_le_max (ellThreeCap_antitone_j hP0 hP1 hP2 hP10 hP21 hloss hle) (deltaMaxNestedTwoCap_antitone_j hle))
    (max_le_max (ellThreeCap_antitone_j hP0 hP1 hP2 hP10 hP21 hloss hle) (deltaMaxNestedTwoCap_antitone_j hle))

theorem deltaMaxCapTwoCap_antitone_j {q k R nCard loss : ℕ} {Q0 Q1 : ℕ → ℕ} {ds : List ℕ}
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    deltaMaxCapTwoCap q k R nCard loss Q0 Q1 ds j₂ ≤
      deltaMaxCapTwoCap q k R nCard loss Q0 Q1 ds j₁ := by
  unfold deltaMaxCapTwoCap
  suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
      ds.foldl (fun acc d => max acc (deltaCapTwoCap q k R nCard loss d Q0 Q1 j₂)) a₂ ≤
      ds.foldl (fun acc d => max acc (deltaCapTwoCap q k R nCard loss d Q0 Q1 j₁)) a₁ from
    this 0 0 le_rfl
  induction ds with
  | nil => intro _ _ ha; exact ha
  | cons d rest ih =>
    intro a₁ a₂ ha
    exact ih _ _ (max_le_max ha (Nat.sub_le_sub_right (dpMonoTwoCap_mono_t _ _ _ _ _ _ (by omega)) _))

theorem gCapTwoCap_antitone_j {q k b nCard loss : ℕ} {P0 P1 P2 Q0 Q1 : ℕ → ℕ} {ds : List ℕ}
    (hP0 : ∀ s, P0 s ≤ P0 (s + 1)) (hP1 : ∀ s, P1 s ≤ P1 (s + 1)) (hP2 : ∀ s, P2 s ≤ P2 (s + 1))
    (hP10 : ∀ s, P1 s ≤ P0 s) (hP21 : ∀ s, P2 s ≤ P1 s)
    (hloss : loss + 1 ≤ q + 1) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gCapTwoCap q k b nCard loss P0 P1 P2 Q0 Q1 ds j₂ ≤
      gCapTwoCap q k b nCard loss P0 P1 P2 Q0 Q1 ds j₁ := by
  unfold gCapTwoCap
  exact Nat.add_le_add
    (max_le_max (ellThreeCap_antitone_j hP0 hP1 hP2 hP10 hP21 hloss hle) (deltaMaxCapTwoCap_antitone_j hle))
    (max_le_max (ellThreeCap_antitone_j hP0 hP1 hP2 hP10 hP21 hloss hle) (deltaMaxCapTwoCap_antitone_j hle))

theorem ellThreeCap_mono_loss {r k R nCard hW loss1 loss2 : ℕ} {P0 P1 P2 : ℕ → ℕ} {j : ℕ}
    (hloss : loss1 ≤ loss2) :
    ellThreeCap r k R nCard hW loss1 P0 P1 P2 j ≤ ellThreeCap r k R nCard hW loss2 P0 P1 P2 j := by
  unfold ellThreeCap; dsimp only; split_ifs <;> omega

theorem billSharp_anti_loss {q r loss1 loss2 nCard d : ℕ} (hq1 : 1 ≤ q) (hd2 : 2 ≤ d) (hloss : loss1 ≤ loss2) :
    billSharp q r loss2 nCard d ≤ billSharp q r loss1 nCard d := by
  unfold billSharp; dsimp only
  set h := max 1 (nCard + d - r)
  have hh1 : 1 ≤ h := le_max_left 1 _
  have hm : h * (d - (loss2 + 1)) ≤ h * (d - (loss1 + 1)) := Nat.mul_le_mul_left h (by omega)
  by_cases h1 : loss1 = 0 ∧ nCard = q + 1
  · rw [ite_eq_left h1]
    by_cases h2 : loss2 = 0 ∧ nCard = q + 1
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]
      have hpeel1 : peelSharp q nCard h ≤ 1 := by
        rw [h1.2]
        have hp1 := peelSharp_le_peelCap q (q + 1) h
        have hp2 := peelCap_le_of_le_two_q (q := q) (M := q + 1) (by omega)
        omega
      have hstep : h * (d - (loss2 + 1)) + h ≤ h * (d - (loss1 + 1)) := by
        calc h * (d - (loss2 + 1)) + h = h * ((d - (loss2 + 1)) + 1) := by ring
          _ ≤ h * (d - (loss1 + 1)) := Nat.mul_le_mul_left h (by omega)
      omega
  · have h2 : ¬ (loss2 = 0 ∧ nCard = q + 1) := fun h => h1 ⟨by omega, h.2⟩
    rw [ite_eq_right h1, ite_eq_right h2]; omega

theorem gCapTwoCap_mono_loss {q k b nCard loss1 loss2 : ℕ} {P0 P1 P2 Q0 Q1 : ℕ → ℕ} {ds : List ℕ} {j : ℕ}
    (hq1 : 1 ≤ q) (hds : ∀ d ∈ ds, 2 ≤ d) (hloss : loss1 ≤ loss2) :
    gCapTwoCap q k b nCard loss1 P0 P1 P2 Q0 Q1 ds j ≤
      gCapTwoCap q k b nCard loss2 P0 P1 P2 Q0 Q1 ds j := by
  have hdel : ∀ R, deltaMaxCapTwoCap q k R nCard loss1 Q0 Q1 ds j ≤
      deltaMaxCapTwoCap q k R nCard loss2 Q0 Q1 ds j := by
    intro R; unfold deltaMaxCapTwoCap
    suffices ∀ (l : List ℕ), (∀ d ∈ l, 2 ≤ d) → ∀ (a₁ a₂ : ℕ), a₁ ≤ a₂ →
        l.foldl (fun acc d => max acc (deltaCapTwoCap q k R nCard loss1 d Q0 Q1 j)) a₁ ≤
        l.foldl (fun acc d => max acc (deltaCapTwoCap q k R nCard loss2 d Q0 Q1 j)) a₂ from
      this ds hds 0 0 le_rfl
    intro l
    induction l with
    | nil => intro _ _ _ ha; exact ha
    | cons d rest ih =>
      intro hl a₁ a₂ ha
      exact ih (fun x hx => hl x (by simp [hx])) _ _
        (max_le_max ha (Nat.sub_le_sub_left (billSharp_anti_loss hq1 (hl d (by simp)) hloss) _))
  unfold gCapTwoCap
  exact Nat.add_le_add
    (max_le_max (ellThreeCap_mono_loss hloss) (hdel (q - b)))
    (max_le_max (ellThreeCap_mono_loss hloss) (hdel b))

private theorem walk_in_layers_gcs {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      have ⟨hx, hw⟩ := walk_in_layers_gcs stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_gcs {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      exact .step hvU hvy (walk_into_US_gcs stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_gcs {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_gcs he harc w)

private theorem proj_walk_gcs {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_gcs hp harc w)

private theorem foldl_max_le_gcs {α : Type} {f : α → ℕ} {B : ℕ} :
    ∀ (l : List α) (acc : ℕ), acc ≤ B → (∀ x ∈ l, f x ≤ B) →
      l.foldl (fun a x => max a (f x)) acc ≤ B
  | [], _, hacc, _ => hacc
  | x :: rest, acc, hacc, hall =>
    foldl_max_le_gcs rest (max acc (f x)) (max_le hacc (hall x List.mem_cons_self))
      (fun y hy => hall y (List.mem_cons_of_mem x hy))

set_option maxHeartbeats 800000 in
/-- **Unified Three-Cap / Two-Cap Pointwise `NestedSuperRelV` Sum Theorem (`r = q + 1`, `2 ≤ q`):**
Handles BOTH exact jump (`useCap = false`: `nCard - h_d`, `gNestedTwoCap`, arbitrary `hW`)
AND capped jump (`useCap = true`: `q + 1 - d`, `hW = 0`, `gCapTwoCap`), with arbitrary per-vertex
floors `(P0z, P1z, P2z)` for `ellThreeCap` and `(Q0z, Q1z)` for `dpMonoTwoCap`! -/
theorem closed_layer_nested_twoCap_pointwise_with_cap {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b hW loss : ℕ} {useCap : Bool}
    {P0z P1z P2z Q0z Q1z : ℕ → ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hQ0_mono : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Q0z z s ≤ Q0z z (s + 1))
    (hQ1_mono : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Q1z z s ≤ Q1z z (s + 1))
    (hQ10 : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Q1z z s ≤ Q0z z s)
    (hP0_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ s, s ≤ k - j → P0z z s ≤ (puncture D V z s).card)
    (hP1_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, P1z z (k - j + 1) ≤ (puncture D V z (k - j + 1)).card)
    (hP2_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, P2z z (k - j + 2) ≤ (puncture D V z (k - j + 2)).card)
    (hQ0_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ s, s ≤ k - j → Q0z z s ≤ (puncture D V z s).card)
    (hQ1_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, Q1z z (k - j + 1) ≤ (puncture D V z (k - j + 1)).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hhW : hW ≤ (L (k + 1)).card)
    (hcap0 : useCap = true → hW = 0)
    (hvalid : hW = 0 ∨ (L (k + 1)).card ≤ q + 1 ∨ ((L (k + 1)).card = q + 2 ∧ 2 ≤ hW))
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    let U := (Icc 1 k).biUnion L
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j,
        if useCap then gCapTwoCap q k b (L (k + 1)).card loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j
        else gNestedTwoCap q (q + 1) k b (L (k + 1)).card hW loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j) +
      hW * sNested q (q + 1) b (L (k + 1)).card hW loss ds ≤
        (U.card + hW) * (U.card + hW - 1)) ∧
    (∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (if useCap then gCapTwoCap q k b (L (k + 1)).card loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j
       else gNestedTwoCap q (q + 1) k b (L (k + 1)).card hW loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j) ≤
        2 * (U.card + hW - 1)) := by
  classical
  intro U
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
  obtain ⟨S₀, hS₀sub, hS₀card, hExt⟩ :=
    peelNested_exists (U := U) (N := N) (T := T) (loss := loss) (hW := hW)
      free hq2 hNV hTV hUN hNT hclosedU hclosedN
      (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
      noPairFan nq hhW hvalid short hsafe_or
  let W := U ∪ S₀
  have hdisj_US₀ : Disjoint U S₀ := hUN.mono_right hS₀sub
  have hWcard : W.card = U.card + hW := by rw [card_union_of_disjoint hdisj_US₀, hS₀card]
  have hNS₀_card : (N \ S₀).card = N.card - hW := by
    have := card_sdiff_add_card_eq_card hS₀sub; omega
  have houtW_ell : ∀ R, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellThreeCap (q + 1) k R N.card hW loss (P0z z) (P1z z) (P2z z) j ≤
        (W.filter (fun x => RelV D V R z x)).card := by
    intro R j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ W.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨_, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_gcs stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨mem_union_left _ hxU, hne, m, by omega, hw⟩
    unfold ellThreeCap; dsimp only [t]
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]
      exact (hP0_low j hj z hz R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P0z z t ≤ (W.filter (fun x => RelV D V R z x)).card :=
        (hP0_low j hj z hz t le_rfl).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P1z z (t + 1) - (N.card - hW) ≤ (W.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ (N \ S₀) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNS⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_gcs stepL m j z x hj1 (by omega) hz_in hw).1
          have hxW : x ∈ W := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              have hxN : x ∈ N := show x ∈ L (k + 1) from haeq ▸ hxa
              by_cases hxS : x ∈ S₀
              · exact mem_union_right _ hxS
              · exact (hxNS (Finset.mem_sdiff.mpr ⟨hxN, hxS⟩)).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxW, hne, m, by omega, hw⟩
        have hc1 := hP1_low j hj z hz
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S₀)
        have hc3 := card_le_card hsub; dsimp only [t] at hc2 hc3 ⊢; omega
      have hv2 : t + 2 ≤ R → P2z z (t + 2) + loss + 1 - (q + 1) - (N.card - hW) ≤
          (W.filter (fun x => RelV D V R z x)).card := by
        intro h2
        have hsub : puncture D V z (t + 2) \ ((N \ S₀) ∪ T) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_gcs stepL m j z x hj1 (by omega) hz_in hw).1
          have hxW : x ∈ W := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
            · by_cases hak1 : a = k + 1
              · have hxN : x ∈ N := show x ∈ L (k + 1) from hak1 ▸ hxa
                by_cases hxS : x ∈ S₀
                · exact mem_union_right _ hxS
                · exact (hxNT (mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxN, hxS⟩))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxW, hne, m, by omega, hw⟩
        have hc1 := hP2_low j hj z hz
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := (N \ S₀) ∪ T)
        have hc3 := card_union_le (N \ S₀) T
        have hc4 := card_le_card hsub; dsimp only [T, t] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  have houtW_delta : ∀ R, R < q → ∀ d ∈ ds,
      (∀ j ∈ Icc 1 k, ∀ z ∈ L j,
        (if useCap then deltaCapTwoCap q k R N.card loss d (Q0z z) (Q1z z) j
         else deltaNestedTwoCap q (q + 1) k R N.card hW loss d (Q0z z) (Q1z z) j) ≤
          (W.filter (fun x => RelV D V R z x)).card) ∧
      (∀ w ∈ S₀,
        dpIter q d R 0 0 false - billNested q (q + 1) loss N.card hW d ≤
          (W.filter (fun x => RelV D V R w x)).card) := by
    intro R hRq d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    set h_d := max hW (max 1 (N.card + d - (q + 1)))
    have hhd_le : h_d ≤ N.card := by dsimp only [h_d, N]; omega
    obtain ⟨S, sn, hS₀S, sc, hpos, hcost⟩ := hExt d (by omega) hhd_le
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    have hWsubUS : W ⊆ U ∪ S := union_subset subset_union_left (hS₀S.trans subset_union_right)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ W.card + billNested q (q + 1) loss N.card hW d := by
      dsimp only [W] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card = N.card - h_d := by
      have := card_sdiff_add_card_eq_card sn; omega
    have hproj_W : ∀ z ∈ W, (puncture F Uc (eMap z) R).card - billNested q (q + 1) loss N.card hW d ≤
        (W.filter (fun x => RelV D V R z x)).card := by
      intro z hzW
      have hez : eMap z ∈ Uc := heMem z (hWsubUS hzW)
      let A := W.filter (fun x => RelV D V R z x)
      have hsub_Uc : puncture F Uc (eMap z) R ⊆ A.image eMap ∪ (Uc \ W.image eMap) := by
        intro w hw
        have hwUc : w ∈ Uc := puncture_sub hez hw
        by_cases hwW : w ∈ W.image eMap
        · obtain ⟨x, hxW, rfl⟩ := mem_image.mp hwW
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hw)
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hmR⟩ := mem_Icc.mp hm
          have hwkD := proj_walk_gcs hpV hFarc (bfs_depth m (eMap x) hwm)
          rw [hpe z, hpe x] at hwkD
          exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxW, hne, m, hmR, hwkD⟩, rfl⟩)
        · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwUc, hwW⟩)
      have heW_sub : W.image eMap ⊆ Uc := fun w hw => by
        obtain ⟨x, hxW, rfl⟩ := mem_image.mp hw; exact heMem x (hWsubUS hxW)
      have hc_part := card_sdiff_add_card_eq_card heW_sub
      rw [card_image_of_injective _ heInj] at hc_part
      have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
      rw [card_image_of_injective _ heInj] at hc_sub
      dsimp only [A] at hc_sub ⊢; omega
    constructor
    · intro j hj z hz
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
      have hzW : z ∈ W := mem_union_left _ hzU
      have hez : eMap z ∈ Uc := heMem z (hWsubUS hzW)
      have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
      set t := k - j
      have hpref : ∀ s ≤ min t R, Q0z z s ≤ (puncture F Uc (eMap z) s).card := by
        intro s hs
        have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have ⟨hw_in, hwkU⟩ := walk_in_layers_gcs stepL m j z w hj1 (by omega) hz_in hwk
          have hwkUS : Walk D (U ∪ S) z w m :=
            (hwkU (by omega)).mono fun u hu => by
              obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
              exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
                by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
          have hwF := lift_walk_gcs heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
          have hwU : w ∈ U := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
          have hball : eMap w ∈ ball F Uc (eMap z) s :=
            mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), m, hms, hwF⟩
          rw [ball_eq_insert_puncture hez s, mem_insert] at hball
          exact hball.resolve_left hne
        have hc := card_le_card hsub; rw [card_image_of_injective _ heInj] at hc
        exact (hQ0_low j hj z hz s (by omega)).trans hc
      have hjump_exact : t + 1 ≤ R → Q1z z (t + 1) - (N.card - h_d) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
        intro _
        have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
          obtain ⟨_, hmt⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have hw_in := (walk_in_layers_gcs stepL m j z w hj1 (by omega) hz_in hwk).1
          have hwUS : w ∈ U ∪ S := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            by_cases hck : c ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
            · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
              have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
              by_cases hwS : w ∈ S
              · exact mem_union_right _ hwS
              · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
          have hwkUS := walk_into_US_gcs stepL hj1 (by omega) hz_in hwUS hwk
          have hwF := lift_walk_gcs heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
          have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
          rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
          exact hball.resolve_left hne
        have hc1 := hQ1_low j hj z hz
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
        have hc3 := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc3; dsimp only [t] at hc2 hc3 ⊢; omega
      have hpr := hproj_W z hzW
      cases useCap with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hdp := dpMonoTwoCap_sound hFfree hez hFdeg (hQ0_mono z hzU) (hQ1_mono z hzU) (hQ10 z hzU)
          hpref hjump_exact hd2 hdq (by omega)
        unfold deltaNestedTwoCap; dsimp only [h_d, t] at hdp ⊢; omega
      | true =>
        simp only [↓reduceIte]
        have hhW0 : hW = 0 := hcap0 rfl
        have hjump_cap : t + 1 ≤ R → Q1z z (t + 1) - (q + 1 - d) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
          intro hR
          have h1 := hjump_exact hR
          have hnm : N.card - h_d ≤ q + 1 - d := by dsimp only [h_d]; omega
          omega
        have hdp := dpMonoTwoCap_sound hFfree hez hFdeg (hQ0_mono z hzU) (hQ1_mono z hzU) (hQ10 z hzU)
          hpref hjump_cap hd2 hdq (by omega)
        have hbeq : billNested q (q + 1) loss N.card hW d = billSharp q (q + 1) loss N.card d := by
          rw [hhW0, gbillNested_zero_eq_billSharp]
        rw [hbeq] at hpr
        unfold deltaCapTwoCap; dsimp only [t] at hdp ⊢; omega
    · intro w hwS₀
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      have hdp := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq R 0 0 0 (by omega)
        (fun _ => by simp [puncture_zero]) (by simp [puncture_zero]) le_rfl
      rw [Nat.zero_add] at hdp
      exact (Nat.sub_le_sub_right hdp _).trans (hproj_W w hwW)
  set a := q - b
  have haq : a < q := by dsimp only [a]; omega
  have hpt_pair : ∀ z ∈ W,
      (W.filter (fun y => RelV D V b y z)).card + (W.filter (fun x => RelV D V a z x)).card + 1 ≤ W.card := by
    intro z hzW
    let inB := W.filter (fun y => RelV D V b y z)
    let outA := W.filter (fun x => RelV D V a z x)
    have hdisj : Disjoint inB outA := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨h1ne, m1, hm1b, wk1⟩ := (mem_filter.mp h1).2
      obtain ⟨h2ne, m2, hm2a, wk2⟩ := (mem_filter.mp h2).2
      have hm1 : 1 ≤ m1 := by cases wk1 with | refl => exact (h1ne rfl).elim | step _ _ _ => omega
      have hm2 : 1 ≤ m2 := by cases wk2 with | refl => exact (h2ne rfl).elim | step _ _ _ => omega
      exact free w (m1 + m2) (by omega) (by dsimp only [a] at hm2a; omega) (wk1.append wk2)
    have hnotin1 : z ∉ inB := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outA := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inB ∪ outA) ⊆ W :=
      insert_subset hzW (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj] at hc
    dsimp only [inB, outA] at hc; omega
  have hsum_in_out : ∑ z ∈ W, (W.filter (fun y => RelV D V b y z)).card =
      ∑ z ∈ W, (W.filter (fun x => RelV D V b z x)).card := by
    simp_rw [card_filter]; exact sum_comm
  have hsum_upper : ∑ z ∈ W, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) ≤ W.card * (W.card - 1) := by
    have h1 : ∑ z ∈ W, ((W.filter (fun y => RelV D V b y z)).card +
          (W.filter (fun x => RelV D V a z x)).card + 1) ≤ ∑ _z ∈ W, W.card :=
      sum_le_sum fun z hz => hpt_pair z hz
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul,
        sum_add_distrib, hsum_in_out] at h1
    rw [sum_add_distrib]
    have hmul : W.card * W.card = W.card * (W.card - 1) + W.card := by
      rcases Nat.eq_zero_or_pos W.card with h0 | hpos
      · simp [h0]
      · conv_lhs => rw [show W.card = (W.card - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_add_cancel hpos]
    omega
  have hdisjU : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hpt_U : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (if useCap then gCapTwoCap q k b N.card loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j
       else gNestedTwoCap q (q + 1) k b N.card hW loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j) ≤
      (W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card := by
    intro j hj z hz
    have ha_ell := houtW_ell a j hj z hz
    have hb_ell := houtW_ell b j hj z hz
    cases useCap with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold gNestedTwoCap
      have ha_del : deltaMaxNestedTwoCap q (q + 1) k a N.card hW loss (Q0z z) (Q1z z) ds j ≤
          (W.filter (fun x => RelV D V a z x)).card :=
        foldl_max_le_gcs ds 0 (Nat.zero_le _) fun d hd => by
          have h := (houtW_delta a haq d hd).1 j hj z hz
          simpa only [Bool.false_eq_true, ↓reduceIte] using h
      have hb_del : deltaMaxNestedTwoCap q (q + 1) k b N.card hW loss (Q0z z) (Q1z z) ds j ≤
          (W.filter (fun x => RelV D V b z x)).card :=
        foldl_max_le_gcs ds 0 (Nat.zero_le _) fun d hd => by
          have h := (houtW_delta b hbq d hd).1 j hj z hz
          simpa only [Bool.false_eq_true, ↓reduceIte] using h
      dsimp only [a] at ha_ell ha_del
      exact Nat.add_le_add (max_le ha_ell ha_del) (max_le hb_ell hb_del)
    | true =>
      simp only [↓reduceIte]
      have hhW0 : hW = 0 := hcap0 rfl
      rw [hhW0] at ha_ell hb_ell
      unfold gCapTwoCap
      have ha_del : deltaMaxCapTwoCap q k a N.card loss (Q0z z) (Q1z z) ds j ≤
          (W.filter (fun x => RelV D V a z x)).card :=
        foldl_max_le_gcs ds 0 (Nat.zero_le _) fun d hd => by
          have h := (houtW_delta a haq d hd).1 j hj z hz
          simpa only [↓reduceIte] using h
      have hb_del : deltaMaxCapTwoCap q k b N.card loss (Q0z z) (Q1z z) ds j ≤
          (W.filter (fun x => RelV D V b z x)).card :=
        foldl_max_le_gcs ds 0 (Nat.zero_le _) fun d hd => by
          have h := (houtW_delta b hbq d hd).1 j hj z hz
          simpa only [↓reduceIte] using h
      dsimp only [a] at ha_ell ha_del
      exact Nat.add_le_add (max_le ha_ell ha_del) (max_le hb_ell hb_del)
  have hU_lower : ∑ j ∈ Icc 1 k, ∑ z ∈ L j,
        (if useCap then gCapTwoCap q k b N.card loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j
         else gNestedTwoCap q (q + 1) k b N.card hW loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j) ≤
      ∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) := by
    change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
    rw [sum_biUnion hdisjU]
    exact sum_le_sum fun j hj => sum_le_sum fun z hz => hpt_U j hj z hz
  have hS₀_lower : hW * sNested q (q + 1) b N.card hW loss ds ≤
      ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card) := by
    calc hW * sNested q (q + 1) b N.card hW loss ds
        = ∑ _w ∈ S₀, sNested q (q + 1) b N.card hW loss ds := by rw [sum_const, smul_eq_mul, hS₀card]
      _ ≤ ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
            (W.filter (fun x => RelV D V b w x)).card) :=
          sum_le_sum fun w hw => by
            unfold sNested
            have ha_s := sReachNested_le_of_all fun d hd => (houtW_delta a haq d hd).2 w hw
            have hb_s := sReachNested_le_of_all fun d hd => (houtW_delta b hbq d hd).2 w hw
            dsimp only [a] at ha_s
            exact Nat.add_le_add ha_s hb_s
  have hsum_split : ∑ z ∈ W, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) =
      (∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card)) +
      (∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card)) :=
    sum_union hdisj_US₀
  refine ⟨?_, ?_⟩
  · rw [← hWcard]
    exact (Nat.add_le_add hU_lower hS₀_lower).trans (hsum_split ▸ hsum_upper)
  · intro j hj z hz
    have hzW : z ∈ W := mem_union_left _ (mem_biUnion.mpr ⟨j, hj, hz⟩)
    have hfilt_le : ∀ R, (W.filter (fun x => RelV D V R z x)).card ≤ U.card + hW - 1 := fun R => by
      have hsub : W.filter (fun x => RelV D V R z x) ⊆ W.erase z := fun x hx =>
        mem_erase.mpr ⟨fun hxz => relV_irrefl (hxz ▸ (mem_filter.mp hx).2), (mem_filter.mp hx).1⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hzW, hWcard] at hc
      exact hc
    exact (hpt_U j hj z hz).trans (by have := hfilt_le a; have := hfilt_le b; omega)

/-- Projection of `closed_layer_nested_twoCap_pointwise_with_cap` onto its double-counting sum bound. -/
theorem closed_layer_nested_twoCap_pointwise {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b hW loss : ℕ} {useCap : Bool}
    {P0z P1z P2z Q0z Q1z : ℕ → ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hQ0_mono : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Q0z z s ≤ Q0z z (s + 1))
    (hQ1_mono : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Q1z z s ≤ Q1z z (s + 1))
    (hQ10 : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Q1z z s ≤ Q0z z s)
    (hP0_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ s, s ≤ k - j → P0z z s ≤ (puncture D V z s).card)
    (hP1_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, P1z z (k - j + 1) ≤ (puncture D V z (k - j + 1)).card)
    (hP2_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, P2z z (k - j + 2) ≤ (puncture D V z (k - j + 2)).card)
    (hQ0_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ s, s ≤ k - j → Q0z z s ≤ (puncture D V z s).card)
    (hQ1_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, Q1z z (k - j + 1) ≤ (puncture D V z (k - j + 1)).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hhW : hW ≤ (L (k + 1)).card)
    (hcap0 : useCap = true → hW = 0)
    (hvalid : hW = 0 ∨ (L (k + 1)).card ≤ q + 1 ∨ ((L (k + 1)).card = q + 2 ∧ 2 ≤ hW))
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    (∑ j ∈ Icc 1 k, ∑ z ∈ L j,
      if useCap then gCapTwoCap q k b (L (k + 1)).card loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j
      else gNestedTwoCap q (q + 1) k b (L (k + 1)).card hW loss (P0z z) (P1z z) (P2z z) (Q0z z) (Q1z z) ds j) +
      hW * sNested q (q + 1) b (L (k + 1)).card hW loss ds ≤
    (((Icc 1 k).biUnion L).card + hW) * (((Icc 1 k).biUnion L).card + hW - 1) :=
  (closed_layer_nested_twoCap_pointwise_with_cap free hq2 hk1 hb1 hbq sub disj stepL deg
    noPairFan hQ0_mono hQ1_mono hQ10 hP0_low hP1_low hP2_low hQ0_low hQ1_low
    short npos nq hhW hcap0 hvalid hsafe_or hds).1

/-! ### 1D. Pure-`Nat` Evaluator Equivalences for `cDpRaw`, `cDpMonoList`, `cEllGen` & Box Bounds -/

private theorem gcDpRaw_eq (q d R nmh strat cap0 cap1 : ℕ) (isFan : Bool) (t : ℕ) :
    cDpRaw q d R nmh strat cap0 cap1 isFan t =
      dpRawTwoCap q d R nmh (cPVal q strat cap0 isFan) (cPVal q strat cap1 isFan) t := by
  unfold cDpRaw dpRawTwoCap
  simp only [gcForceNat_eq, gble_eq_decide, gbeq_eq_decide, gcNatMax_eq, gcDpStep_eq, gcDpIter_eq]
  by_cases hRt : R ≤ t
  · simp [hRt]
  · simp only [hRt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases ht0 : t = 0
    · simp [ht0]
    · have ht1 : 1 ≤ t := by omega
      simp [ht0, ht1]

private theorem gcDpMonoListAux_eq (q d R nmh strat cap0 cap1 : ℕ) (isFan : Bool) :
    ∀ (rem t cur : ℕ),
      (t = 0 → cur = 0) →
      (1 ≤ t → cur = dpMonoTwoCap q d R nmh (cPVal q strat cap0 isFan) (cPVal q strat cap1 isFan) (t - 1)) →
      cDpMonoListAux q d R nmh strat cap0 cap1 isFan rem t cur =
        (List.range rem).map (fun i =>
          dpMonoTwoCap q d R nmh (cPVal q strat cap0 isFan) (cPVal q strat cap1 isFan) (t + i))
  | 0, _, _, _, _ => rfl
  | rem + 1, t, cur, h0, h1 => by
    unfold cDpMonoListAux
    rw [gcDpRaw_eq, gcNatMax_eq, gcForceNat_eq]
    have hnxt : max cur (dpRawTwoCap q d R nmh (cPVal q strat cap0 isFan) (cPVal q strat cap1 isFan) t) =
        dpMonoTwoCap q d R nmh (cPVal q strat cap0 isFan) (cPVal q strat cap1 isFan) t := by
      cases t with
      | zero => rw [h0 rfl, Nat.zero_max]; rfl
      | succ t' => rw [h1 (Nat.succ_pos t'), Nat.add_sub_cancel]; rfl
    rw [hnxt, gcDpMonoListAux_eq q d R nmh strat cap0 cap1 isFan rem (t + 1) _ (by omega) (by intro _; simp)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    congr 1; omega

private theorem gcDpMonoList_eq (q d R nmh strat cap0 cap1 : ℕ) (isFan : Bool) (k : ℕ) :
    cDpMonoList q d R nmh strat cap0 cap1 isFan k =
      (List.range k).map (dpMonoTwoCap q d R nmh (cPVal q strat cap0 isFan) (cPVal q strat cap1 isFan)) := by
  unfold cDpMonoList
  rw [gcDpMonoListAux_eq q d R nmh strat cap0 cap1 isFan k 0 0 (fun _ => rfl) (by omega)]
  simp

private theorem gcDpMonoList_same_eq (q d R nmh strat cap : ℕ) (isFan : Bool) (k : ℕ) :
    cDpMonoList q d R nmh strat cap cap isFan k =
      (List.range k).map (dpMonoSharp q d R nmh (cPVal q strat cap isFan)) := by
  rw [gcDpMonoList_eq]
  refine List.map_congr_left fun i _ => dpMonoTwoCap_same _ _ _ _ _ _

private theorem gcEllGen_eq (q k R nCard hW loss strat cap0 cap1 cap2 : ℕ) (isFan : Bool) (j : ℕ) :
    cEllGen q k R nCard hW loss strat cap0 cap1 cap2 isFan j =
      ellThreeCap (q + 1) k R nCard hW loss
        (cPVal q strat cap0 isFan) (cPVal q strat cap1 isFan) (cPVal q strat cap2 isFan) j := by
  unfold cEllGen ellThreeCap
  simp only [gcForceNat_eq, gble_eq_decide, gcNatMax_eq]
  by_cases h1 : R ≤ k - j
  · simp [h1]
  · by_cases h2 : k - j + 1 ≤ R <;> by_cases h3 : k - j + 2 ≤ R <;> simp [h1, h2, h3]

private theorem gpeelCap_add_sub (q a : ℕ) :
    ∀ h, peelCap q (a + h) - peelCap q a = ∑ j ∈ Finset.range h, (a + j) / q
  | 0 => by simp
  | h + 1 => by
    have hstep : peelCap q (a + (h + 1)) = peelCap q (a + h) + (a + h) / q := by
      rw [show a + (h + 1) = (a + h) + 1 by omega]; rfl
    rw [hstep, sum_range_succ, Nat.sub_add_comm (peelCap_mono (Nat.le_add_right a h)),
      gpeelCap_add_sub q a h]

private theorem gpeelCap_sub_mono {q n1 n2 h1 h2 : ℕ}
    (hh1 : h1 ≤ n1) (hh2 : h2 ≤ n2) (hh : h1 ≤ h2) (hbase : n1 - h1 ≤ n2 - h2) :
    peelCap q n1 - peelCap q (n1 - h1) ≤ peelCap q n2 - peelCap q (n2 - h2) := by
  have e1 : peelCap q n1 - peelCap q (n1 - h1) = ∑ j ∈ Finset.range h1, (n1 - h1 + j) / q := by
    have := gpeelCap_add_sub q (n1 - h1) h1
    rwa [Nat.sub_add_cancel hh1] at this
  have e2 : peelCap q n2 - peelCap q (n2 - h2) = ∑ j ∈ Finset.range h2, (n2 - h2 + j) / q := by
    have := gpeelCap_add_sub q (n2 - h2) h2
    rwa [Nat.sub_add_cancel hh2] at this
  rw [e1, e2]
  calc ∑ j ∈ Finset.range h1, (n1 - h1 + j) / q
      ≤ ∑ j ∈ Finset.range h1, (n2 - h2 + j) / q :=
        sum_le_sum fun _ _ => Nat.div_le_div_right (by omega)
    _ ≤ ∑ j ∈ Finset.range h2, (n2 - h2 + j) / q :=
        sum_le_sum_of_subset (Finset.range_mono hh)

private theorem gcMaxConcProd_sound {a0 b0 span t : ℕ} (ht : t ≤ span) (htb : t ≤ b0) :
    (a0 + t) * (b0 - t) ≤ cMaxConcProd a0 b0 span := by
  unfold cMaxConcProd
  simp only [gble_eq_decide, gcForceNat_eq]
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
private theorem gcBillBoxCoupled_sound {q lb nx d e0 e1 x0 e N x : ℕ}
    (hq1 : 1 ≤ q) (hd2 : 2 ≤ d) (hdq : d ≤ q) (hnx : nx ≤ q + 1) (he1_bd : e1 + lb ≤ q - 1)
    (he0 : e0 ≤ e) (he1 : e ≤ e1) (hx0 : x0 ≤ x) (hN1 : 1 ≤ N) (hNx : N + x = nx + e) :
    billSubdiag q (q + 1) (e + lb) N d ≤ cBillBoxCoupled q lb nx d e0 e1 x0 := by
  set N' := nx + e - x0
  have hNN' : N ≤ N' := by dsimp only [N']; omega
  have hN'2q : N' ≤ 2 * q := by dsimp only [N']; omega
  have hlift : billSubdiag q (q + 1) (e + lb) N d ≤ billSubdiag q (q + 1) (e + lb) N' d :=
    billSubdiag_mono_N_anti_loss hN1 hNN' le_rfl (by omega)
  refine hlift.trans ?_
  unfold cBillBoxCoupled
  simp only [gcForceNat_eq, gblt_eq_decide, gble_eq_decide, decide_eq_true_eq,
    gcNatMax_eq, gcNatMin_eq, gcPeelCap_eq hq1]
  set vA := if d < e1 + lb + 1 then
      max 1 (nx + e1 - x0 + d - (q + 1)) +
        (peelCap q (nx + e1 - x0) - peelCap q (nx + e1 - x0 - max 1 (nx + e1 - x0 + d - (q + 1))))
    else 0
  by_cases hhigh : d < e + lb + 1
  · have hvA_le : vA ≤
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
    have hpeel := gpeelCap_sub_mono (q := q) hh'le hhHile hhh hbase
    have hvA_eq : vA = hHi + (peelCap q nHi - peelCap q (nHi - hHi)) := by
      dsimp only [vA]; rw [ite_eq_left hhigh1]
    have hleA : h' + (peelCap q N' - peelCap q (N' - h')) ≤ vA := by rw [hvA_eq]; omega
    exact hleA.trans hvA_le
  · have he0d : e0 + lb + 1 ≤ d := by omega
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
        have hcp := gcMaxConcProd_sound (a0 := nx + eS + d - (q + 1 + x0)) (b0 := d - (eS + lb))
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
        have hcp := gcMaxConcProd_sound (a0 := nx + eP + d - (q + 1 + x0))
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

private theorem gcBillPlusXBox_sound {q lb nx d e0 e1 x0 x1 e N x : ℕ}
    (hq1 : 1 ≤ q) (hd2 : 2 ≤ d) (hdq : d ≤ q) (hnx : nx ≤ q + 1) (he1_bd : e1 + lb ≤ q - 1)
    (he0 : e0 ≤ e) (he1 : e ≤ e1) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hN1 : 1 ≤ N) (hNx : N + x = nx + e) :
    billSubdiag q (q + 1) (e + lb) N d + x ≤ cBillPlusXBox q lb nx d e0 e1 x0 x1 := by
  unfold cBillPlusXBox
  simp only [gcForceNat_eq, gble_eq_decide, decide_eq_true_eq, gcNatMax_eq, gcNatMin_eq]
  set c1 := cBillBoxCoupled q lb nx d e0 e1 x0 + x0
  have hc1_le : c1 ≤
      if nx + e0 + d ≤ q + 1 + x1 then
        max c1 (min (1 + (d - (e0 + lb + 1)) + x1) (max (d + nx - 1 - lb) (1 + x1)))
      else c1 := by
    split_ifs <;> omega
  by_cases hbig : q + 2 ≤ N + d
  · set N0 := nx + e - x0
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
      have hpeel := gpeelCap_sub_mono (q := q) (n1 := N) (n2 := N0) (h1 := h) (h2 := h0)
        (by omega) (by omega) (by omega) (by omega)
      omega
    have hbox := gcBillBoxCoupled_sound (x := x0) (N := N0) hq1 hd2 hdq hnx he1_bd he0 he1
      le_rfl (by omega) (by omega)
    have hle1 : billSubdiag q (q + 1) (e + lb) N d + x ≤ c1 := by dsimp only [c1]; omega
    exact hle1.trans hc1_le
  · have hcond : nx + e0 + d ≤ q + 1 + x1 := by omega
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

/-- Pure-`ℕ` parabola endpoint convexity helper (from `SubdiagonalFinite.quad_le_max_endpoints`). -/
theorem quad_nat_endpoints {P g R xLo xHi x : ℕ}
    (h1 : xLo ≤ x) (h2 : x ≤ xHi)
    (hLo : (P + xLo) * (P + xLo - 1) < R + xLo * g)
    (hHi : (P + xHi) * (P + xHi - 1) < R + xHi * g) :
    (P + x) * (P + x - 1) < R + x * g := by
  have toZ : ∀ y : ℕ, (P + y) * (P + y - 1) < R + y * g →
      ((P : ℤ) + (y : ℤ)) * ((P : ℤ) + (y : ℤ) - 1) - (y : ℤ) * (g : ℤ) < (R : ℤ) := by
    intro y hy
    have hc : (((P + y) * (P + y - 1) : ℕ) : ℤ) < ((R + y * g : ℕ) : ℤ) := Nat.cast_lt.mpr hy
    rcases Nat.eq_zero_or_pos (P + y) with hz | hp
    · rw [hz] at hc
      have hP0 : P = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hP0; subst hy0; push_cast at hc ⊢; linarith only [hc]
    · rw [Nat.cast_mul, Nat.cast_sub hp] at hc; push_cast at hc ⊢; linarith only [hc]
  have hmid := quad_le_max_endpoints (P := (P : ℤ)) (g := (g : ℤ))
    (x := (x : ℤ)) (xLo := (xLo : ℤ)) (xHi := (xHi : ℤ))
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hlt : max (((P : ℤ) + (xLo : ℤ)) * ((P : ℤ) + (xLo : ℤ) - 1) - (xLo : ℤ) * (g : ℤ))
                 (((P : ℤ) + (xHi : ℤ)) * ((P : ℤ) + (xHi : ℤ) - 1) - (xHi : ℤ) * (g : ℤ)) < (R : ℤ) :=
    max_lt (toZ xLo hLo) (toZ xHi hHi)
  have hZ : ((P : ℤ) + (x : ℤ)) * ((P : ℤ) + (x : ℤ) - 1) < (R : ℤ) + (x : ℤ) * (g : ℤ) := by
    linarith only [hmid, hlt]
  rcases Nat.eq_zero_or_pos (P + x) with hz | hp
  · rw [hz]
    have hP0 : P = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hP0; subst hx0; push_cast at hZ; exact_mod_cast hZ
  · have hcast : (((P + x) * (P + x - 1) : ℕ) : ℤ) < ((R + x * g : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hp]; push_cast; exact hZ
    exact Nat.cast_lt.mp hcast

/-! ### 2. Tier 0A (`112 ≤ q ≤ 363`) & Tier 0B (`88 ≤ q ≤ 111`) Complete Soundness & `chdegAt_subdiag1_88_363` -/

private theorem gdpIter_ge_start (q d : ℕ) :
    ∀ steps Mp Mc, Mc ≤ dpIter q d steps Mp Mc false
  | 0, _, _ => le_rfl
  | steps + 1, Mp, Mc => by
    unfold dpIter
    split_ifs
    · exact le_rfl
    · exact (Nat.le_add_right _ _).trans (gdpIter_ge_start q d steps Mc _)

private theorem gdpIter_mono_steps (q d : ℕ) :
    ∀ {s1 s2 : ℕ} (Mp Mc : ℕ), s1 ≤ s2 →
      dpIter q d s1 Mp Mc false ≤ dpIter q d s2 Mp Mc false
  | 0, s2, Mp, Mc, _ => gdpIter_ge_start q d s2 Mp Mc
  | s1 + 1, 0, _, _, h => by omega
  | s1 + 1, s2 + 1, Mp, Mc, h => by
    unfold dpIter
    split_ifs
    · exact le_rfl
    · exact gdpIter_mono_steps q d Mc _ (by omega)

private theorem gdpIter_ge_min_cap {q d δ : ℕ} (hδ1 : 1 ≤ δ) :
    ∀ (s M_prev M_curr : ℕ),
      M_prev + δ ≤ M_curr → M_curr ≤ M_prev + d →
      min (q * d - (d - 1) * d) (M_curr + s * δ) ≤ dpIter q d s M_prev M_curr false
  | 0, _, M_curr, _, _ => by simp [dpIter]
  | s + 1, M_prev, M_curr, hlo, hhi => by
    by_cases hcap : q * d - (d - 1) * d ≤ M_curr
    · exact (min_le_left _ _).trans (hcap.trans (gdpIter_ge_start q d (s + 1) M_prev M_curr))
    · have hMc_le : M_curr + (d - 1) * d ≤ q * d := by omega
      have hMpos : M_curr ≠ 0 := by omega
      have hdM_pos : 0 < M_curr - M_prev := by omega
      have hdM_le : M_curr - M_prev ≤ d := by omega
      have hdiv_ge : d - 1 ≤ (q * d - M_curr) / (M_curr - M_prev) := by
        rw [Nat.le_div_iff_mul_le hdM_pos]
        exact (Nat.mul_le_mul_left (d - 1) hdM_le).trans (by omega)
      have hs2_ge : δ ≤ (if M_curr ≤ q * d ∧ 0 < M_curr - M_prev then
          min d (min (M_curr - M_prev) (1 + (q * d - M_curr) / (M_curr - M_prev))) else 0) := by
        rw [ite_eq_left ⟨by omega, hdM_pos⟩]
        exact le_min (by omega) (le_min (by omega) (by omega))
      have hstep_ge : δ ≤ dpStep q d M_prev M_curr false := by
        unfold dpStep
        simp only [hMpos, ↓reduceIte]
        exact hs2_ge.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      have hstep_le : dpStep q d M_prev M_curr false ≤ d := dpStep_le_d q d M_prev M_curr false
      unfold dpIter
      rw [ite_eq_right (by omega : ¬(0 < q ∧ q * d < M_curr))]
      have ih := gdpIter_ge_min_cap (q := q) (d := d) hδ1 s M_curr
        (M_curr + dpStep q d M_prev M_curr false) (by omega) (by omega)
      have hmul : M_curr + (s + 1) * δ ≤ M_curr + dpStep q d M_prev M_curr false + s * δ := by
        rw [Nat.add_mul, one_mul]; omega
      exact (min_le_min_left _ hmul).trans ih

private theorem cDpLinPAlt_le_dpRawSubdiag (q d a t : ℕ) :
    cDpLinPAlt q d a t ≤ dpRawSubdiag q (q + 1) d a (pAlt q) t := by
  unfold cDpLinPAlt dpRawSubdiag
  simp only [gcForceNat_eq, gble_eq_decide, gcNatMin_eq, cPAlt_eq]
  by_cases hat : a ≤ t
  · simp [hat]
  · simp only [hat, decide_false, Bool.false_eq_true, ↓reduceIte]
    set Pt := pAlt q t
    set delta := min d (pAlt q (t + 1) + d - (q + 1) - Pt)
    set Mp := if 1 ≤ t then pAlt q (t - 1) else 0
    set Mc1 := max (Pt + dpStep q d Mp Pt false) (max Pt (pAlt q (t + 1) + d - (q + 1)))
    have hstep_pAlt : pAlt q (t + 1) ≤ Pt + (q + 1) := by
      dsimp only [Pt]; unfold pAlt
      have hmul : (q + 1) * (t + 1) = (q + 1) * t + (q + 1) := by ring
      have hdiv : t / 2 ≤ (t + 1) / 2 := Nat.div_le_div_right (by omega)
      omega
    by_cases hd0 : delta = 0
    · simp only [Nat.le_zero, hd0, decide_true, ↓reduceIte]
      exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans
        (gdpIter_ge_start q d (a - (t + 1)) Pt Mc1)
    · simp only [Nat.le_zero, hd0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hstep_le : dpStep q d Mp Pt false ≤ d := dpStep_le_d q d Mp Pt false
      have hMc1_hi : Mc1 ≤ Pt + d := max_le (by omega) (max_le (by omega) (by omega))
      have hMc1_lo : Pt + delta ≤ Mc1 := by
        have h1 : delta ≤ pAlt q (t + 1) + d - (q + 1) - Pt := min_le_right _ _
        have h2 : pAlt q (t + 1) + d - (q + 1) ≤ Mc1 :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      have ih := gdpIter_ge_min_cap (q := q) (d := d) (δ := delta) (by omega)
        (a - (t + 1)) Pt Mc1 hMc1_lo hMc1_hi
      have hmul : Pt + (a - t) * delta ≤ Mc1 + (a - (t + 1)) * delta := by
        have hsub : a - t = (a - (t + 1)) + 1 := by omega
        rw [hsub, Nat.add_mul, one_mul]; omega
      exact (min_le_min_left _ hmul).trans ih

private theorem cDpRaw_pAlt_eq_dpRawSubdiag {q d a t : ℕ} (hdq : d ≤ q + 1) (ha2q : a ≤ 2 * q) :
    cDpRaw q d a (q + 1 - d) 1 q q false t = dpRawSubdiag q (q + 1) d a (pAlt q) t := by
  rw [gcDpRaw_eq]
  unfold dpRawTwoCap dpRawSubdiag
  by_cases hat : a ≤ t
  · rw [ite_eq_left hat, ite_eq_left hat]
    exact cPReg_cap_q_eq_pAlt ha2q
  · rw [ite_eq_right hat, ite_eq_right hat]
    have hP_prev : (if 1 ≤ t then cPVal q 1 q false (t - 1) else 0) =
        (if 1 ≤ t then pAlt q (t - 1) else 0) := by
      split_ifs with ht1
      · rw [gcPVal_false]; exact cPReg_cap_q_eq_pAlt (by omega)
      · rfl
    have hP_t : cPVal q 1 q false t = pAlt q t := by rw [gcPVal_false]; exact cPReg_cap_q_eq_pAlt (by omega)
    have hP_t1 : cPVal q 1 q false (t + 1) = pAlt q (t + 1) := by rw [gcPVal_false]; exact cPReg_cap_q_eq_pAlt (by omega)
    have hge_q1 : q + 1 ≤ pAlt q (t + 1) := by
      unfold pAlt
      have h1 : (q + 1) * (t + 1) = (q + 1) * t + (q + 1) := by ring
      have h2 : (t + 1) / 2 ≤ (q + 1) * t + (q + 1) := by nlinarith only [Nat.div_le_self (t + 1) 2]
      have h3 : (t + 1) / 2 ≤ (q + 1) * t := by
        cases t with
        | zero => simp
        | succ t' =>
          have hle : (t' + 1 + 1) / 2 ≤ t' + 1 := by omega
          nlinarith only [hle]
      omega
    have hsub_eq : pAlt q (t + 1) - (q + 1 - d) = pAlt q (t + 1) + d - (q + 1) := by omega
    dsimp only
    rw [hP_prev, hP_t, hP_t1, hsub_eq]

private theorem gdpRawSubdiag_mono_a {q r d a1 a2 t : ℕ} {P : ℕ → ℕ}
    (hta : t < a1) (ha : a1 ≤ a2) :
    dpRawSubdiag q r d a1 P t ≤ dpRawSubdiag q r d a2 P t := by
  unfold dpRawSubdiag
  rw [ite_eq_right (by omega : ¬ a1 ≤ t), ite_eq_right (by omega : ¬ a2 ≤ t)]
  exact gdpIter_mono_steps q d _ _ (by omega)

private theorem gdpMonoSubdiag_mono_a {q r d a1 a2 : ℕ} {P : ℕ → ℕ} (ha : a1 ≤ a2) :
    ∀ t, t < a1 → dpMonoSubdiag q r d a1 P t ≤ dpMonoSubdiag q r d a2 P t
  | 0, ht => gdpRawSubdiag_mono_a ht ha
  | t + 1, ht =>
    max_le_max (gdpMonoSubdiag_mono_a ha t (by omega)) (gdpRawSubdiag_mono_a ht ha)

private theorem cLowDepthEndRSAux_sound (q kMax : ℕ) :
    ∀ rem kStart k, kStart ≤ k → k < cLowDepthEndRSAux q kMax rem kStart →
      cCheckLowDepthRS q k = true
  | 0, kStart, k, h1, h2 => by unfold cLowDepthEndRSAux at h2; omega
  | rem + 1, kStart, k, h1, h2 => by
    unfold cLowDepthEndRSAux at h2
    rw [gblt_eq_decide] at h2
    by_cases hgt : kMax < kStart
    · simp [hgt] at h2; omega
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
      cases hc : cCheckLowDepthRS q kStart with
      | false => simp [hc] at h2; omega
      | true =>
        simp only [hc, ↓reduceIte] at h2
        by_cases heq : k = kStart
        · rw [heq]; exact hc
        · exact cLowDepthEndRSAux_sound q kMax rem (kStart + 1) k (by omega) h2

theorem cLowDepthEndRS_sound (q kMax k : ℕ) (hk1 : 1 ≤ k) (hlt : k < cLowDepthEndRS q kMax) :
    cCheckLowDepthRS q k = true :=
  cLowDepthEndRSAux_sound q kMax kMax 1 k hk1 hlt

/-- Universal low-depth bill bound (works for ANY `dc ≥ 0` with `N + x ≤ (q + 1) + e`!):
`x + billSubdiag q (q + 1) e N (q / 2) ≤ max ((q / 2) * (q / 2) + 1) (q / 2 + 2 * q + 2)`. -/
theorem billSubdiag_le_lowDepthRS {q e N x : ℕ}
    (hq4 : 4 ≤ q) (he : e ≤ q) (hN1 : 1 ≤ N) (hNx_le : N + x ≤ (q + 1) + e) :
    x + billSubdiag q (q + 1) e N (q / 2) ≤ max ((q / 2) * (q / 2) + 1) (q / 2 + 2 * q + 2) := by
  set dL := q / 2
  set x' := (q + 1) + e - N
  have hxx' : x ≤ x' := by dsimp only [x']; omega
  have hNx' : N + x' = (q + 1) + e := by dsimp only [x']; omega
  have hshift := billSubdiag_p0_le (q := q) (d := dL) (e := e) (nCard := N) (x := x')
    (by dsimp only [dL]; omega) (by dsimp only [dL]; omega) he hNx' hN1
  have hZ : ((x' + billSubdiag q (q + 1) e N dL : ℕ) : ℤ) ≤
      ((max (dL * dL + 1) (dL + 2 * q + 2) : ℕ) : ℤ) := by
    by_cases hm : dL + q + 2 ≤ dL * dL - e * e + 1
    · rw [max_eq_left hm] at hshift
      have hed : e ≤ dL := by
        by_contra hgt
        have : dL * dL - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
        omega
      have hsq : e * e ≤ dL * dL := Nat.mul_le_mul hed hed
      have h1 : ((dL * dL - e * e + 1 : ℕ) : ℤ) = (dL : ℤ) * dL - (e : ℤ) * e + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hsq]; push_cast; ring
      rw [h1] at hshift
      have h2 : (e : ℤ) ≤ (e : ℤ) * e := by nlinarith only [Nat.zero_le e]
      have hmax : ((dL * dL + 1 : ℕ) : ℤ) ≤ ((max (dL * dL + 1) (dL + 2 * q + 2) : ℕ) : ℤ) :=
        Nat.cast_le.mpr (le_max_left _ _)
      push_cast at hmax ⊢; linarith only [hshift, h2, hmax]
    · rw [max_eq_right (by omega)] at hshift
      have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast he
      have hmax : ((dL + 2 * q + 2 : ℕ) : ℤ) ≤ ((max (dL * dL + 1) (dL + 2 * q + 2) : ℕ) : ℤ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      push_cast at hshift hmax ⊢; linarith only [hshift, heZ, hmax]
  have hnat : x' + billSubdiag q (q + 1) e N dL ≤ max (dL * dL + 1) (dL + 2 * q + 2) :=
    Nat.cast_le.mp hZ
  omega

theorem cCheckLowDepthRS_implies {q k e N x : ℕ}
    (hq4 : 4 ≤ q) (he : e ≤ q) (hN1 : 1 ≤ N) (hNx_le : N + x ≤ (q + 1) + e)
    (hcert : cCheckLowDepthRS q k = true) :
    (q + 1) * k + x + billSubdiag q (q + 1) e N (q / 2) ≤ q * (q / 2) := by
  unfold cCheckLowDepthRS at hcert
  simp only [gcForceNat_eq, gcNatMax_eq, gble_eq_decide, decide_eq_true_eq] at hcert
  have hbill := billSubdiag_le_lowDepthRS hq4 he hN1 hNx_le
  omega

private theorem cO1LazyRS_sound (useLin : Bool) {q k d a : ℕ} (hdq : d ≤ q + 1) (ha2q : a ≤ 2 * q) :
    ∀ (rem t0 curMax sumM sumP : ℕ) (ok1 ok2 : Bool),
      1 ≤ t0 →
      (t0 = 1 → curMax = 0) →
      (2 ≤ t0 → curMax ≤ dpMonoSubdiag q (q + 1) d a (pAlt q) (t0 - 2)) →
      sumM ≤ ∑ i ∈ Finset.range (t0 - 1), dpMonoSubdiag q (q + 1) d a (pAlt q) i →
      sumP = ∑ i ∈ Finset.range (t0 - 1), pAlt q i →
      cO1LazyRS useLin q k d a rem t0 curMax sumM sumP ok1 ok2 = true →
      (ok1 = true ∨ ∃ t1, t0 ≤ t1 ∧ t1 < t0 + rem ∧
        2 * q * q * t1 * ((∑ i ∈ Finset.range t1, pAlt q i) + t1 * (d * d + 1)) +
          q * t1 * (q + 1) * k * (2 * q + k + 1) +
          2 * (q + 1) * (q + 1) * k * k <
          2 * q * q * t1 * (∑ i ∈ Finset.range t1, dpMonoSubdiag q (q + 1) d a (pAlt q) i)) ∧
      (ok2 = true ∨ ∃ z1, t0 ≤ z1 ∧ z1 < t0 + rem ∧
        2 * q * ((∑ i ∈ Finset.range z1, pAlt q i) + z1 * (d + q + 2)) +
          (q + 1) * k * (6 * q + k + 1) <
          2 * q * (∑ i ∈ Finset.range z1, dpMonoSubdiag q (q + 1) d a (pAlt q) i))
  | 0, _, _, _, _, ok1, ok2, _, _, _, _, _, h => by
    unfold cO1LazyRS at h; rw [Bool.and_eq_true] at h; exact ⟨Or.inl h.1, Or.inl h.2⟩
  | rem + 1, t0, curMax, sumM, sumP, ok1, ok2, ht1, h0, h2, hsumM, hsumP, h => by
    unfold cO1LazyRS at h
    simp only [gcForceNat_eq, gcForceBool_eq, gcNatMax_eq, gblt_eq_decide] at h
    set raw := if useLin = true then cDpLinPAlt q d a (t0 - 1)
      else cDpRaw q d a (q + 1 - d) 1 q q false (t0 - 1)
    have hraw_le : raw ≤ dpRawSubdiag q (q + 1) d a (pAlt q) (t0 - 1) := by
      dsimp only [raw]
      cases useLin with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (cDpRaw_pAlt_eq_dpRawSubdiag hdq ha2q).le
      | true =>
        simp only [↓reduceIte]
        exact cDpLinPAlt_le_dpRawSubdiag q d a (t0 - 1)
    have hm_le : max curMax raw ≤ dpMonoSubdiag q (q + 1) d a (pAlt q) (t0 - 1) := by
      rcases (by omega : t0 = 1 ∨ 2 ≤ t0) with rfl | ht2
      · rw [h0 rfl, Nat.zero_max]; exact hraw_le
      · rw [show t0 - 1 = (t0 - 2) + 1 by omega]
        exact max_le_max (h2 ht2) (by simpa only [show t0 - 1 = (t0 - 2) + 1 by omega] using hraw_le)
    have hsumM' : sumM + max curMax raw ≤
        ∑ i ∈ Finset.range t0, dpMonoSubdiag q (q + 1) d a (pAlt q) i := by
      conv_rhs => rw [show t0 = (t0 - 1) + 1 by omega, sum_range_succ]
      exact Nat.add_le_add hsumM hm_le
    have hsumP' : sumP + cPAlt q (t0 - 1) = ∑ i ∈ Finset.range t0, pAlt q i := by
      conv_rhs => rw [show t0 = (t0 - 1) + 1 by omega, sum_range_succ]
      rw [hsumP]; rfl
    set m := max curMax raw
    set c1 := decide (2 * q * q * t0 * (sumP + cPAlt q (t0 - 1) + t0 * (d * d + 1)) +
      q * t0 * (q + 1) * k * (2 * q + k + 1) + 2 * (q + 1) * (q + 1) * k * k <
      2 * q * q * t0 * (sumM + m))
    set c2 := decide (2 * q * (sumP + cPAlt q (t0 - 1) + t0 * (d + q + 2)) +
      (q + 1) * k * (6 * q + k + 1) < 2 * q * (sumM + m))
    have h1_lift : c1 = true →
        2 * q * q * t0 * ((∑ i ∈ Finset.range t0, pAlt q i) + t0 * (d * d + 1)) +
          q * t0 * (q + 1) * k * (2 * q + k + 1) + 2 * (q + 1) * (q + 1) * k * k <
          2 * q * q * t0 * (∑ i ∈ Finset.range t0, dpMonoSubdiag q (q + 1) d a (pAlt q) i) := by
      intro hc1
      have hlt := of_decide_eq_true hc1
      rw [hsumP'] at hlt
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left (2 * q * q * t0) hsumM')
    have h2_lift : c2 = true →
        2 * q * ((∑ i ∈ Finset.range t0, pAlt q i) + t0 * (d + q + 2)) +
          (q + 1) * k * (6 * q + k + 1) <
          2 * q * (∑ i ∈ Finset.range t0, dpMonoSubdiag q (q + 1) d a (pAlt q) i) := by
      intro hc2
      have hlt := of_decide_eq_true hc2
      rw [hsumP'] at hlt
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left (2 * q) hsumM')
    by_cases hboth : ((ok1 || c1) && (ok2 || c2)) = true
    · obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.mp hboth
      constructor
      · rcases Bool.or_eq_true_iff.mp ho1 with h1' | hc1
        · exact Or.inl h1'
        · exact Or.inr ⟨t0, le_rfl, by omega, h1_lift hc1⟩
      · rcases Bool.or_eq_true_iff.mp ho2 with h2' | hc2
        · exact Or.inl h2'
        · exact Or.inr ⟨t0, le_rfl, by omega, h2_lift hc2⟩
    · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at h
      have ih := cO1LazyRS_sound useLin hdq ha2q rem (t0 + 1) m (sumM + m) (sumP + cPAlt q (t0 - 1))
        (ok1 || c1) (ok2 || c2) (by omega) (by omega)
        (by intro _; simpa only [show t0 + 1 - 2 = t0 - 1 by omega] using hm_le)
        (by simpa only [Nat.add_sub_cancel] using hsumM')
        (by simpa only [Nat.add_sub_cancel] using hsumP') h
      constructor
      · rcases ih.1 with ho1 | ⟨t1, ht1a, ht1b, ht1p⟩
        · rcases Bool.or_eq_true_iff.mp ho1 with h1' | hc1
          · exact Or.inl h1'
          · exact Or.inr ⟨t0, le_rfl, by omega, h1_lift hc1⟩
        · exact Or.inr ⟨t1, by omega, by omega, ht1p⟩
      · rcases ih.2 with ho2 | ⟨z1, hz1a, hz1b, hz1p⟩
        · rcases Bool.or_eq_true_iff.mp ho2 with h2' | hc2
          · exact Or.inl h2'
          · exact Or.inr ⟨t0, le_rfl, by omega, h2_lift hc2⟩
        · exact Or.inr ⟨z1, by omega, by omega, hz1p⟩

private theorem sum_Icc_diff_gcs (f : ℕ → ℤ) (hf0 : f 0 = 0) :
    ∀ k, ∑ j ∈ Icc 1 k, (f j - f (j - 1)) = f k
  | 0 => by simp [hf0]
  | k + 1 => by
    rw [sum_Icc_succ_top (by omega), sum_Icc_diff_gcs f hf0 k, Nat.add_sub_cancel]; ring

/-- Sharp root-stratified Abel residual bound (`q + 2 * e`, dropping the slack `+ 2` from `RootStratifiedAllQ`). -/
private theorem rootStrat_abel_rhs_sharp {q k e x nCard shift dTop : ℕ} {fc : ℕ → ℕ}
    (hq4 : 4 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) (hshift : shift ≤ 1) (hdTop : dTop ≤ 1)
    (hfc0 : fc 0 = 0) (hfc_mono : ∀ j, j < k → fc j ≤ fc (j + 1) ∧ fc (j + 1) ≤ fc j + 1)
    (hfck : fc k ≤ k / 2) (hNx : nCard + x = (q + 1 - dTop) + e) :
    let P : ℕ → ℕ := fun j => if j = 0 then 0 else (q + 1) * j - shift - fc j
    let U : ℤ := (P k : ℤ) + (x : ℤ)
    let S0 : ℤ :=
      (∑ j ∈ Icc 1 k, ((P j : ℤ) - (P (j - 1) : ℤ)) *
        (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)))) +
      (x : ℤ) * (2 * ((((q + 1 : ℕ) : ℤ)) - (nCard : ℤ)))
    U * (U - 1) - S0 ≤
      ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) := by
  intro P U S0
  have hfc_le : ∀ j ≤ k, fc j ≤ j := by
    intro j hjk; induction j with
    | zero => omega
    | succ j ih => have := (hfc_mono j (by omega)).2; have := ih (by omega); omega
  have hP_eq : ∀ j, 1 ≤ j → j ≤ k → (P j : ℤ) = ((q + 1 : ℕ) : ℤ) * (j : ℤ) - (shift : ℤ) - (fc j : ℤ) := by
    intro j hj1 hjk
    dsimp only [P]; rw [ite_eq_right (by omega : j ≠ 0)]
    have h1 : shift + fc j ≤ (q + 1) * j := by have := hfc_le j hjk; nlinarith only [hq4, hshift, hj1, this]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hP0 : (P 0 : ℤ) = 0 := by simp [P]
  let D : ℤ := (shift : ℤ) + (fc k : ℤ)
  have hU_eq : U = (((q + 1) * k + x : ℕ) : ℤ) - D := by
    dsimp only [U, D]; rw [hP_eq k hk1 le_rfl]; push_cast; ring
  let S0_P0 : ℤ :=
    (∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
      (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)))) +
    (x : ℤ) * (2 * ((((q + 1 : ℕ) : ℤ)) - (nCard : ℤ)))
  have hS0_diff : S0_P0 - S0 ≤ 2 * D * (((q + 1 : ℕ) : ℤ) * (k : ℤ) - (nCard : ℤ)) := by
    dsimp only [S0_P0, S0]
    have hsub : (∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
          (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)))) -
        (∑ j ∈ Icc 1 k, ((P j : ℤ) - (P (j - 1) : ℤ)) *
          (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)))) =
        ∑ j ∈ Icc 1 k, (((((q + 1) * j : ℕ) : ℤ) - (P j : ℤ)) -
            ((((q + 1) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ))) *
          (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
    have hpt : ∀ j ∈ Icc 1 k,
        (((((q + 1) * j : ℕ) : ℤ) - (P j : ℤ)) -
          ((((q + 1) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ))) *
        (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) ≤
        (((((q + 1) * j : ℕ) : ℤ) - (P j : ℤ)) -
          ((((q + 1) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ))) *
        (2 * (((q + 1 : ℕ) : ℤ) * (k : ℤ) - (nCard : ℤ))) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hδ_nn : (0 : ℤ) ≤ ((((q + 1) * j : ℕ) : ℤ) - (P j : ℤ)) -
          ((((q + 1) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ)) := by
        rw [hP_eq j hj1 hjk]
        by_cases hj1eq : j = 1
        · subst hj1eq; rw [show 1 - 1 = 0 by rfl, hP0]; push_cast; linarith [Nat.zero_le (fc 1)]
        · rw [hP_eq (j - 1) (by omega) (by omega)]
          have hfm := (hfc_mono (j - 1) (by omega)).1
          rw [show j - 1 + 1 = j by omega] at hfm
          have hfmZ : (fc (j - 1) : ℤ) ≤ (fc j : ℤ) := by exact_mod_cast hfm
          push_cast; linarith
      have hle_k : 2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)) ≤
          2 * (((q + 1 : ℕ) : ℤ) * (k : ℤ) - (nCard : ℤ)) := by
        have hnat : (q + 1) * (k - j + 1) ≤ (q + 1) * k := Nat.mul_le_mul_left _ (by omega)
        have hZ : (((q + 1) * (k - j + 1) : ℕ) : ℤ) ≤ ((q + 1 : ℕ) : ℤ) * (k : ℤ) := by
          rw [← Nat.cast_mul]; exact_mod_cast hnat
        linarith only [hZ]
      exact mul_le_mul_of_nonneg_left hle_k hδ_nn
    have hsum_le := sum_le_sum hpt
    rw [← sum_mul] at hsum_le
    have htele : ∑ j ∈ Icc 1 k, (((((q + 1) * j : ℕ) : ℤ) - (P j : ℤ)) -
        ((((q + 1) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ))) =
        ((((q + 1) * k : ℕ) : ℤ) - (P k : ℤ)) :=
      sum_Icc_diff_gcs (fun j => (((q + 1) * j : ℕ) : ℤ) - (P j : ℤ)) (by simp [P]) k
    have hDk_eq : (((q + 1) * k : ℕ) : ℤ) - (P k : ℤ) = D := by
      rw [hP_eq k hk1 le_rfl]; dsimp only [D]; push_cast; ring
    rw [htele, hDk_eq] at hsum_le
    linarith only [hsub, hsum_le]
  have hP0_rhs : (((q + 1) * k + x : ℕ) : ℤ) * ((((q + 1) * k + x : ℕ) : ℤ) - 1) - S0_P0 =
      ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) - 2 * (dTop : ℤ) + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) := by
    have hdiff : ∀ j ∈ Icc 1 k,
        (((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) := by
      intro j hj
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hmul : (q + 1) * j = (q + 1) * (j - 1) + (q + 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        ring
      rw [hmul, Nat.cast_add]; ring
    have hsum : ∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
          (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) =
        2 * ((∑ j ∈ Icc 1 k, (q + 1) * ((q + 1) * (k - j + 1)) : ℕ) : ℤ) -
          2 * ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (nCard : ℤ) := by
      have h1 : ∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
            (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) =
          ∑ j ∈ Icc 1 k, (2 * (((q + 1) * ((q + 1) * (k - j + 1)) : ℕ) : ℤ) -
            2 * ((q + 1 : ℕ) : ℤ) * (nCard : ℤ)) :=
        sum_congr rfl fun j hj => by rw [hdiff j hj]; push_cast; ring
      rw [h1, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
          nsmul_eq_mul, Nat.cast_sum]; ring
    have hconvZ : (2 : ℤ) * ((∑ j ∈ Icc 1 k, (q + 1) * ((q + 1) * (k - j + 1)) : ℕ) : ℤ) =
        (((q + 1) * (q + 1) * k * (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast p0_conv_closed q k
    have hNxZ : (nCard : ℤ) + (x : ℤ) + (dTop : ℤ) = (q : ℤ) + 1 + (e : ℤ) := by omega
    dsimp only [S0_P0]; rw [hsum, hconvZ]; push_cast
    linear_combination 2 * ((q : ℤ) + 1) * (k : ℤ) * hNxZ
  have hD_neg : D * (D + 1 - 2 * ((nCard : ℤ) + (x : ℤ))) ≤ 0 := by
    have hD_nn : (0 : ℤ) ≤ D := by dsimp only [D]; positivity
    have hD_le : D + 1 ≤ 2 * ((nCard : ℤ) + (x : ℤ)) := by
      have : shift + fc k + 1 ≤ 2 * (nCard + x) := by omega
      dsimp only [D]; exact_mod_cast this
    exact mul_nonpos_of_nonneg_of_nonpos hD_nn (by linarith)
  have hU_diff : U * (U - 1) - (((q + 1) * k + x : ℕ) : ℤ) * ((((q + 1) * k + x : ℕ) : ℤ) - 1) =
      -2 * D * ((q + 1 : ℕ) : ℤ) * (k : ℤ) - 2 * D * (x : ℤ) + D * (D + 1) := by
    rw [hU_eq]; push_cast; ring
  have hdTop_le : ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) - 2 * (dTop : ℤ) + 2 * (e : ℤ)) ≤
      ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) := by
    have hdZ : (0 : ℤ) ≤ (dTop : ℤ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hD_expand : -2 * D * ((q + 1 : ℕ) : ℤ) * (k : ℤ) - 2 * D * (x : ℤ) + D * (D + 1) +
      2 * D * (((q + 1 : ℕ) : ℤ) * (k : ℤ) - (nCard : ℤ)) =
      D * (D + 1 - 2 * ((nCard : ℤ) + (x : ℤ))) := by ring
  linarith only [hS0_diff, hP0_rhs, hD_neg, hU_diff, hdTop_le, hD_expand]

set_option maxHeartbeats 800000 in
/-- Tier 0A / 0B (`cCheckO1LimRS`) step soundness for ANY closed layer sequence `L` (`shift ≤ 1`). -/
theorem cCheckO1LimRS_step {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {useLin : Bool} {q k kRef lim d shift : ℕ}
    (hq9 : 9 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hk1 : 1 ≤ k) (hlimk : lim ≤ k) (hkRef : k ≤ kRef) (hkRef_eq : kRef = q - q / 2 - 2)
    (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (low_pAlt : ∀ v ∈ V, ∀ s, s ≤ k + 1 → pAlt q s ≤ (puncture D V v s).card)
    (hIH : ∀ s, 1 ≤ s → s ≤ k + 1 →
      (q + 1) * s - shift - layerFanCount D V q L s ≤ ((Icc 1 s).biUnion L).card)
    (hL1ne : (L 1).Nonempty)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hcert : cCheckO1LimRS useLin q kRef lim d = true) :
    (q + 1) * (k + 2) - shift - layerFanCount D V q L (k + 2) ≤ ((Icc 1 (k + 2)).biUnion L).card := by
  classical
  unfold cCheckO1LimRS at hcert
  simp only [gcForceNat_eq, gble_eq_decide, gcNatMax_eq] at hcert
  by_cases hd2 : 2 ≤ d
  · by_cases hdq : d ≤ q
    · simp only [hd2, hdq, decide_true, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcert
      set m0 := if useLin = true then cDpLinPAlt q d (q - kRef) 0
        else cDpRaw q d (q - kRef) (q + 1 - d) 1 q q false 0
      by_cases hm0 : max (d * d + 3) (d + 3 * q + 3) ≤ m0
      · simp only [hm0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
        have ha_ge : q - kRef ≤ q - k := by omega
        have hm0_le_M0 : m0 ≤ dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) 0 := by
          have h1 : m0 ≤ dpMonoSubdiag q (q + 1) d (q - kRef) (pAlt q) 0 := by
            dsimp only [m0]
            cases useLin with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact (cDpRaw_pAlt_eq_dpRawSubdiag (by omega) (by omega)).le
            | true =>
              simp only [↓reduceIte]
              exact cDpLinPAlt_le_dpRawSubdiag q d (q - kRef) 0
          exact h1.trans (gdpMonoSubdiag_mono_a ha_ge 0 (by omega))
        have hscan := cO1LazyRS_sound useLin (by omega : d ≤ q + 1) (by omega : q - kRef ≤ 2 * q)
          lim 1 0 0 0 false false le_rfl (fun _ => rfl) (by omega) (by simp) (by simp) hcert
        obtain ⟨t1, ht1_lo, ht1_hi, hcond1⟩ := hscan.1.resolve_left (by decide)
        obtain ⟨z1, hz1_lo, hz1_hi, hcond2⟩ := hscan.2.resolve_left (by decide)
        have hM_le : ∀ n ≤ lim,
            ∑ i ∈ Finset.range n, dpMonoSubdiag q (q + 1) d (q - kRef) (pAlt q) i ≤
            ∑ i ∈ Finset.range n, dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i := by
          intro n hn
          refine sum_le_sum fun i hi =>
            gdpMonoSubdiag_mono_a ha_ge i (by rw [mem_range] at hi; omega)
        have hcond1' : 2 * q * q * t1 * ((∑ i ∈ Finset.range t1, pAlt q i) + t1 * (d * d + 1)) +
            q * t1 * (q + 1) * k * (2 * q + k + 1) + 2 * (q + 1) * (q + 1) * k * k <
            2 * q * q * t1 * (∑ i ∈ Finset.range t1, dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i) := by
          have hm1 : q * t1 * (q + 1) * k * (2 * q + k + 1) ≤
              q * t1 * (q + 1) * kRef * (2 * q + kRef + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hkRef) (by omega)
          have hm2 : 2 * (q + 1) * (q + 1) * k * k ≤ 2 * (q + 1) * (q + 1) * kRef * kRef :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hkRef) hkRef
          have hm3 := Nat.mul_le_mul_left (2 * q * q * t1) (hM_le t1 (by omega))
          omega
        have hcond2' : 2 * q * ((∑ i ∈ Finset.range z1, pAlt q i) + z1 * (d + q + 2)) +
            (q + 1) * k * (6 * q + k + 1) <
            2 * q * (∑ i ∈ Finset.range z1, dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i) := by
          have hm1 : (q + 1) * k * (6 * q + k + 1) ≤ (q + 1) * kRef * (6 * q + kRef + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hkRef) (by omega)
          have hm2 := Nat.mul_le_mul_left (2 * q) (hM_le z1 (by omega))
          omega
        -- Run the exact Root-Stratified `RelV` contradiction!
        set fc := layerFanCount D V q L
        have hfc_k2 : fc (k + 2) = fc (k + 1) := layerFanCount_succ_of_not_fan D V q L (by omega) noPairFan
        rw [hfc_k2]
        have hS_step : ∀ m, 1 ≤ m → m ≤ k + 1 →
            ((Icc 1 (m + 1)).biUnion L).card = ((Icc 1 m).biUnion L).card + (L (m + 1)).card := by
          intro m hm1 hmk
          have heq : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext i; simp only [mem_Icc, mem_insert]; omega
          have hdisj_m : Disjoint (L (m + 1)) ((Icc 1 m).biUnion L) :=
            disjoint_right.mpr fun y hy hyN => by
              obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
              exact disjoint_left.mp (disj (m + 1) i (by omega) (by omega) (mem_Icc.mp hi).1
                (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hyN hyi
          rw [heq, biUnion_insert, card_union_of_disjoint hdisj_m]; omega
        by_contra! hfail
        have hfc_k1_le : fc (k + 1) ≤ (k + 1) / 2 := layerFanCount_le_half D V q L (k + 1)
        have hfc_k_le : fc k ≤ k / 2 := layerFanCount_le_half D V q L k
        have hfc_mono : ∀ j, j < k → fc j ≤ fc (j + 1) ∧ fc (j + 1) ≤ fc j + 1 := by
          intro j hjk
          rcases Nat.eq_zero_or_pos j with rfl | hj1
          · dsimp only [fc]; rw [layerFanCount_zero, layerFanCount_one]; omega
          · by_cases hf : IsCompleteFan D V q (L j) (L (j + 1))
            · have := layerFanCount_succ_of_fan D V q L hj1 hf; dsimp only [fc]; omega
            · have := layerFanCount_succ_of_not_fan D V q L hj1 hf; dsimp only [fc]; omega
        set dTop := if IsCompleteFan D V q (L k) (L (k + 1)) then 1 else 0
        have hdTop_le : dTop ≤ 1 := by dsimp only [dTop]; split_ifs <;> omega
        have hfc_top : fc (k + 1) = fc k + dTop := by
          dsimp only [dTop]
          by_cases hf : IsCompleteFan D V q (L k) (L (k + 1))
          · rw [ite_eq_left hf]; exact layerFanCount_succ_of_fan D V q L hk1 hf
          · rw [ite_eq_right hf, add_zero]; exact layerFanCount_succ_of_not_fan D V q L hk1 hf
        let P_root : ℕ → ℕ := fun j => if j = 0 then 0 else (q + 1) * j - shift - fc j
        have hIH_k1 := hIH (k + 1) (by omega) le_rfl
        have hIH_k := hIH k hk1 (by omega)
        set e := ((Icc 1 (k + 1)).biUnion L).card - ((q + 1) * (k + 1) - shift - fc (k + 1))
        have hSk2_eq : ((Icc 1 (k + 2)).biUnion L).card = ((Icc 1 (k + 1)).biUnion L).card + (L (k + 2)).card :=
          hS_step (k + 1) (by omega) le_rfl
        have hsub_le_k1 : shift + fc (k + 1) ≤ (q + 1) * (k + 1) := by
          have : fc (k + 1) ≤ k + 1 := by omega
          nlinarith only [hq9, hshift, this]
        have hsub_le_k : shift + fc k ≤ (q + 1) * k := by
          have : fc k ≤ k := by omega
          nlinarith only [hq9, hshift, hk1, this]
        have hmul_k1 : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
        have hmul_k : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
        have hshort : (L (k + 2)).card + e < q + 1 := by omega
        have he : e ≤ q := by omega
        set U := (Icc 1 k).biUnion L
        set N := L (k + 1)
        have hPk_eq : P_root k = (q + 1) * k - shift - fc k := by dsimp only [P_root]; rw [ite_eq_right (by omega)]
        set x := U.card - P_root k
        have hUcard : U.card = P_root k + x := by dsimp only [x]; omega
        have hNcard : N.card + x = (q + 1 - dTop) + e := by
          have hstep_k : ((Icc 1 (k + 1)).biUnion L).card = U.card + N.card := hS_step k hk1 (by omega)
          omega
        have hNpos : 1 ≤ N.card := by
          by_contra h0
          have hN0 : N = ∅ := card_eq_zero.mp (by omega)
          have hUV : U ⊆ V := fun v hv => by
            obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
            exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
          have hdeg_U : ∀ v ∈ U, q ≤ (outN D U v).card := by
            intro v hv
            have hsub : outN D V v ⊆ outN D U v := by
              intro y hy
              obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
              obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
              by_cases hak : a ≤ k
              · exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩, (mem_outN.mp hy).2⟩
              · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
                have hyN : y ∈ N := show y ∈ L (k + 1) from haeq ▸ hya
                rw [hN0] at hyN; exact absurd hyN (notMem_empty y)
            have := reg v (hUV hv); have := card_le_card hsub; omega
          have hUne : U.Nonempty := hL1ne.mono (subset_biUnion_of_mem L (mem_Icc.mpr ⟨le_rfl, hk1⟩))
          have hbig := above_diagonal_all (q := q) (r := q) le_rfl D U hUne hdeg_U (free.mono_set hUV)
          have hUle : U.card ≤ (q + 1) * (k + 1) + e := by have := hS_step k hk1 (by omega); omega
          have hk2q : 2 * (k + 1) ≤ q := by omega
          nlinarith only [hbig, hUle, he, hk2q, hq9]
        have hN2q1 : N.card ≤ 2 * q + 1 := by omega
        have hnq : N.card ≤ q * q := by nlinarith only [hN2q1, hq9]
        have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card = q + 1) := by
          by_cases he0 : e = 0
          · by_cases hNq : N.card ≤ q
            · left; rw [Nat.div_eq_of_lt (by omega)]; omega
            · right; exact ⟨he0, by omega⟩
          · left
            by_cases he1 : e = 1
            · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
            · have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
        have hPalt_mono : ∀ s, pAlt q s ≤ pAlt q (s + 1) := fun s => by
          unfold pAlt
          have : (q + 1) * (s + 1) = (q + 1) * s + (q + 1) := by ring
          omega
        have hrel := closed_layer_relV_sum_noPairFan (L := L) (q := q) (k := k) (b := k) (loss := e)
          (P := pAlt q) (ds := [d]) free (by omega) hk1 hk1 le_rfl (by omega) sub disj stepL
          (fun v hv => (reg v hv).ge) noPairFan hPalt_mono low_pAlt hshort hNpos hnq hsafe_or
          (by intro d' hd'; rw [List.mem_singleton.mp hd']; exact ⟨hd2, hdq⟩)
        have habel := abel_antitone_lower (L := L) (P := P_root)
          (g := gSubdiag q (q + 1) k k N.card e (pAlt q) [d]) (k := k) (x := x)
          hk1 (by simp [P_root])
          (fun a ha b hb hne => disj a b (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
            (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega) hne)
          (fun j hj1 hjk => by dsimp only [P_root]; rw [ite_eq_right (by omega)]; exact hIH j hj1 (by omega))
          hUcard (fun j _ hjk => gSubdiag_antitone_j hPalt_mono (by omega) (by omega))
        let g := gSubdiag q (q + 1) k k N.card e (pAlt q) [d]
        let f : ℕ → ℤ := fun j => g j - 2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))
        have hf_sum : (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) + (x : ℤ) * f k ≤
            ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) +
              (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) := by
          have hsplit : (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * g j) + (x : ℤ) * g k =
              ((∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) + (x : ℤ) * f k) +
              ((∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
                (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ)))) +
                (x : ℤ) * (2 * ((((q + 1 : ℕ) : ℤ)) - (N.card : ℤ)))) := by
            have h1 : ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * g j =
                (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) +
                ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
                  (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))) := by
              rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => by dsimp only [f]; ring
            have h2 : g k = f k + 2 * ((((q + 1 : ℕ) : ℤ)) - (N.card : ℤ)) := by
              dsimp only [f]; rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]; ring
            rw [h1, h2]; ring
          have hrhs := rootStrat_abel_rhs_sharp (by omega) hk1 (by omega) hshift hdTop_le
            (layerFanCount_zero D V q L) hfc_mono hfc_k_le hNcard
          dsimp only at hrhs hrel
          have hUZ : (U.card : ℤ) = (P_root k : ℤ) + (x : ℤ) := by exact_mod_cast hUcard
          rw [hUZ] at hrel
          linarith only [hrel, habel, hsplit, hrhs]
        -- Pointwise bounds on `f j + (k - j + 1)`!
        have hell_ge : ∀ j ∈ Icc 1 k,
            ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (((k - j + 1) / 2 : ℕ) : ℤ) - (N.card : ℤ)) ≤
              (ellSubdiag (q + 1) k k N.card e (pAlt q) j : ℤ) := by
          intro j hj
          obtain ⟨_, hjk⟩ := mem_Icc.mp hj
          set s := k - j with hs
          unfold ellSubdiag; rw [← hs, ite_eq_right (by omega : ¬ k ≤ s)]
          have hpAlt_def : ∀ m, (pAlt q m : ℤ) = (((q + 1) * m : ℕ) : ℤ) - ((m / 2 : ℕ) : ℤ) := by
            intro m; unfold pAlt
            have hle : m / 2 ≤ (q + 1) * m := by nlinarith only [Nat.div_le_self m 2]
            rw [Nat.cast_sub hle]
          split_ifs
          · by_cases hle : N.card ≤ pAlt q (s + 1)
            · rw [Nat.cast_sub hle, hpAlt_def]
            · have hZ : (pAlt q (s + 1) : ℤ) ≤ (N.card : ℤ) := by exact_mod_cast (by omega : pAlt q (s + 1) ≤ N.card)
              rw [hpAlt_def] at hZ; omega
          · have hstep : pAlt q (s + 1) ≤ pAlt q (s + 2) + e + 1 - (q + 1) := by
              unfold pAlt
              have h1 : (q + 1) * (s + 2) = (q + 1) * (s + 1) + (q + 1) := by ring
              have h2 : (s + 2) / 2 ≤ (s + 1) / 2 + 1 := by omega
              have h3 : (s + 2) / 2 ≤ (q + 1) * (s + 2) := by nlinarith only [Nat.div_le_self (s + 2) 2]
              omega
            by_cases hle : N.card ≤ pAlt q (s + 2) + e + 1 - (q + 1)
            · rw [Nat.cast_sub hle]
              have hZ : (pAlt q (s + 1) : ℤ) ≤ ((pAlt q (s + 2) + e + 1 - (q + 1) : ℕ) : ℤ) := by exact_mod_cast hstep
              rw [hpAlt_def] at hZ; linarith only [hZ]
            · have hZ : (pAlt q (s + 1) : ℤ) ≤ (N.card : ℤ) := by exact_mod_cast (by omega : pAlt q (s + 1) ≤ N.card)
              rw [hpAlt_def] at hZ; omega
        have hf_nn : ∀ j ∈ Icc 1 k, (0 : ℤ) ≤ f j + ((k - j + 1 : ℕ) : ℤ) := by
          intro j hj
          have hell := hell_ge j hj
          have hhalf : 2 * (((k - j + 1) / 2 : ℕ) : ℤ) ≤ ((k - j + 1 : ℕ) : ℤ) := by
            exact_mod_cast (by omega : 2 * ((k - j + 1) / 2) ≤ k - j + 1)
          have hmax : (ellSubdiag (q + 1) k k N.card e (pAlt q) j : ℤ) ≤
              (max (ellSubdiag (q + 1) k k N.card e (pAlt q) j)
                   (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] j) : ℤ) := le_max_left _ _
          dsimp only [f, g, gSubdiag]
          rw [Nat.cast_add, Nat.cast_max]
          linarith only [hell, hhalf, hmax]
        have hNxZ : (N.card : ℤ) - ((q + 1 : ℕ) : ℤ) = (e : ℤ) - (x : ℤ) - (dTop : ℤ) := by
          have : (N.card : ℤ) + (x : ℤ) + (dTop : ℤ) = ((q + 1 : ℕ) : ℤ) + (e : ℤ) := by
            exact_mod_cast (by omega : N.card + x + dTop = (q + 1) + e)
          linarith only [this]
        have hf_dp : ∀ s < k,
            (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s : ℤ) - (pAlt q s : ℤ) -
              ((billSubdiag q (q + 1) e N.card d : ℤ) + (x : ℤ) - (e : ℤ)) ≤
              f (k - s) + ((s + 1 : ℕ) : ℤ) := by
          intro s hs
          have hkin : k - s ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, Nat.sub_le k s⟩
          have hsub : k - (k - s) = s := by omega
          have hell := hell_ge (k - s) hkin
          rw [hsub] at hell
          have hdm : (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s : ℤ) -
              (billSubdiag q (q + 1) e N.card d : ℤ) ≤
              (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] (k - s) : ℤ) := by
            simp only [deltaMaxSubdiag, deltaSubdiag, List.foldl_cons, List.foldl_nil, hsub, Nat.zero_max]
            omega
          have hmax : (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] (k - s) : ℤ) ≤
              (max (ellSubdiag (q + 1) k k N.card e (pAlt q) (k - s))
                   (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] (k - s)) : ℤ) := le_max_right _ _
          have hpAlt_s : (pAlt q s : ℤ) = (((q + 1) * s : ℕ) : ℤ) - ((s / 2 : ℕ) : ℤ) := by
            unfold pAlt
            have hle : s / 2 ≤ (q + 1) * s := by nlinarith only [Nat.div_le_self s 2]
            rw [Nat.cast_sub hle]
          have hmul_s : (((q + 1) * (s + 1) : ℕ) : ℤ) = (((q + 1) * s : ℕ) : ℤ) + ((q + 1 : ℕ) : ℤ) := by
            push_cast; ring
          have hdiv_id : ((s + 1 : ℕ) : ℤ) - 1 - (((s + 1) / 2 : ℕ) : ℤ) = ((s / 2 : ℕ) : ℤ) := by
            have : s / 2 + (s + 1) / 2 = s := by omega
            have hZ : ((s / 2 : ℕ) : ℤ) + (((s + 1) / 2 : ℕ) : ℤ) = (s : ℤ) := by exact_mod_cast this
            rw [Nat.cast_add, Nat.cast_one]; linarith only [hZ]
          have hdTopZ : (dTop : ℤ) ≤ 1 := by exact_mod_cast hdTop_le
          dsimp only [f, g, gSubdiag]
          rw [hsub, Nat.cast_add, Nat.cast_max]
          linarith only [hell, hdm, hmax, hNxZ, hpAlt_s, hmul_s, hdiv_id, hdTopZ]
        -- Universal bill shift bound via `x' = x + dTop`!
        set x' := x + dTop
        have hNx' : N.card + x' = (q + 1) + e := by dsimp only [x']; omega
        have hbill_raw := billSubdiag_p0_le (q := q) (d := d) (e := e) (nCard := N.card) (x := x')
          hd2 hdq he hNx' hNpos
        have hbill : (billSubdiag q (q + 1) e N.card d : ℤ) + (x : ℤ) - (e : ℤ) ≤
            ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) := by
          have hxle : (x : ℤ) ≤ (x' : ℤ) := by exact_mod_cast (by dsimp only [x']; omega : x ≤ x')
          linarith only [hbill_raw, hxle]
        -- Check `hx_end` using `m0 ≥ max (d^2 + 3) (d + 3*q + 3)`!
        have hx_end : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) ≤
            (x : ℤ) * f k := by
          have hfk_dp := hf_dp 0 (by omega)
          rw [Nat.sub_zero, pAlt_zero] at hfk_dp
          have hM0_Z : ((max (d * d + 3) (d + 3 * q + 3) : ℕ) : ℤ) ≤
              (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) 0 : ℤ) :=
            Nat.cast_le.mpr (hm0.trans hm0_le_M0)
          have hfk_ge : (x : ℤ) - 1 + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) ≤ f k := by
            have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast he
            have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
            have hd0 : (0 : ℤ) ≤ (dTop : ℤ) := Nat.cast_nonneg dTop
            by_cases hm : d + q + 2 ≤ d * d - e * e + 1
            · rw [max_eq_left hm] at hbill
              have hed : e ≤ d := by
                by_contra hgt
                have : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
                omega
              have hsq : e * e ≤ d * d := Nat.mul_le_mul hed hed
              have h1 : ((d * d - e * e + 1 : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e + 1 := by
                rw [Nat.cast_add, Nat.cast_sub hsq]; push_cast; ring
              have hM1 : ((d * d + 3 : ℕ) : ℤ) ≤ (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) 0 : ℤ) :=
                (Nat.cast_le.mpr (le_max_left _ _)).trans hM0_Z
              rw [h1] at hbill; push_cast at hfk_dp hM1 hNxZ ⊢
              nlinarith only [hfk_dp, hbill, hM1, hNxZ, hx0, hd0, sq_nonneg ((e : ℤ) - 1)]
            · rw [max_eq_right (by omega)] at hbill
              have hM2 : ((d + 3 * q + 3 : ℕ) : ℤ) ≤ (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) 0 : ℤ) :=
                (Nat.cast_le.mpr (le_max_right _ _)).trans hM0_Z
              push_cast at hfk_dp hbill hM2 hNxZ ⊢
              linarith only [hfk_dp, hbill, hM2, hNxZ, heZ, hx0, hd0]
          have h4 := mul_nonneg (Nat.cast_nonneg x) (sub_nonneg.mpr hfk_ge)
          linarith only [h4]
        -- Step weight bounds `q ≤ dP_j ≤ q + 1` ⇒ `2 * q * ∑ (f j + (k - j + 1)) ≤ (q + 1) * k * (2 * q + k + 1 + 4 * e)`!
        have hstep_bounds : ∀ j ∈ Icc 1 k,
            (q : ℤ) ≤ (P_root j : ℤ) - (P_root (j - 1) : ℤ) ∧
            (P_root j : ℤ) - (P_root (j - 1) : ℤ) ≤ ((q + 1 : ℕ) : ℤ) := by
          intro j hj
          obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
          have hfc_le : ∀ m ≤ k, fc m ≤ m := by
            intro m hm; induction m with
            | zero => simp [fc, layerFanCount_zero]
            | succ m ih => have := (hfc_mono m (by omega)).2; have := ih (by omega); omega
          have hP_eq : ∀ m, 1 ≤ m → m ≤ k → (P_root m : ℤ) = ((q + 1 : ℕ) : ℤ) * (m : ℤ) - (shift : ℤ) - (fc m : ℤ) := by
            intro m hm1 hmk; dsimp only [P_root]; rw [ite_eq_right (by omega)]
            have h1 : shift + fc m ≤ (q + 1) * m := by have := hfc_le m hmk; nlinarith only [hq9, hshift, hm1, this]
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          rw [hP_eq j hj1 hjk]
          by_cases hj1eq : j = 1
          · subst hj1eq; simp only [P_root, Nat.sub_self, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.cast_one, mul_one]
            have hfc1 : fc 1 = 0 := layerFanCount_one D V q L
            rw [hfc1]; push_cast; omega
          · rw [hP_eq (j - 1) (by omega) (by omega)]
            have hm' := hfc_mono (j - 1) (by omega)
            rw [show j - 1 + 1 = j by omega] at hm'
            have h1 : (fc (j - 1) : ℤ) ≤ (fc j : ℤ) := by exact_mod_cast hm'.1
            have h2 : (fc j : ℤ) ≤ (fc (j - 1) : ℤ) + 1 := by exact_mod_cast hm'.2
            have hjZ : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
            rw [hjZ]; push_cast; constructor <;> linarith
        have htri : 2 * (∑ j ∈ Icc 1 k, ((k - j + 1 : ℕ) : ℤ)) = (k : ℤ) * ((k : ℤ) + 1) := by
          have hnat : 2 * (∑ j ∈ Icc 1 k, (k - j + 1)) = k * (k + 1) := by
            clear * -
            induction k with
            | zero => simp
            | succ k ih =>
              rw [sum_Icc_succ_top (by omega)]
              have hshift' : ∑ j ∈ Icc 1 k, (k + 1 - j + 1) = (∑ j ∈ Icc 1 k, (k - j + 1)) + k := by
                have : ∑ j ∈ Icc 1 k, (k + 1 - j + 1) = ∑ j ∈ Icc 1 k, ((k - j + 1) + 1) :=
                  sum_congr rfl fun j hj => by have := (mem_Icc.mp hj).2; omega
                rw [this, sum_add_distrib, sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, smul_eq_mul, mul_one]
              rw [hshift', Nat.sub_self, Nat.zero_add]; linarith
          exact_mod_cast hnat
        have hS_upper : 2 * (q : ℤ) * (∑ j ∈ Icc 1 k, (f j + ((k - j + 1 : ℕ) : ℤ))) ≤
            ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (2 * (q : ℤ) + (k : ℤ) + 1 + 4 * (e : ℤ)) := by
          have h1 : (q : ℤ) * (∑ j ∈ Icc 1 k, (f j + ((k - j + 1 : ℕ) : ℤ))) ≤
              (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) +
              ((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, ((k - j + 1 : ℕ) : ℤ)) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_le_sum fun j hj => ?_
            have ⟨hlo, hhi⟩ := hstep_bounds j hj
            have ha := mul_le_mul_of_nonneg_right hlo (hf_nn j hj)
            have hb := mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg (k - j + 1))
            linarith only [ha, hb]
          have h2 : 2 * (((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, ((k - j + 1 : ℕ) : ℤ))) =
              ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((k : ℤ) + 1) := by
            calc _ = ((q + 1 : ℕ) : ℤ) * (2 * (∑ j ∈ Icc 1 k, ((k - j + 1 : ℕ) : ℤ))) := by ring
              _ = ((q + 1 : ℕ) : ℤ) * ((k : ℤ) * ((k : ℤ) + 1)) := by rw [htri]
              _ = _ := by ring
          linarith only [h1, h2, hf_sum, hx_end]
        have htail_sub : ∀ m, 1 ≤ m → m ≤ k →
            ∑ s ∈ Finset.range m, (f (k - s) + ((s + 1 : ℕ) : ℤ)) ≤
              ∑ j ∈ Icc 1 k, (f j + ((k - j + 1 : ℕ) : ℤ)) := by
          intro m _ hmk
          have hbij : ∑ s ∈ Finset.range m, (f (k - s) + ((s + 1 : ℕ) : ℤ)) =
              ∑ j ∈ Icc (k - m + 1) k, (f j + ((k - j + 1 : ℕ) : ℤ)) := by
            refine sum_bij (fun s _ => k - s) ?_ ?_ ?_ ?_
            · intro s hs; rw [mem_range] at hs; rw [mem_Icc]; omega
            · intro s1 hs1 s2 hs2 heq; rw [mem_range] at hs1 hs2; omega
            · intro j hj; obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj; exact ⟨k - j, mem_range.mpr (by omega), by omega⟩
            · intro s hs; rw [mem_range] at hs; rw [show k - (k - s) = s by omega]
          rw [hbij]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ => hf_nn j hj
          intro j hj; exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩
        -- Split on the two bill branches and discharge directly via `hcond1'` / `hcond2'`!
        by_cases hcase : d + q + 2 ≤ d * d - e * e + 1
        · rw [max_eq_left hcase] at hbill
          have hed : e ≤ d := by
            by_contra hgt
            have : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
            omega
          have hsq : e * e ≤ d * d := Nat.mul_le_mul hed hed
          have hbillZ : (billSubdiag q (q + 1) e N.card d : ℤ) + (x : ℤ) - (e : ℤ) ≤
              (d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hsq] at hbill; push_cast at hbill; linarith only [hbill]
          have hsum_lb : (∑ s ∈ Finset.range t1, (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s : ℤ)) -
              (∑ s ∈ Finset.range t1, (pAlt q s : ℤ)) -
              (t1 : ℤ) * ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1) ≤
              ∑ j ∈ Icc 1 k, (f j + ((k - j + 1 : ℕ) : ℤ)) := by
            have h1 : ∑ s ∈ Finset.range t1,
                ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s : ℤ) - (pAlt q s : ℤ) -
                  ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1)) ≤
                ∑ s ∈ Finset.range t1, (f (k - s) + ((s + 1 : ℕ) : ℤ)) :=
              sum_le_sum fun s hs => by
                have := hf_dp s (by rw [mem_range] at hs; omega)
                linarith only [this, hbillZ]
            simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h1
            exact h1.trans (htail_sub t1 ht1_lo (by omega))
          have hcomb := (mul_le_mul_of_nonneg_left hsum_lb (show (0 : ℤ) ≤ 2 * (q : ℤ) by positivity)).trans hS_upper
          have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℤ) ≤ (q : ℤ) * (t1 : ℤ) by positivity)
          have hcond1Z : 2 * (q : ℤ) * (q : ℤ) * (t1 : ℤ) *
              ((∑ i ∈ Finset.range t1, (pAlt q i : ℤ)) + (t1 : ℤ) * ((d : ℤ) * (d : ℤ) + 1)) +
              (q : ℤ) * (t1 : ℤ) * ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (2 * (q : ℤ) + (k : ℤ) + 1) +
              2 * ((q + 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (k : ℤ) <
              2 * (q : ℤ) * (q : ℤ) * (t1 : ℤ) *
                (∑ i ∈ Finset.range t1, (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ)) := by
            have hc := Nat.cast_lt (α := ℤ).mpr hcond1'
            push_cast at hc ⊢; linarith only [hc]
          have hsq0 : (0 : ℤ) ≤ 2 * ((q : ℤ) * (t1 : ℤ) * (e : ℤ) - ((q + 1 : ℕ) : ℤ) * (k : ℤ)) ^ 2 := by positivity
          linarith only [hmul, hcond1Z, hsq0]
        · rw [max_eq_right (by omega)] at hbill
          have hbillZ : (billSubdiag q (q + 1) e N.card d : ℤ) + (x : ℤ) - (e : ℤ) ≤
              (d : ℤ) + (q : ℤ) + 2 := by push_cast at hbill; linarith only [hbill]
          have hsum_lb : (∑ s ∈ Finset.range z1, (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s : ℤ)) -
              (∑ s ∈ Finset.range z1, (pAlt q s : ℤ)) - (z1 : ℤ) * ((d : ℤ) + (q : ℤ) + 2) ≤
              ∑ j ∈ Icc 1 k, (f j + ((k - j + 1 : ℕ) : ℤ)) := by
            have h1 : ∑ s ∈ Finset.range z1,
                ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s : ℤ) - (pAlt q s : ℤ) -
                  ((d : ℤ) + (q : ℤ) + 2)) ≤
                ∑ s ∈ Finset.range z1, (f (k - s) + ((s + 1 : ℕ) : ℤ)) :=
              sum_le_sum fun s hs => by
                have := hf_dp s (by rw [mem_range] at hs; omega)
                linarith only [this, hbillZ]
            simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h1
            exact h1.trans (htail_sub z1 hz1_lo (by omega))
          have hcomb := (mul_le_mul_of_nonneg_left hsum_lb (show (0 : ℤ) ≤ 2 * (q : ℤ) by positivity)).trans hS_upper
          have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast he
          have hecap : ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (2 * (q : ℤ) + (k : ℤ) + 1 + 4 * (e : ℤ)) ≤
              ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (6 * (q : ℤ) + (k : ℤ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [heZ]) (by positivity)
          have hcond2Z : 2 * (q : ℤ) * ((∑ i ∈ Finset.range z1, (pAlt q i : ℤ)) + (z1 : ℤ) * ((d : ℤ) + (q : ℤ) + 2)) +
              ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (6 * (q : ℤ) + (k : ℤ) + 1) <
              2 * (q : ℤ) * (∑ i ∈ Finset.range z1, (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ)) := by
            have hc := Nat.cast_lt (α := ℤ).mpr hcond2'
            push_cast at hc ⊢; linarith only [hc]
          linarith only [hcomb, hecap, hcond2Z]
      · simp only [hm0, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hcert
    · simp only [hd2, hdq, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_or,
        ↓reduceIte, Bool.false_eq_true] at hcert
  · simp only [hd2, decide_false, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true] at hcert

/-- **Tier 0A/0B Root-Stratified Layer Floor (`88 ≤ q ≤ 363`, ANY closed layer sequence `L`, `shift ≤ 1`):**
Direct finite counterpart of `RootStratifiedAllQ.rootStrat_floor_ge_364`, powered by
`cert_tier0A_112_363` / `cert_tier0B_88_111` + `BiregularAllQ.pAlt_all_ge_9`! -/
theorem rootStrat_floor_of_fastRS {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {useLin : Bool} {q shift : ℕ}
    (hq9 : 9 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ q - q / 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q - q / 2 → 1 ≤ j → j ≤ q - q / 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i < q - q / 2 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1 : q + 1 - shift ≤ (L 1).card)
    (hL12 : 2 * (q + 1) - shift - layerFanCount D V q L 2 ≤ ((Icc 1 2).biUnion L).card)
    (hcert : cCheckQFastRS useLin q = true) :
    ∀ s, 1 ≤ s → s ≤ q - q / 2 →
      (q + 1) * s - shift - layerFanCount D V q L s ≤ ((Icc 1 s).biUnion L).card := by
  have hlow_pAlt : ∀ v ∈ V, ∀ s, s ≤ q - q / 2 → pAlt q s ≤ (puncture D V v s).card := fun v hv s hs =>
    pAlt_all_ge_9 hq9 free reg s hs v hv
  have hL1ne : (L 1).Nonempty := card_pos.mp (by omega)
  unfold cCheckQFastRS at hcert
  simp only [gcForceNat_eq, gblt_eq_decide] at hcert
  set kMax := q - q / 2 - 2
  set kLo := cLowDepthEndRS q kMax
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs1 hsq
    by_cases hs2 : s ≤ 2
    · rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
      · rw [Icc_self, singleton_biUnion, Nat.mul_one, layerFanCount_one, Nat.sub_zero]; exact hL1
      · rw [Nat.mul_comm (q + 1) 2]; exact hL12
    · obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hIH : ∀ m, 1 ≤ m → m ≤ k + 1 →
          (q + 1) * m - shift - layerFanCount D V q L m ≤ ((Icc 1 m).biUnion L).card :=
        fun m hm1 hmk => ih m (by omega) hm1 (by omega)
      have hS_step : ∀ m, 1 ≤ m → m ≤ k + 1 →
          ((Icc 1 (m + 1)).biUnion L).card = ((Icc 1 m).biUnion L).card + (L (m + 1)).card := by
        intro m hm1 hmk
        have heq : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext i; simp only [mem_Icc, mem_insert]; omega
        have hdisj_m : Disjoint (L (m + 1)) ((Icc 1 m).biUnion L) :=
          disjoint_right.mpr fun y hy hyN => by
            obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
            exact disjoint_left.mp (disj (m + 1) i (by omega) (by omega) (mem_Icc.mp hi).1
              (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hyN hyi
        rw [heq, biUnion_insert, card_union_of_disjoint hdisj_m]; omega
      by_cases hfan : IsCompleteFan D V q (L (k + 1)) (L (k + 2))
      · have hfc := layerFanCount_succ_of_fan D V q L (s := k + 1) (by omega) hfan
        have hT := hfan.2.2.2.2.1
        have hprev := hIH (k + 1) (by omega) le_rfl
        have hstep := hS_step (k + 1) (by omega) le_rfl
        have hmul : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
        have hfc_le : layerFanCount D V q L (k + 1) ≤ (k + 1) / 2 := layerFanCount_le_half D V q L (k + 1)
        have hsub_le : shift + layerFanCount D V q L (k + 1) ≤ (q + 1) * (k + 1) := by
          have : layerFanCount D V q L (k + 1) ≤ k + 1 := by omega
          nlinarith only [hq9, hshift, this]
        have hk2_eq : k + 1 + 1 = k + 2 := by omega
        rw [hk2_eq] at hstep hfc
        omega
      · by_cases hlowk : k < kLo
        · set fc := layerFanCount D V q L
          have hfc_k2 : fc (k + 2) = fc (k + 1) := layerFanCount_succ_of_not_fan D V q L (by omega) hfan
          rw [hfc_k2]
          by_contra! hfail
          let _ : Decidable (IsCompleteFan D V q (L k) (L (k + 1))) := Classical.propDecidable _
          set dTop := if IsCompleteFan D V q (L k) (L (k + 1)) then 1 else 0
          have hdTop_le : dTop ≤ 1 := by dsimp only [dTop]; split_ifs <;> omega
          have hfc_top : fc (k + 1) = fc k + dTop := by
            dsimp only [dTop]
            by_cases hf : IsCompleteFan D V q (L k) (L (k + 1))
            · rw [ite_eq_left hf]; exact layerFanCount_succ_of_fan D V q L hk1 hf
            · rw [ite_eq_right hf, add_zero]; exact layerFanCount_succ_of_not_fan D V q L hk1 hf
          have hfc_k1_le : fc (k + 1) ≤ (k + 1) / 2 := layerFanCount_le_half D V q L (k + 1)
          have hfc_k_le : fc k ≤ k / 2 := layerFanCount_le_half D V q L k
          have hIH_k1 := hIH (k + 1) (by omega) le_rfl
          have hIH_k := hIH k hk1 (by omega)
          set U := (Icc 1 k).biUnion L
          set N := L (k + 1)
          set e := ((Icc 1 (k + 1)).biUnion L).card - ((q + 1) * (k + 1) - shift - fc (k + 1))
          set x := U.card - ((q + 1) * k - shift - fc k)
          have hmul_k1 : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
          have hmul_k : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
          have hsub_le_k1 : shift + fc (k + 1) ≤ (q + 1) * (k + 1) := by
            have : fc (k + 1) ≤ k + 1 := by omega
            nlinarith only [hq9, hshift, this]
          have hsub_le_k : shift + fc k ≤ (q + 1) * k := by
            have : fc k ≤ k := by omega
            nlinarith only [hq9, hshift, hk1, this]
          have hSk2 := hS_step (k + 1) (by omega) le_rfl
          have hSk1 := hS_step k hk1 (by omega)
          have hk2_eq : k + 1 + 1 = k + 2 := by omega
          rw [hk2_eq] at hSk2
          have he_eq : ((q + 1) * (k + 1) - shift - layerFanCount D V q L (k + 1)) + e =
              ((Icc 1 (k + 1)).biUnion L).card := by
            dsimp only [e, fc]; exact Nat.add_sub_of_le hIH_k1
          have hx_eq : ((q + 1) * k - shift - layerFanCount D V q L k) + x = U.card := by
            dsimp only [x, fc]; exact Nat.add_sub_of_le hIH_k
          have he : e ≤ q := by dsimp only [fc] at hfail hsub_le_k1; omega
          have hshort : (L (k + 2)).card + e < q + 1 := by dsimp only [fc] at hfail hsub_le_k1; omega
          have hNcard : N.card + x = (q + 1 - dTop) + e := by
            dsimp only [U, N] at hx_eq ⊢; dsimp only [fc] at hfc_top hsub_le_k1 hsub_le_k; omega
          have hNpos : 1 ≤ N.card := by
            by_contra h0
            have hN0 : N = ∅ := card_eq_zero.mp (by omega)
            have hUV : U ⊆ V := fun v hv => by
              obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
              exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
            have hdeg_U : ∀ v ∈ U, q ≤ (outN D U v).card := fun v hv => by
              have hsub : outN D V v ⊆ outN D U v := fun y hy => by
                obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
                obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
                by_cases hak : a ≤ k
                · exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩, (mem_outN.mp hy).2⟩
                · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
                  have hyN : y ∈ N := show y ∈ L (k + 1) from haeq ▸ hya
                  rw [hN0] at hyN; exact absurd hyN (notMem_empty y)
              have := reg v (hUV hv); have := card_le_card hsub; omega
            have hUne : U.Nonempty := hL1ne.mono (subset_biUnion_of_mem L (mem_Icc.mpr ⟨le_rfl, hk1⟩))
            have hbig := above_diagonal_all (q := q) (r := q) le_rfl D U hUne hdeg_U (free.mono_set hUV)
            have hUle : U.card ≤ (q + 1) * (k + 1) + e := by omega
            have hk2q : 2 * (k + 1) ≤ q := by omega
            nlinarith only [hbig, hUle, he, hk2q, hq9]
          have hN2q1 : N.card ≤ 2 * q + 1 := by omega
          have hnq : N.card ≤ q * q := by nlinarith only [hN2q1, hq9]
          have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card = q + 1) := by
            by_cases he0 : e = 0
            · by_cases hNq : N.card ≤ q
              · left; rw [Nat.div_eq_of_lt (by omega)]; omega
              · right; exact ⟨he0, by omega⟩
            · left
              by_cases he1 : e = 1
              · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
              · have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
          have hlowCert : cCheckLowDepthRS q k = true := cLowDepthEndRS_sound q kMax k hk1 hlowk
          have hbud0 := cCheckLowDepthRS_implies (by omega) he hNpos (by omega : N.card + x ≤ (q + 1) + e) hlowCert
          have hbud : U.card + billSubdiag q (q + 1) e N.card (q / 2) ≤ q * (q / 2) := by omega
          have hcontra := low_depth_noPairFan_layer_step free (by omega) hk1
            (fun i hi1 hik => sub i hi1 (by omega))
            (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
            (fun i hi1 hik => stepL i hi1 (by omega)) (fun v hv => (reg v hv).ge) hfan
            (by omega) (by omega) hNpos hnq hsafe_or hbud
          omega
        · have hk_le_kMax : k ≤ kMax := by dsimp only [kMax]; omega
          have hnotgt : ¬ kMax < kLo := by omega
          simp only [hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hcert
          rcases hcert with h1 | h2
          · exact cCheckO1LimRS_step hq9 free reg hk1 (by omega) hk_le_kMax rfl hshift
              (fun i hi1 hik => sub i hi1 (by omega))
              (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
              (fun i hi1 hik => stepL i hi1 (by omega))
              (fun v hv s hs => hlow_pAlt v hv s (by omega)) hIH hL1ne hfan h1
          · exact cCheckO1LimRS_step hq9 free reg hk1 (by omega) hk_le_kMax rfl hshift
              (fun i hi1 hik => sub i hi1 (by omega))
              (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
              (fun i hi1 hik => stepL i hi1 (by omega))
              (fun v hv s hs => hlow_pAlt v hv s (by omega)) hIH hL1ne hfan h2

private theorem walk_mono_digraph_gcs {D₁ D₂ : CH.Digraph} {W : Finset ℕ}
    (hsub : ∀ a b, D₁ a b = true → D₂ a b = true) :
    ∀ {u v m}, Walk D₁ W u v m → Walk D₂ W u v m
  | _, _, _, .refl u => .refl u
  | _, _, _, .step hv hxy w => .step hv (hsub _ _ hxy) (walk_mono_digraph_gcs hsub w)

/-- **Unconditional Non-Bi-Regular Order Theorem (`88 ≤ q ≤ 363`, Exact `(q + 1)`-Out-Regular):**
Powered by `cert_tier0A_112_363` (`112..363`) and `cert_tier0B_88_111` (`88..111`)! -/
theorem order_gt_subdiag1_88_363 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hlo : 88 ≤ q) (hhi : q ≤ 363)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    q * (q + 1) < V.card := by
  classical
  have hfloor_any : ∀ (L : ℕ → Finset ℕ) (shift : ℕ), shift ≤ 1 →
      (∀ i, 1 ≤ i → i ≤ q - q / 2 → L i ⊆ V) →
      (∀ i j, 1 ≤ i → i ≤ q - q / 2 → 1 ≤ j → j ≤ q - q / 2 → i ≠ j → Disjoint (L i) (L j)) →
      (∀ i, 1 ≤ i → i < q - q / 2 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) →
      q + 1 - shift ≤ (L 1).card →
      2 * (q + 1) - shift - layerFanCount D V q L 2 ≤ ((Icc 1 2).biUnion L).card →
      ∀ s, 1 ≤ s → s ≤ q - q / 2 →
        (q + 1) * s - shift - layerFanCount D V q L s ≤ ((Icc 1 s).biUnion L).card := by
    intro L shift hsh hsub hdisj hstep h1 h12
    by_cases h112 : 112 ≤ q
    · exact rootStrat_floor_of_fastRS (useLin := true) (by omega) free reg hsh hsub hdisj hstep h1 h12
        (cCheckRange_sound cert_tier0A_112_363 h112 (by omega))
    · exact rootStrat_floor_of_fastRS (useLin := false) (by omega) free reg hsh hsub hdisj hstep h1 h12
        (cCheckRange_sound cert_tier0B_88_111 hlo (by omega))
  set b := q / 2
  set b_hi := q - b
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b).card := by
    intro v hv
    have h1 : q + 1 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v b).card := card_le_card (puncture_mono (by omega))
    omega
  refine ballWalk_fan_potential_chdegAt (D := D) (V := V) (fanN := fanN D V q) (q := q)
    (by omega) ne free hppos ?_ ?_
  · -- Non-fan vertices `v ∉ fanN`: `L = bfs D V v`, `shift = 0`!
    intro v hv _
    set L := bfs D V v
    have hL1 : q + 1 - 0 ≤ (L 1).card := by
      dsimp only [L]; rw [bfs_one_eq_outN free (by omega) hv, reg v hv]; omega
    have hL12 : 2 * (q + 1) - 0 - layerFanCount D V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      have h1 : (L 1).card = q + 1 := by dsimp only [L]; rw [bfs_one_eq_outN free (by omega) hv, reg v hv]
      have h2 : (Icc 1 2).biUnion L = puncture D V v 2 := rfl
      have hcard2 : (puncture D V v 2).card = (L 1).card + (L 2).card := by
        rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
      rw [h2, hcard2]
      by_cases hf : IsCompleteFan D V q (L 1) (L 2)
      · have hfc2 := layerFanCount_succ_of_fan D V q L (s := 1) le_rfl hf
        rw [layerFanCount_one, Nat.zero_add] at hfc2
        rw [hfc2, hf.2.2.2.2.1]; omega
      · have hfc2 := layerFanCount_succ_of_not_fan D V q L (s := 1) le_rfl hf
        rw [layerFanCount_one] at hfc2
        rw [hfc2]
        have hL2ge : q + 1 ≤ (L 2).card := by
          by_contra hlt
          have hlt' : (bfs D V v 2).card < q + 1 := by dsimp only [L] at hlt; omega
          have hcf := (bfs2_lt_implies_completeFan (by omega) free hv reg hlt').1
          rw [← bfs_one_eq_outN free (by omega) hv] at hcf
          exact hf hcf
        omega
    have hfloor := hfloor_any L 0 (by decide)
      (fun i _ _ => bfs_sub hv i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
      (fun i hi1 hik x hx y hy => puncture_step (k := i) free hv (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
      hL1 hL12
    set c := layerFanCount D V q L b_hi
    have hc_le : c ≤ b_hi / 2 := layerFanCount_le_half D V q L b_hi
    have hcb_le : layerFanCount D V q L b ≤ c := by
      dsimp only [c, layerFanCount]
      refine card_le_card (filter_subset_filter _ ?_)
      intro i hi; exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩
    have hfb : (q + 1) * b - 0 - layerFanCount D V q L b ≤ (puncture D V v b).card :=
      hfloor b (by omega) (by omega)
    have hfhi : (q + 1) * b_hi - 0 - c ≤ (puncture D V v b_hi).card :=
      hfloor b_hi (by omega) le_rfl
    let F := (Icc 1 (b_hi - 1)).filter (fun i => IsCompleteFan D V q (L i) (L (i + 1)))
    have hFsub : F.biUnion L ⊆ puncture D V v b ∩ fanN D V q := by
      intro x hx
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hiI, hfan⟩ := mem_filter.mp hiF
      have hib : i ≤ b := by have := (mem_Icc.mp hiI).2; dsimp only [b, b_hi] at *; omega
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hiI).1, hib⟩, hxi⟩,
        mem_fanN_of_fan hfan hxi⟩
    have hFdisj : Set.PairwiseDisjoint (F : Set ℕ) L := fun i _ j _ hne => bfs_disj i j hne
    have hFcard : (F.biUnion L).card = (q + 1) * c := by
      rw [card_biUnion hFdisj]
      have hpt : ∀ i ∈ F, (L i).card = q + 1 := fun i hi => (mem_filter.mp hi).2.2.2.2.1
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, Nat.mul_comm]; rfl
    have hcap : (q + 1) * c ≤ (puncture D V v b ∩ fanN D V q).card := by
      rw [← hFcard]; exact card_le_card hFsub
    exact ⟨c, hc_le, hcap, by change (q + 1) * b - c ≤ (puncture D V v b).card; omega,
      by change (q + 1) * b_hi - c ≤ (puncture D V v b_hi).card; omega⟩
  · -- Fan vertices `w ∈ fanN`: `L = setLayer D V T₀`, `shift = 1` + `FanBudgetRelV.fan_vertex_ball_lower`!
    intro w _ hwf
    obtain ⟨_, N₀, T₀, hfan, hwN⟩ := mem_fanN.mp hwf
    set L := setLayer D V T₀
    have hL1 : q + 1 - 1 ≤ (L 1).card := by rw [setLayer_base_one hfan]; omega
    have hL12 : 2 * (q + 1) - 1 - layerFanCount D V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      have hno : ¬ IsCompleteFan D V q (L 1) (L 2) := fun hf => by
        have := hf.2.2.2.1; rw [setLayer_base_one hfan] at this; omega
      have hfc2 := layerFanCount_succ_of_not_fan D V q L (s := 1) le_rfl hno
      rw [layerFanCount_one] at hfc2
      rw [hfc2, Nat.sub_zero]
      exact setLayer_base_two (by omega) free reg hfan
    have hfloor := hfloor_any L 1 le_rfl
      (fun i hi1 _ => setLayer_sub hfan.2.1 i hi1)
      (fun i j hi1 _ hj1 _ hne => setLayer_disj D V T₀ i j hi1 hj1 hne)
      (fun i hi1 _ => setLayer_step i hi1) hL1 hL12
    set c := layerFanCount D V q L b_hi
    have hc_le : c ≤ b_hi / 2 := layerFanCount_le_half D V q L b_hi
    have hcb_le : layerFanCount D V q L b ≤ c := by
      dsimp only [c, layerFanCount]
      refine card_le_card (filter_subset_filter _ ?_)
      intro i hi; exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩
    have hfb := hfloor b (by omega) (by omega)
    rw [biUnion_setLayer D V T₀ b (by omega)] at hfb
    have hfhi := hfloor b_hi (by omega) le_rfl
    rw [biUnion_setLayer D V T₀ b_hi (by omega)] at hfhi
    have hlow_b := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := b) (by omega) (by omega)
    have hlow_hi := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := b_hi) (by omega) (by omega)
    -- Every complete fan `(L i, L (i + 1))` counted in `c` has `L i ⊆ setBall D V T₀ (b - 1)`!
    have hc_le_cf : c ≤ completeFansIn D V q (setBall D V T₀ (b - 1)) := by
      let F := (Icc 1 (b_hi - 1)).filter (fun i => IsCompleteFan D V q (L i) (L (i + 1)))
      have hFsub : F.image L ⊆ completeFanBasesIn D V q (setBall D V T₀ (b - 1)) := by
        intro N₁ hN₁
        obtain ⟨i, hiF, rfl⟩ := mem_image.mp hN₁
        obtain ⟨hiI, hfi⟩ := mem_filter.mp hiF
        have hib : i ≤ b := by have := (mem_Icc.mp hiI).2; dsimp only [b, b_hi] at *; omega
        have hLi_sub : L i ⊆ setBall D V T₀ (b - 1) := by
          rw [← biUnion_setLayer D V T₀ b (by omega)]
          exact subset_biUnion_of_mem L (mem_Icc.mpr ⟨(mem_Icc.mp hiI).1, hib⟩)
        exact mem_completeFanBasesIn.mpr ⟨hLi_sub, L (i + 1), hfi⟩
      have hFinj : Set.InjOn L (F : Set ℕ) := by
        intro i hi j hj heq
        by_contra hne
        have hiF := mem_filter.mp (Finset.mem_coe.mp hi)
        have hjF := mem_filter.mp (Finset.mem_coe.mp hj)
        have hdisj := setLayer_disj D V T₀ i j (mem_Icc.mp hiF.1).1 (mem_Icc.mp hjF.1).1 hne
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [hiF.2.2.2.2.1]; omega : 0 < (L i).card)
        have hu' : u ∈ setLayer D V T₀ j := by change u ∈ L j; rw [← heq]; exact hu
        exact disjoint_left.mp hdisj hu hu'
      have hc1 := card_le_card hFsub
      rw [card_image_of_injOn hFinj] at hc1
      exact hc1
    have hcap : b + (q + 1) * c ≤ (puncture D V w b ∩ fanN D V q).card :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left (q + 1) hc_le_cf) b).trans hlow_b.2.2.2
    have hb_ge : 44 ≤ b := by dsimp only [b]; omega
    have hbhi_ge : 44 ≤ b_hi := by dsimp only [b, b_hi]; omega
    have hbhi_le_q : b_hi ≤ q := by dsimp only [b_hi]; omega
    have hc_le' : c ≤ b_hi := by omega
    have hgb : (q + 1) * b + (b - 1) - c ≤ (puncture D V w b).card := by
      have : 1 + c ≤ (q + 1) * b := by nlinarith only [hlo, hb_ge, hbhi_le_q, hc_le']
      have := hlow_b.2.2.1; omega
    have hghi : (q + 1) * b_hi + (b_hi - 1) - c ≤ (puncture D V w b_hi).card := by
      have : 1 + c ≤ (q + 1) * b_hi := by nlinarith only [hlo, hbhi_ge, hbhi_le_q, hc_le']
      have := hlow_hi.2.2.1; omega
    exact ⟨c, hc_le, hcap, hgb, hghi⟩

/-- **Unconditional General `CHdegAt q (q + 1)` for ALL `88 ≤ q ≤ 363` (NO Bi-Regularity!):**
Combines `order_gt_subdiag1_88_363` with arc-thinning to exact `(q + 1)`-out-regularity. -/
theorem chdegAt_subdiag1_88_363 {q : ℕ} (hlo : 88 ≤ q) (hhi : q ≤ 363) : CHdegAt q (q + 1) := by
  intro D V ne deg free
  classical
  let chooseOut : ℕ → Finset ℕ := fun v =>
    if hv : v ∈ V then Classical.choose (exists_subset_card_eq (deg v hv)) else ∅
  have hchoose_spec : ∀ v (hv : v ∈ V), chooseOut v ⊆ outN D V v ∧ (chooseOut v).card = q + 1 := by
    intro v hv; dsimp only [chooseOut]; rw [dite_eq_left hv]
    exact Classical.choose_spec (exists_subset_card_eq (deg v hv))
  let D' : CH.Digraph := fun u v => decide (v ∈ chooseOut u)
  have hsub : ∀ u v, D' u v = true → D u v = true := by
    intro u v huv
    have hm : v ∈ chooseOut u := of_decide_eq_true huv
    by_cases hu : u ∈ V
    · exact (mem_outN.mp ((hchoose_spec u hu).1 hm)).2
    · dsimp only [chooseOut] at hm; rw [dite_eq_right hu] at hm; exact absurd hm (notMem_empty v)
  have hreg : ∀ v ∈ V, (outN D' V v).card = q + 1 := by
    intro v hv
    have heq : outN D' V v = chooseOut v := by
      ext x; simp only [mem_outN, D', decide_eq_true_eq, and_iff_right_iff_imp]
      intro hx; exact (mem_outN.mp ((hchoose_spec v hv).1 hx)).1
    rw [heq]; exact (hchoose_spec v hv).2
  have hfree' : QFree D' V q := fun u m hm1 hmq wk => free u m hm1 hmq (walk_mono_digraph_gcs hsub wk)
  exact order_gt_subdiag1_88_363 hlo hhi ne hfree' hreg

/-! ### 3. Shared Box / Leaf / Point Evaluators & Tier 1 (`30, 32..87`) Complete Soundness -/

private theorem range_map_reverse_cons_gcs (f : ℕ → ℕ) (m : ℕ) :
    ((List.range (m + 1)).map f).reverse = f m :: ((List.range m).map f).reverse := by
  rw [List.range_succ, List.map_append, List.reverse_append]; simp

private theorem foldl_max_init_gcs {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (a : ℕ), l.foldl (fun acc x => max acc (f x)) a =
      max a (l.foldl (fun acc x => max acc (f x)) 0)
  | [], a => by simp
  | x :: rest, a => by
    simp only [List.foldl_cons, Nat.zero_max]
    rw [foldl_max_init_gcs f rest (max a (f x)), foldl_max_init_gcs f rest (f x), max_assoc]

private theorem gcBestSubWith_eq (bl : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (t : ℕ) :
    ∀ (ds : List ℕ) (base : ℕ),
      cBestSubWith base (ds.map (fun d => (bl d, ((List.range (t + 1)).map (f d)).reverse))) =
        max base (ds.foldl (fun acc d => max acc (f d t - bl d)) 0)
  | [], base => by simp [cBestSubWith]
  | d :: rest, base => by
    unfold cBestSubWith
    rw [List.map_cons, List.foldl_cons, range_map_reverse_cons_gcs]
    simp only [gcNatMax_eq]
    have ih := gcBestSubWith_eq bl f t rest (max base (f d t - bl d))
    unfold cBestSubWith at ih
    simp only [gcNatMax_eq] at ih
    rw [ih, List.foldl_cons, Nat.zero_max, foldl_max_init_gcs (fun d' => f d' t - bl d') rest (f d t - bl d),
        max_assoc]

/-- Prefix layer weight (`q + 1` when `useP0 = true`, `cDPMin q ck j` when `useP0 = false`). -/
def prefixWeight (q ck : ℕ) (useP0 : Bool) (j : ℕ) : ℕ :=
  if useP0 then q + 1 else cDPMin q ck j

/-- Prefix total floor (`(q + 1) * k` when `useP0 = true`, `cPMin q ck k` when `useP0 = false`). -/
def prefixTotal (q ck : ℕ) (useP0 : Bool) (k : ℕ) : ℕ :=
  if useP0 then (q + 1) * k else cPMin q ck k

theorem sum_Icc_prefixWeight (q ck : ℕ) (useP0 : Bool) (k : ℕ) :
    ∑ j ∈ Icc 1 k, prefixWeight q ck useP0 j = prefixTotal q ck useP0 k := by
  cases useP0 with
  | true =>
    simp only [prefixWeight, prefixTotal, ↓reduceIte, sum_const, Nat.card_Icc, smul_eq_mul]
    rw [show k + 1 - 1 = k by omega, Nat.mul_comm]
  | false =>
    simp only [prefixWeight, prefixTotal, Bool.false_eq_true, ↓reduceIte]
    exact sum_Icc_cDPMin q ck k

theorem prefixTotal_ge_one {q ck k : ℕ} (useP0 : Bool) (hq1 : 1 ≤ q) (hk1 : 1 ≤ k) :
    1 ≤ prefixTotal q ck useP0 k := by
  cases useP0 with
  | true =>
    simp only [prefixTotal, ↓reduceIte]
    have : 2 * 1 ≤ (q + 1) * k := Nat.mul_le_mul (by omega) hk1
    omega
  | false =>
    simp only [prefixTotal, Bool.false_eq_true, ↓reduceIte]
    exact cPMin_ge_one hq1 hk1

/-- Precomputed reversed DP table for degree list `ds`, radius `R`, strategy `strat`, cap `cap`, length `kLen`. -/
def dpTblOf (q R strat cap kLen : ℕ) (ds : List ℕ) : List (ℕ × List ℕ) :=
  ds.map (fun d => (d, ((List.range kLen).map (dpMonoSharp q d R (q + 1 - d) (cPReg q strat cap))).reverse))

private theorem dpTblOf_eq_map (q R strat cap kLen : ℕ) (ds : List ℕ) :
    ds.map (fun d => (d, (cDpMonoList q d R (q + 1 - d) strat cap cap false kLen).reverse)) =
      dpTblOf q R strat cap kLen ds := by
  unfold dpTblOf
  refine List.map_congr_left fun d _ => ?_
  rw [gcDpMonoList_same_eq]; rfl

private theorem dpTblOf_tail (q R strat cap k : ℕ) (ds : List ℕ) :
    (dpTblOf q R strat cap (k + 1) ds).map (fun p => (p.1, p.2.tail)) = dpTblOf q R strat cap k ds := by
  unfold dpTblOf
  rw [List.map_map]
  refine List.map_congr_left fun d _ => ?_
  simp [range_map_reverse_cons_gcs]

private def fShiftedG (q k b nx lb strat cap2 dpCap : ℕ) (bl : ℕ → ℕ) (ds : List ℕ) (i : ℕ) : ℕ :=
  max (cEllShiftGen q k nx lb strat cap2 i)
    (ds.foldl (fun a d => max a (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap) (k - i) - bl d)) 0) +
  max (cEllShiftGen q k nx lb strat cap2 i)
    (ds.foldl (fun a d => max a (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap) (k - i) - bl d)) 0)

private theorem gcEvalShiftedFwd_eq {q k b nx lb strat cap2 ckPrefix dpCap : ℕ} {useP0 : Bool}
    (bl : ℕ → ℕ) (ds : List ℕ) :
    ∀ (rem j acc : ℕ), j + rem = k + 1 → 1 ≤ rem →
      cEvalShiftedFwd q k nx lb strat cap2 ckPrefix useP0 (decide (q - b = b)) rem j
        (ds.map (fun d => (bl d, ((List.range rem).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
        (ds.map (fun d => (bl d, ((List.range rem).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)))
        acc =
      (acc + ∑ i ∈ Icc j k, prefixWeight q ckPrefix useP0 i * fShiftedG q k b nx lb strat cap2 dpCap bl ds i,
       fShiftedG q k b nx lb strat cap2 dpCap bl ds k)
  | 0, _, _, _, hrem => by omega
  | rem + 1, j, acc, hsum, _ => by
    unfold cEvalShiftedFwd
    simp only [gcForceNat_eq]
    have hkj : k - j = rem := by omega
    have hA : cBestSubWith (cEllShiftGen q k nx lb strat cap2 j)
        (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))) =
        max (cEllShiftGen q k nx lb strat cap2 j)
          (ds.foldl (fun a d => max a (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap) (k - j) - bl d)) 0) := by
      rw [gcBestSubWith_eq, hkj]
    have hB : cBestSubWith (cEllShiftGen q k nx lb strat cap2 j)
        (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse))) =
        max (cEllShiftGen q k nx lb strat cap2 j)
          (ds.foldl (fun a d => max a (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap) (k - j) - bl d)) 0) := by
      rw [gcBestSubWith_eq, hkj]
    have hfj : (if decide (q - b = b) = true then
          cBestSubWith (cEllShiftGen q k nx lb strat cap2 j)
            (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))) +
          cBestSubWith (cEllShiftGen q k nx lb strat cap2 j)
            (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
        else
          cBestSubWith (cEllShiftGen q k nx lb strat cap2 j)
            (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))) +
          cBestSubWith (cEllShiftGen q k nx lb strat cap2 j)
            (ds.map (fun d => (bl d, ((List.range (rem + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)))) =
        fShiftedG q k b nx lb strat cap2 dpCap bl ds j := by
      unfold fShiftedG
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hA, hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, hA, hB]
    have hw : (if useP0 = true then q + 1 else cDPMin q ckPrefix j) = prefixWeight q ckPrefix useP0 j := rfl
    rw [hfj, hw]
    cases rem with
    | zero =>
      have hjk : j = k := by omega
      subst hjk; simp [Icc_self]
    | succ rem' =>
      dsimp only
      rw [gcForceTailTbl_eq]
      have htailA : (ds.map (fun d => (bl d,
            ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))).map
            (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (bl d,
            ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_gcs]
      have htailB : (ds.map (fun d => (bl d,
            ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse))).map
            (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (bl d,
            ((List.range (rem' + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_gcs]
      rw [htailA]
      have hrec : (if decide (q - b = b) = true then
            cEvalShiftedFwd q k nx lb strat cap2 ckPrefix useP0 true (rem' + 1) (j + 1)
              (ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
              (ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
              (acc + prefixWeight q ckPrefix useP0 j * fShiftedG q k b nx lb strat cap2 dpCap bl ds j)
          else
            cForceTailTbl
              (ds.map (fun d => (bl d, ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)))
              fun tblB' =>
              cEvalShiftedFwd q k nx lb strat cap2 ckPrefix useP0 false (rem' + 1) (j + 1)
                (ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
                tblB'
                (acc + prefixWeight q ckPrefix useP0 j * fShiftedG q k b nx lb strat cap2 dpCap bl ds j)) =
          (acc + prefixWeight q ckPrefix useP0 j * fShiftedG q k b nx lb strat cap2 dpCap bl ds j +
            ∑ i ∈ Icc (j + 1) k, prefixWeight q ckPrefix useP0 i * fShiftedG q k b nx lb strat cap2 dpCap bl ds i,
           fShiftedG q k b nx lb strat cap2 dpCap bl ds k) := by
        have ih := gcEvalShiftedFwd_eq (q := q) (k := k) (b := b) (nx := nx) (lb := lb) (strat := strat)
          (cap2 := cap2) (ckPrefix := ckPrefix) (dpCap := dpCap) (useP0 := useP0) bl ds (rem' + 1) (j + 1)
          (acc + prefixWeight q ckPrefix useP0 j * fShiftedG q k b nx lb strat cap2 dpCap bl ds j)
          (by omega) (by omega)
        by_cases hEq : q - b = b
        · have hAB :
            ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)) =
            ds.map (fun d => (bl d, ((List.range (rem' + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
            rw [hEq]
          rw [decide_eq_true hEq, ite_eq_left rfl, hAB]
          rw [decide_eq_true hEq, hAB] at ih
          exact ih
        · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, gcForceTailTbl_eq, htailB]
          rw [decide_eq_false hEq] at ih
          exact ih
      rw [hrec]
      have hIcc : Icc j k = insert j (Icc (j + 1) k) := by ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
      congr 1; omega

/-- **Unified `cCheckShiftedBox` Soundness (Covers BOTH Tier 1 & Tier 2, `useP0 = true/false`, `xEval ≤ x ≤ xPrime`):**
Given `cCheckShiftedBox ... = true` at box `[e0, e1] × [x0, x1]`, for ANY `(e, N, xPrime, x)` with
`e0 ≤ e ≤ e1`, `x0 ≤ xPrime ≤ x1`, `1 ≤ N`, `N + xPrime = nx + e`, `xEval ≤ x ≤ xPrime`, and ANY `(cap0, cap1)`:
EITHER the low-depth kill holds at `dL = q / 2`, OR the exact `gCapTwoCap` sum strictly exceeds `(pk + x)(pk + x - 1)`! -/
theorem cCheckShiftedBox_sound {q k nx lb strat cap0 cap1 cap2 ckPrefix dpCap e0 e1 x0 x1 xEval : ℕ}
    {useP0 : Bool} {ds : List ℕ}
    (hq4 : 4 ≤ q) (hk1 : 1 ≤ k) (hkb : k + 1 ≤ q / 2)
    (hnx : nx ≤ q + 1) (he1_bd : e1 + lb ≤ q - 1)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q)
    (hcert : cCheckShiftedBox q k (q / 2) nx (prefixTotal q ckPrefix useP0 k) lb strat cap2 ckPrefix
      e0 e1 x0 x1 xEval useP0 (decide (q - q / 2 = q / 2))
      (dpTblOf q (q - q / 2) strat dpCap k ds) (dpTblOf q (q / 2) strat dpCap k ds) = true)
    {e N xPrime x : ℕ} (he0 : e0 ≤ e) (he1 : e ≤ e1) (hx0 : x0 ≤ xPrime) (hx1 : xPrime ≤ x1)
    (hN1 : 1 ≤ N) (hNx : N + xPrime = nx + e) (hxEval : xEval ≤ x) (hxxP : x ≤ xPrime) :
    prefixTotal q ckPrefix useP0 k + x + billSubdiag q (q + 1) (e + lb) N (q / 2) ≤ q * (q / 2) ∨
    (prefixTotal q ckPrefix useP0 k + x) * (prefixTotal q ckPrefix useP0 k + x - 1) <
      (∑ j ∈ Icc 1 k, prefixWeight q ckPrefix useP0 j *
        gCapTwoCap q k (q / 2) N (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat dpCap) (cPReg q strat dpCap) ds j) +
      x * gCapTwoCap q k (q / 2) N (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat dpCap) (cPReg q strat dpCap) ds k := by
  set b := q / 2
  set pk := prefixTotal q ckPrefix useP0 k
  have hpk1 : 1 ≤ pk := prefixTotal_ge_one useP0 (by omega) hk1
  unfold cCheckShiftedBox at hcert
  simp only [gble_eq_decide, gblt_eq_decide, gcForcePairSpine_eq, gcForceNat_eq] at hcert
  by_cases hlow : pk + cBillPlusXBox q lb nx b e0 e1 x0 x1 ≤ q * b
  · left
    have hbp := gcBillPlusXBox_sound (d := b) (by omega) (by dsimp only [b]; omega) (by dsimp only [b]; omega)
      hnx he1_bd he0 he1 hx0 hx1 hN1 hNx
    omega
  · right
    simp only [hlow, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcert
    let bl : ℕ → ℕ := fun d => cBillPlusXBox q lb nx d e0 e1 x0 x1
    have hmapA : (dpTblOf q (q - b) strat dpCap k ds).map (fun p => (cBillPlusXBox q lb nx p.1 e0 e1 x0 x1, p.2)) =
        ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
      unfold dpTblOf; rw [List.map_map]; rfl
    have hmapB : (dpTblOf q b strat dpCap k ds).map (fun p => (cBillPlusXBox q lb nx p.1 e0 e1 x0 x1, p.2)) =
        ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
      unfold dpTblOf; rw [List.map_map]; rfl
    have heval : (if q - b = b then
          cEvalShiftedFwd q k nx lb strat cap2 ckPrefix useP0 true k 1
            (ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
            (ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))) 0
        else
          cEvalShiftedFwd q k nx lb strat cap2 ckPrefix useP0 false k 1
            (ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
            (ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse))) 0) =
        (∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i * fShiftedG q k b nx lb strat cap2 dpCap bl ds i,
         fShiftedG q k b nx lb strat cap2 dpCap bl ds k) := by
      have he := gcEvalShiftedFwd_eq (q := q) (k := k) (b := b) (nx := nx) (lb := lb) (strat := strat)
        (cap2 := cap2) (ckPrefix := ckPrefix) (dpCap := dpCap) (useP0 := useP0) bl ds k 1 0 (by omega) hk1
      rw [Nat.zero_add] at he
      by_cases hEq : q - b = b
      · have hAB :
          ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)) =
          ds.map (fun d => (bl d, ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
          rw [hEq]
        rw [ite_eq_left hEq, hAB]
        rw [decide_eq_true hEq, hAB] at he
        exact he
      · rw [ite_eq_right hEq]
        rw [decide_eq_false hEq] at he
        exact he
    rw [hmapA, hmapB, heval] at hcert
    dsimp only at hcert
    -- Lift `fShiftedG ... j + 2 * x ≤ gCapTwoCap ... j` for every `j ∈ Icc 1 k`!
    have hside : ∀ R, b ≤ R → ∀ j ∈ Icc 1 k,
        max (cEllShiftGen q k nx lb strat cap2 j)
          (ds.foldl (fun a d => max a (dpMonoSharp q d R (q + 1 - d) (cPReg q strat dpCap) (k - j) - bl d)) 0) + x ≤
        max (ellThreeCap (q + 1) k R N 0 (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
            (deltaMaxCapTwoCap q k R N (e + lb) (cPReg q strat dpCap) (cPReg q strat dpCap) ds j) := by
      intro R hRb j hj
      obtain ⟨hj1, _⟩ := mem_Icc.mp hj
      have ht2R : k - j + 2 ≤ R := by dsimp only [b] at hRb ⊢; omega
      have hpos : (q + 1) + nx ≤ cPReg q strat cap2 (k - j + 2) + lb + 1 := by
        have h1 : pAlt q 2 ≤ pAlt q (k - j + 2) := by
          have : ∀ m, pAlt q 2 ≤ pAlt q (2 + m) := fun m => by
            induction m with
            | zero => exact le_rfl
            | succ m ih => exact ih.trans (pAlt_mono q (2 + m))
          have h := this (k - j)
          rwa [show 2 + (k - j) = k - j + 2 by omega] at h
        have h2 : pAlt q (k - j + 2) ≤ cPReg q strat cap2 (k - j + 2) := cPReg_ge_pAlt q strat cap2 _
        rw [pAlt_two] at h1
        omega
      have hell_x : cEllShiftGen q k nx lb strat cap2 j + x ≤
          ellThreeCap (q + 1) k R N 0 (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j := by
        unfold cEllShiftGen ellThreeCap
        simp only [gcForceNat_eq, Nat.sub_zero, show ¬ R ≤ k - j by omega, show k - j + 1 ≤ R by omega,
          ht2R, ↓reduceIte]
        have hle2 : cPReg q strat cap2 (k - j + 2) + (e + lb) + 1 - (q + 1) - N ≤
            max (max (cPReg q strat cap0 (k - j)) (cPReg q strat cap1 (k - j + 1) - N))
              (cPReg q strat cap2 (k - j + 2) + (e + lb) + 1 - (q + 1) - N) := le_max_right _ _
        omega
      have hfold_x : ds.foldl (fun a d => max a (dpMonoSharp q d R (q + 1 - d) (cPReg q strat dpCap) (k - j) - bl d)) 0 + x ≤
          max (ellThreeCap (q + 1) k R N 0 (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
              (deltaMaxCapTwoCap q k R N (e + lb) (cPReg q strat dpCap) (cPReg q strat dpCap) ds j) := by
        have hstep_fold : ∀ (l : List ℕ) (acc : ℕ),
            acc + x ≤ max (ellThreeCap (q + 1) k R N 0 (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
              (deltaMaxCapTwoCap q k R N (e + lb) (cPReg q strat dpCap) (cPReg q strat dpCap) ds j) →
            (∀ d ∈ l, d ∈ ds) →
            l.foldl (fun a d => max a (dpMonoSharp q d R (q + 1 - d) (cPReg q strat dpCap) (k - j) - bl d)) acc + x ≤
            max (ellThreeCap (q + 1) k R N 0 (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
              (deltaMaxCapTwoCap q k R N (e + lb) (cPReg q strat dpCap) (cPReg q strat dpCap) ds j) := by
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
              have h1 := gbillSharp_le_billSubdiag q (q + 1) (e + lb) N d
              have h2 := gcBillPlusXBox_sound (by omega) hd2 hdq hnx he1_bd he0 he1 hx0 hx1 hN1 hNx
              dsimp only [bl]; omega
            have hd_mem_le : deltaCapTwoCap q k R N (e + lb) d (cPReg q strat dpCap) (cPReg q strat dpCap) j ≤
                deltaMaxCapTwoCap q k R N (e + lb) (cPReg q strat dpCap) (cPReg q strat dpCap) ds j := by
              unfold deltaMaxCapTwoCap
              have hgen : ∀ (m : List ℕ) (a : ℕ), d ∈ m →
                  deltaCapTwoCap q k R N (e + lb) d (cPReg q strat dpCap) (cPReg q strat dpCap) j ≤
                  m.foldl (fun z d' => max z (deltaCapTwoCap q k R N (e + lb) d' (cPReg q strat dpCap) (cPReg q strat dpCap) j)) a := by
                intro m
                induction m with
                | nil => intro _ hm; simp at hm
                | cons y ys ihy =>
                  intro a hm
                  simp only [List.foldl_cons]
                  rcases List.mem_cons.mp hm with rfl | hys
                  · have hmono : ∀ (l' : List ℕ) (z : ℕ),
                        z ≤ l'.foldl (fun w d' => max w (deltaCapTwoCap q k R N (e + lb) d' (cPReg q strat dpCap) (cPReg q strat dpCap) j)) z := by
                      intro l'; induction l' with
                      | nil => intro _; exact le_rfl
                      | cons _ _ ih' => intro z; simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih' _)
                    exact (le_max_right a _).trans (hmono ys _)
                  · exact ihy _ hys
              exact hgen ds 0 hd_in
            set M := dpMonoSharp q d R (q + 1 - d) (cPReg q strat dpCap) (k - j)
            have hd_term : (M - bl d) + x ≤
                max (ellThreeCap (q + 1) k R N 0 (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
                    (deltaMaxCapTwoCap q k R N (e + lb) (cPReg q strat dpCap) (cPReg q strat dpCap) ds j) := by
              by_cases hM : bl d ≤ M
              · have h1 : (M - bl d) + x ≤ deltaCapTwoCap q k R N (e + lb) d (cPReg q strat dpCap) (cPReg q strat dpCap) j := by
                  unfold deltaCapTwoCap; rw [dpMonoTwoCap_same]; omega
                exact (h1.trans hd_mem_le).trans (le_max_right _ _)
              · have h1 : M - bl d = 0 := by omega
                rw [h1, Nat.zero_add]
                exact (show x ≤ ellThreeCap (q + 1) k R N 0 (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j by omega).trans (le_max_left _ _)
            by_cases hcmp : acc ≤ M - bl d
            · rw [max_eq_right hcmp]; exact hd_term
            · rw [max_eq_left (by omega)]; exact hacc
        exact hstep_fold ds 0
          (by rw [Nat.zero_add]; exact (show x ≤ ellThreeCap (q + 1) k R N 0 (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j by omega).trans (le_max_left _ _))
          (fun _ hd => hd)
      by_cases hcmp : cEllShiftGen q k nx lb strat cap2 j ≤
          ds.foldl (fun a d => max a (dpMonoSharp q d R (q + 1 - d) (cPReg q strat dpCap) (k - j) - bl d)) 0
      · rw [max_eq_right hcmp]; exact hfold_x
      · rw [max_eq_left (by omega)]; exact hell_x.trans (le_max_left _ _)
    have hfg : ∀ j ∈ Icc 1 k, fShiftedG q k b nx lb strat cap2 dpCap bl ds j + 2 * x ≤
        gCapTwoCap q k b N (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat dpCap) (cPReg q strat dpCap) ds j := by
      intro j hj
      have hA := hside (q - b) (by dsimp only [b]; omega) j hj
      have hB := hside b le_rfl j hj
      unfold fShiftedG gCapTwoCap; omega
    have hsum_lift : (∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i * fShiftedG q k b nx lb strat cap2 dpCap bl ds i) + 2 * x * pk ≤
        ∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i *
          gCapTwoCap q k b N (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
            (cPReg q strat dpCap) (cPReg q strat dpCap) ds i := by
      have hsplit : (∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i * (fShiftedG q k b nx lb strat cap2 dpCap bl ds i + 2 * x)) =
          (∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i * fShiftedG q k b nx lb strat cap2 dpCap bl ds i) + 2 * x * pk := by
        have h1 : ∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i * (fShiftedG q k b nx lb strat cap2 dpCap bl ds i + 2 * x) =
            (∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i * fShiftedG q k b nx lb strat cap2 dpCap bl ds i) +
            ∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i * (2 * x) := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => by ring
        rw [h1, ← sum_mul, sum_Icc_prefixWeight]
        dsimp only [pk]; ring
      rw [← hsplit]
      exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hfg i hi)
    have hfk_lift : x * fShiftedG q k b nx lb strat cap2 dpCap bl ds k + 2 * x * x ≤
        x * gCapTwoCap q k b N (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
            (cPReg q strat dpCap) (cPReg q strat dpCap) ds k := by
      have hk_in : k ∈ Icc 1 k := mem_Icc.mpr ⟨hk1, le_rfl⟩
      have := Nat.mul_le_mul_left x (hfg k hk_in)
      have hmul : x * (fShiftedG q k b nx lb strat cap2 dpCap bl ds k + 2 * x) =
          x * fShiftedG q k b nx lb strat cap2 dpCap bl ds k + 2 * x * x := by ring
      omega
    have hquad_u : (pk + x) * (pk + x - 1) = pk * (pk - 1) + 2 * x * pk + x * (x - 1) := by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp
      · zify [hpk1, hxpos, show 1 ≤ pk + x by omega]; ring
    have hquad_x : x * (fShiftedG q k b nx lb strat cap2 dpCap bl ds k + x + 1) + x * (x - 1) =
        x * fShiftedG q k b nx lb strat cap2 dpCap bl ds k + 2 * x * x := by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp
      · zify [hxpos]; ring
    have hxEval_le : xEval * (fShiftedG q k b nx lb strat cap2 dpCap bl ds k + xEval + 1) ≤
        x * (fShiftedG q k b nx lb strat cap2 dpCap bl ds k + x + 1) :=
      Nat.mul_le_mul hxEval (by omega)
    rw [hquad_u]; omega

private theorem gcEvalLeafPrecompFwd_eq {q k b nCard loss strat cap0 cap1 cap2 ckPrefix dpCap : ℕ}
    {useP0 : Bool} (ds : List ℕ) :
    ∀ (rem j acc : ℕ), j + rem = k + 1 → 1 ≤ rem →
      cEvalLeafPrecompFwd q k b nCard loss strat cap0 cap1 cap2 ckPrefix useP0 (decide (q - b = b)) rem j
        (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
          ((List.range rem).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
        (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
          ((List.range rem).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)))
        acc =
      (acc + ∑ i ∈ Icc j k,
          prefixWeight q ckPrefix useP0 i *
            gCapTwoCap q k b nCard loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
              (cPReg q strat dpCap) (cPReg q strat dpCap) ds i,
       gCapTwoCap q k b nCard loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
         (cPReg q strat dpCap) (cPReg q strat dpCap) ds k)
  | 0, _, _, _, hrem => by omega
  | rem + 1, j, acc, hsum, _ => by
    unfold cEvalLeafPrecompFwd
    simp only [gcForceNat_eq, gcEllGen_eq, gcPVal_false]
    have hkj : k - j = rem := by omega
    have hA : cBestSubWith (ellThreeCap (q + 1) k (q - b) nCard 0 loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
        (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
          ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))) =
        max (ellThreeCap (q + 1) k (q - b) nCard 0 loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
            (deltaMaxCapTwoCap q k (q - b) nCard loss (cPReg q strat dpCap) (cPReg q strat dpCap) ds j) := by
      rw [gcBestSubWith_eq]
      unfold deltaMaxCapTwoCap deltaCapTwoCap
      simp only [dpMonoTwoCap_same, hkj]
    have hB : cBestSubWith (ellThreeCap (q + 1) k b nCard 0 loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
        (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
          ((List.range (rem + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse))) =
        max (ellThreeCap (q + 1) k b nCard 0 loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
            (deltaMaxCapTwoCap q k b nCard loss (cPReg q strat dpCap) (cPReg q strat dpCap) ds j) := by
      rw [gcBestSubWith_eq]
      unfold deltaMaxCapTwoCap deltaCapTwoCap
      simp only [dpMonoTwoCap_same, hkj]
    have hgj : (if decide (q - b = b) = true then
          cBestSubWith (ellThreeCap (q + 1) k (q - b) nCard 0 loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
            (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))) +
          cBestSubWith (ellThreeCap (q + 1) k (q - b) nCard 0 loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
            (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
        else
          cBestSubWith (ellThreeCap (q + 1) k (q - b) nCard 0 loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
            (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))) +
          cBestSubWith (ellThreeCap (q + 1) k b nCard 0 loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j)
            (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)))) =
        gCapTwoCap q k b nCard loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat dpCap) (cPReg q strat dpCap) ds j := by
      unfold gCapTwoCap
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hA, hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, hA, hB]
    have hw : (if useP0 = true then q + 1 else cDPMin q ckPrefix j) = prefixWeight q ckPrefix useP0 j := rfl
    rw [hgj, hw]
    cases rem with
    | zero =>
      have hjk : j = k := by omega
      subst hjk; simp [Icc_self]
    | succ rem' =>
      dsimp only
      rw [gcForceTailTbl_eq]
      have htailA : (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
            ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))).map
            (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (billSharp q (q + 1) loss nCard d,
            ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_gcs]
      have htailB : (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
            ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse))).map
            (fun p => (p.1, p.2.tail)) =
          ds.map (fun d => (billSharp q (q + 1) loss nCard d,
            ((List.range (rem' + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [range_map_reverse_cons_gcs]
      rw [htailA]
      have hrec : (if decide (q - b = b) = true then
            cEvalLeafPrecompFwd q k b nCard loss strat cap0 cap1 cap2 ckPrefix useP0 true (rem' + 1) (j + 1)
              (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
                ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
              (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
                ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
              (acc + prefixWeight q ckPrefix useP0 j *
                gCapTwoCap q k b nCard loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
                  (cPReg q strat dpCap) (cPReg q strat dpCap) ds j)
          else
            cForceTailTbl
              (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
                ((List.range (rem' + 1 + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)))
              fun tblB' =>
              cEvalLeafPrecompFwd q k b nCard loss strat cap0 cap1 cap2 ckPrefix useP0 false (rem' + 1) (j + 1)
                (ds.map (fun d => (billSharp q (q + 1) loss nCard d,
                  ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
                tblB'
                (acc + prefixWeight q ckPrefix useP0 j *
                  gCapTwoCap q k b nCard loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
                    (cPReg q strat dpCap) (cPReg q strat dpCap) ds j)) =
          (acc + prefixWeight q ckPrefix useP0 j *
              gCapTwoCap q k b nCard loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
                (cPReg q strat dpCap) (cPReg q strat dpCap) ds j +
            ∑ i ∈ Icc (j + 1) k, prefixWeight q ckPrefix useP0 i *
              gCapTwoCap q k b nCard loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
                (cPReg q strat dpCap) (cPReg q strat dpCap) ds i,
           gCapTwoCap q k b nCard loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
             (cPReg q strat dpCap) (cPReg q strat dpCap) ds k) := by
        have ih := gcEvalLeafPrecompFwd_eq (q := q) (k := k) (b := b) (nCard := nCard) (loss := loss)
          (strat := strat) (cap0 := cap0) (cap1 := cap1) (cap2 := cap2) (ckPrefix := ckPrefix)
          (dpCap := dpCap) (useP0 := useP0) ds (rem' + 1) (j + 1)
          (acc + prefixWeight q ckPrefix useP0 j *
            gCapTwoCap q k b nCard loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
              (cPReg q strat dpCap) (cPReg q strat dpCap) ds j)
          (by omega) (by omega)
        by_cases hEq : q - b = b
        · have hAB :
            ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem' + 1)).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)) =
            ds.map (fun d => (billSharp q (q + 1) loss nCard d,
              ((List.range (rem' + 1)).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
            rw [hEq]
          rw [decide_eq_true hEq, ite_eq_left rfl, hAB]
          rw [decide_eq_true hEq, hAB] at ih
          exact ih
        · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, gcForceTailTbl_eq, htailB]
          rw [decide_eq_false hEq] at ih
          exact ih
      rw [hrec]
      have hIcc : Icc j k = insert j (Icc (j + 1) k) := by ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
      congr 1; omega

/-- **Unified `cCheckLeafPrecomp` Soundness (Covers EVERY `x ∈ [xLo, xPrime]` via Convexity!):** -/
theorem cCheckLeafPrecomp_sound {q k nx lb strat cap0 cap1 cap2 ckPrefix dpCap e xPrime xLo : ℕ}
    {useP0 : Bool} {ds : List ℕ}
    (hq1 : 1 ≤ q) (hk1 : 1 ≤ k)
    (hcert : cCheckLeafPrecomp q k (q / 2) nx (prefixTotal q ckPrefix useP0 k) lb strat cap0 cap1 cap2 ckPrefix
      e xPrime xLo useP0 (decide (q - q / 2 = q / 2))
      (dpTblOf q (q - q / 2) strat dpCap k ds) (dpTblOf q (q / 2) strat dpCap k ds) = true)
    {N x : ℕ} (hNx : N + xPrime = nx + e) (hxLo : xLo ≤ x) (hxHi : x ≤ xPrime) :
    (prefixTotal q ckPrefix useP0 k + x) * (prefixTotal q ckPrefix useP0 k + x - 1) <
      (∑ j ∈ Icc 1 k, prefixWeight q ckPrefix useP0 j *
        gCapTwoCap q k (q / 2) N (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat dpCap) (cPReg q strat dpCap) ds j) +
      x * gCapTwoCap q k (q / 2) N (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat dpCap) (cPReg q strat dpCap) ds k := by
  set b := q / 2
  have hNeq : nx + e - xPrime = N := by omega
  unfold cCheckLeafPrecomp at hcert
  simp only [gcForceNat_eq, gcForcePairSpine_eq, hNeq, gblt_eq_decide, Bool.and_eq_true,
    decide_eq_true_eq] at hcert
  have hbill_eq : ∀ d, cBillNested q (e + lb) N 0 d = billSharp q (q + 1) (e + lb) N d := fun d => by
    rw [gcBillNested_eq hq1, gbillNested_zero_eq_billSharp]
  have hmapA : (dpTblOf q (q - b) strat dpCap k ds).map (fun p => (cBillNested q (e + lb) N 0 p.1, p.2)) =
      ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
        ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
    unfold dpTblOf; rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [hbill_eq]
  have hmapB : (dpTblOf q b strat dpCap k ds).map (fun p => (cBillNested q (e + lb) N 0 p.1, p.2)) =
      ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
        ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
    unfold dpTblOf; rw [List.map_map]; refine List.map_congr_left fun d _ => ?_; simp [hbill_eq]
  rw [hmapA, hmapB] at hcert
  have heval : (if q - b = b then
        cEvalLeafPrecompFwd q k b N (e + lb) strat cap0 cap1 cap2 ckPrefix useP0 true k 1
          (ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
            ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
          (ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
            ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse))) 0
      else
        cEvalLeafPrecompFwd q k b N (e + lb) strat cap0 cap1 cap2 ckPrefix useP0 false k 1
          (ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
            ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)))
          (ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
            ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse))) 0) =
      (∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i *
        gCapTwoCap q k b N (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat dpCap) (cPReg q strat dpCap) ds i,
       gCapTwoCap q k b N (e + lb) (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
         (cPReg q strat dpCap) (cPReg q strat dpCap) ds k) := by
    have he := gcEvalLeafPrecompFwd_eq (q := q) (k := k) (b := b) (nCard := N) (loss := e + lb)
      (strat := strat) (cap0 := cap0) (cap1 := cap1) (cap2 := cap2) (ckPrefix := ckPrefix)
      (dpCap := dpCap) (useP0 := useP0) ds k 1 0 (by omega) hk1
    rw [Nat.zero_add] at he
    by_cases hEq : q - b = b
    · have hAB :
        ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
          ((List.range k).map (dpMonoSharp q d (q - b) (q + 1 - d) (cPReg q strat dpCap))).reverse)) =
        ds.map (fun d => (billSharp q (q + 1) (e + lb) N d,
          ((List.range k).map (dpMonoSharp q d b (q + 1 - d) (cPReg q strat dpCap))).reverse)) := by
        rw [hEq]
      rw [ite_eq_left hEq, hAB]
      rw [decide_eq_true hEq, hAB] at he
      exact he
    · rw [ite_eq_right hEq]
      rw [decide_eq_false hEq] at he
      exact he
  rw [heval] at hcert
  dsimp only at hcert
  exact quad_nat_endpoints hxLo hxHi hcert.1 hcert.2

/-! ### 3B. Exact List Evaluators (`cDeltaList`, `cSReachNested`, `cAccumSum`, `cMinBoostDiff`, `cCheckPointWith`) -/

private theorem gcZeros_eq : ∀ k, cZeros k = (List.range k).map (fun _ => 0)
  | 0 => rfl
  | k + 1 => by
    unfold cZeros; rw [gcZeros_eq k, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

private theorem gcSubList_map {α : Type} (bl : ℕ) (f : α → ℕ) :
    ∀ (l : List α), cSubList bl (l.map f) = l.map (fun x => f x - bl)
  | [] => rfl
  | _ :: rest => by simp [cSubList, gcSubList_map]

private theorem gcMaxLists_map {α : Type} (f g : α → ℕ) :
    ∀ (l : List α), cMaxLists (l.map f) (l.map g) = l.map (fun x => max (f x) (g x))
  | [] => rfl
  | _ :: rest => by simp [cMaxLists, gcNatMax_eq, gcMaxLists_map]

private theorem gcDeltaList_eq {q : ℕ} (hq1 : 1 ≤ q) (k R nCard hW loss strat cap0 cap1 : ℕ) (isFan : Bool) :
    ∀ (ds : List ℕ) (f : ℕ → ℕ),
      cDeltaList q k R nCard hW loss strat cap0 cap1 isFan ds ((List.range k).map f) =
        (List.range k).map (fun t =>
          ds.foldl (fun acc d =>
            let h := max hW (max 1 (nCard + d - (q + 1)))
            max acc (dpMonoTwoCap q d R (nCard - h) (cPVal q strat cap0 isFan) (cPVal q strat cap1 isFan) t -
              billNested q (q + 1) loss nCard hW d))
            (f t))
  | [], f => by simp [cDeltaList]
  | d :: rest, f => by
    unfold cDeltaList
    simp only [gcForceNat_eq, gcNatMax_eq, gcBillNested_eq hq1, gcDpMonoList_eq, gcSubList_map, gcMaxLists_map]
    rw [gcDeltaList_eq hq1 k R nCard hW loss strat cap0 cap1 isFan rest]
    rfl

private theorem gcSReachNested_eq {q : ℕ} (hq1 : 1 ≤ q) (R nCard hW loss : ℕ) :
    ∀ (ds : List ℕ) (acc : ℕ),
      cSReachNested q R nCard hW loss ds acc =
        ds.foldl (fun a d => max a (dpIter q d R 0 0 false - billNested q (q + 1) loss nCard hW d)) acc
  | [], _ => rfl
  | d :: rest, acc => by
    unfold cSReachNested
    simp only [gcForceNat_eq, gcNatMax_eq, gcDpIter_eq, gcBillNested_eq hq1]
    exact gcSReachNested_eq hq1 R nCard hW loss rest _

private theorem gcAccumSum_eq (q k b nCard hW loss strat cap0 cap1 cap2 ckPrefix : ℕ) (useP0 : Bool)
    (fA fB : ℕ → ℕ) (hAB_eq : q - b = b → fA = fB) :
    ∀ (rem j acc gk0 : ℕ), j + rem = k + 1 → 1 ≤ rem →
      cAccumSum q k b nCard hW loss strat cap0 cap1 cap2 ckPrefix useP0 (decide (q - b = b)) rem j
        ((List.range rem).map fA).reverse ((List.range rem).map fB).reverse acc gk0 =
      (acc + ∑ i ∈ Icc j k,
          prefixWeight q ckPrefix useP0 i *
            (max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) i) (fA (k - i)) +
             max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) i) (fB (k - i))),
       max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) k) (fA 0) +
       max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) k) (fB 0))
  | 0, _, _, _, _, hrem => by omega
  | rem + 1, j, acc, _gk0, hsum, _ => by
    rw [range_map_reverse_cons_gcs fA rem, range_map_reverse_cons_gcs fB rem]
    unfold cAccumSum
    dsimp only
    simp only [gcForceNat_eq, gcNatMax_eq, gcEllGen_eq, gcPVal_false]
    have hkj : k - j = rem := by omega
    have hw : (if useP0 = true then q + 1 else cDPMin q ckPrefix j) = prefixWeight q ckPrefix useP0 j := rfl
    have hgj : (if decide (q - b = b) = true then
          max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA rem) +
          max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA rem)
        else
          max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA rem) +
          max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fB rem)) =
        max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA rem) +
        max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fB rem) := by
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hEq, hAB_eq hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
    rw [hw, hgj]
    cases rem with
    | zero =>
      have hjk : j = k := by omega
      subst hjk; simp [cAccumSum, Icc_self]
    | succ rem' =>
      have ih := gcAccumSum_eq q k b nCard hW loss strat cap0 cap1 cap2 ckPrefix useP0 fA fB hAB_eq
        (rem' + 1) (j + 1)
        (acc + prefixWeight q ckPrefix useP0 j *
          (max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA (rem' + 1)) +
           max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fB (rem' + 1))))
        (max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA (rem' + 1)) +
         max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fB (rem' + 1)))
        (by omega) (by omega)
      rw [ih, ← hkj]
      have hIcc : Icc j k = insert j (Icc (j + 1) k) := by ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
      congr 1; omega

private theorem gcMinBoostDiff_sound (q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 : ℕ)
    (fA fB fAf fBf : ℕ → ℕ) (hAB : q - b = b → fA = fB) (hABf : q - b = b → fAf = fBf) :
    ∀ (rem j cur : ℕ) (isFirst : Bool), j + rem = k → (isFirst = false ∨ 1 ≤ rem) →
      let res := cMinBoostDiff q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 (decide (q - b = b))
        rem j
        ((List.range (rem + 1)).map fA).reverse ((List.range (rem + 1)).map fB).reverse
        ((List.range (rem + 1)).map fAf).reverse ((List.range (rem + 1)).map fBf).reverse
        cur isFirst
      let gR := fun i =>
        max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) i) (fA (k - i)) +
        max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) i) (fB (k - i))
      let gF := fun i =>
        max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) i) (fAf (k - i)) +
        max (ellThreeCap (q + 1) k b nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) i) (fBf (k - i))
      (isFirst = false → res ≤ cur) ∧ (∀ i, j ≤ i → i < j + rem → res ≤ gF i - gR i)
  | 0, j, cur, isFirst, _, hne => by
    dsimp only; unfold cMinBoostDiff
    exact ⟨fun _ => le_rfl, fun i hi1 hi2 => by omega⟩
  | rem + 1, j, cur, isFirst, hsum, _ => by
    dsimp only
    rw [range_map_reverse_cons_gcs fA (rem + 1), range_map_reverse_cons_gcs fB (rem + 1),
        range_map_reverse_cons_gcs fAf (rem + 1), range_map_reverse_cons_gcs fBf (rem + 1)]
    unfold cMinBoostDiff
    dsimp only
    simp only [gcForceNat_eq, gcNatMax_eq, gcNatMin_eq, gcEllGen_eq, gcPVal_false, gcPVal_true]
    have hkj : k - j = rem + 1 := by omega
    have hR : (if decide (q - b = b) = true then
          max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA (rem + 1)) +
          max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA (rem + 1))
        else
          max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA (rem + 1)) +
          max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fB (rem + 1))) =
        max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA (k - j)) +
        max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fB (k - j)) := by
      rw [hkj]
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hEq, hAB hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
    have hF : (if decide (q - b = b) = true then
          max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) j) (fAf (rem + 1)) +
          max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) j) (fAf (rem + 1))
        else
          max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) j) (fAf (rem + 1)) +
          max (ellThreeCap (q + 1) k b nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) j) (fBf (rem + 1))) =
        max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) j) (fAf (k - j)) +
        max (ellThreeCap (q + 1) k b nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) j) (fBf (k - j)) := by
      rw [hkj]
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hEq, hABf hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
    rw [hR, hF]
    set df := (max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) j) (fAf (k - j)) +
               max (ellThreeCap (q + 1) k b nCard hW loss (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2) j) (fBf (k - j))) -
              (max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fA (k - j)) +
               max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) j) (fB (k - j)))
    have ih := gcMinBoostDiff_sound q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 fA fB fAf fBf hAB hABf
      rem (j + 1) (if isFirst = true then df else min cur df) false (by omega) (Or.inl rfl)
    have hle_cur' := ih.1 rfl
    refine ⟨fun hfalse => ?_, fun i hi1 hi2 => ?_⟩
    · subst hfalse; simp only [Bool.false_eq_true, ↓reduceIte] at hle_cur' ⊢
      exact hle_cur'.trans (min_le_left cur df)
    · by_cases hij : i = j
      · subst hij
        cases isFirst
        · simp only [Bool.false_eq_true, ↓reduceIte] at hle_cur'; exact hle_cur'.trans (min_le_right cur df)
        · simp only [↓reduceIte] at hle_cur'; exact hle_cur'
      · exact ih.2 i (by omega) (by omega)

/-- **Unified `cCheckPointWith` Soundness (Covers BOTH `useP0 = true/false`, `useBoost = true/false`, and EVERY `x ∈ [xLo, xHi]`!):** -/
theorem cCheckPointWith_sound {q k lb strat cap0 cap1 cap2 ckPrefix e nCard xLo xHi hW b : ℕ}
    {useP0 useBoost : Bool} {ckBoost dropBoost : ℕ} {ds : List ℕ}
    (hq1 : 1 ≤ q) (hk1 : 1 ≤ k)
    (hcert : cCheckPointWith q k (prefixTotal q ckPrefix useP0 k) lb strat cap0 cap1 cap2 ckPrefix
      e nCard xLo xHi hW b useP0 useBoost ckBoost dropBoost ds = true)
    {x : ℕ} (hxLo : xLo ≤ x) (hxHi : x ≤ xHi) :
    let cf0 := cap0 - dropBoost
    let cf1 := if cap1 = q then q else cap1 - dropBoost
    let cf2 := if cap2 = q then q else cap2 - dropBoost
    hW ≤ nCard ∧
    (hW = 0 ∨ nCard ≤ q + 1 ∨ (nCard = q + 2 ∧ 2 ≤ hW)) ∧
    1 ≤ b ∧ b < q ∧ (∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) ∧
    ∃ minGain : ℕ,
      (useBoost = true → 0 < ckBoost → 2 ≤ k → ∀ j ∈ Icc 1 (k - 1),
        minGain ≤
          gNestedTwoCap q (q + 1) k b nCard hW (e + lb)
            (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2)
            (cPFan q strat cf0) (cPFan q strat cf1) ds j -
          gNestedTwoCap q (q + 1) k b nCard hW (e + lb)
            (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
            (cPReg q strat cap0) (cPReg q strat cap1) ds j) ∧
      (prefixTotal q ckPrefix useP0 k + x + hW) * (prefixTotal q ckPrefix useP0 k + x + hW - 1) <
        (∑ j ∈ Icc 1 k, prefixWeight q ckPrefix useP0 j *
          gNestedTwoCap q (q + 1) k b nCard hW (e + lb)
            (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
            (cPReg q strat cap0) (cPReg q strat cap1) ds j) +
        (if useBoost = true ∧ 0 < ckBoost ∧ 2 ≤ k then ckBoost * (q + 1) * minGain else 0) +
        x * gNestedTwoCap q (q + 1) k b nCard hW (e + lb)
          (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat cap0) (cPReg q strat cap1) ds k +
        hW * sNested q (q + 1) b nCard hW (e + lb) ds := by
  dsimp only
  unfold cCheckPointWith at hcert
  simp only [gcForceNat_eq, gcForceNatList_eq, gble_eq_decide, gblt_eq_decide, gbeq_eq_decide,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨hhW, hvalid⟩, hb1⟩, hbq⟩, hds⟩, heval⟩ := hcert
  have hvalid' : hW = 0 ∨ nCard ≤ q + 1 ∨ (nCard = q + 2 ∧ 2 ≤ hW) := by
    rcases hvalid with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  refine ⟨hhW, hvalid', hb1, hbq, fun d hd => ⟨(cAllDsValid_sound hds d hd).1, (cAllDsValid_sound hds d hd).2.1⟩, ?_⟩
  set loss := e + lb
  let fR : ℕ → ℕ → ℕ := fun R t =>
    ds.foldl (fun acc d =>
      let h := max hW (max 1 (nCard + d - (q + 1)))
      max acc (dpMonoTwoCap q d R (nCard - h) (cPReg q strat cap0) (cPReg q strat cap1) t -
        billNested q (q + 1) loss nCard hW d)) 0
  have hda : cDeltaList q k (q - b) nCard hW loss strat cap0 cap1 false ds (cZeros k) =
      (List.range k).map (fR (q - b)) := by rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hdb : cDeltaList q k b nCard hW loss strat cap0 cap1 false ds (cZeros k) =
      (List.range k).map (fR b) := by rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have heval' : cCheckPointEval q k (prefixTotal q ckPrefix useP0 k) nCard hW loss strat cap0 cap1 cap2
      ckPrefix xLo xHi b useP0 useBoost ckBoost dropBoost ds
      ((List.range k).map (fR (q - b))).reverse ((List.range k).map (fR b)).reverse = true := by
    rw [hda, hdb] at heval
    by_cases hEq : q - b = b
    · simp only [hEq, ↓reduceIte] at heval; rw [hEq]; exact heval
    · simp only [hEq, ↓reduceIte] at heval; exact heval
  unfold cCheckPointEval at heval'
  simp only [gcForceBool_eq, gcForceNat_eq, gcForceNatList_eq, gbeq_eq_decide, gblt_eq_decide,
    gble_eq_decide] at heval'
  rw [gcAccumSum_eq q k b nCard hW loss strat cap0 cap1 cap2 ckPrefix useP0 (fR (q - b)) (fR b)
    (fun h => by rw [h]) k 1 0 0 (by omega) hk1] at heval'
  dsimp only at heval'
  rw [Nat.zero_add, Bool.and_eq_true] at heval'
  obtain ⟨hlo_b, hhi_b⟩ := heval'
  have heval' := And.intro (of_decide_eq_true hlo_b) (of_decide_eq_true hhi_b)
  have hf_eq : ∀ R i, fR R (k - i) = deltaMaxNestedTwoCap q (q + 1) k R nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) ds i :=
    fun _ _ => rfl
  have hf_eq0 : ∀ R, fR R 0 = deltaMaxNestedTwoCap q (q + 1) k R nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) ds k := by
    intro R; have := hf_eq R k; rwa [Nat.sub_self] at this
  have hsum_eq : ∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i *
      (max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) i) (fR (q - b) (k - i)) +
       max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) i) (fR b (k - i))) =
      ∑ i ∈ Icc 1 k, prefixWeight q ckPrefix useP0 i *
        gNestedTwoCap q (q + 1) k b nCard hW loss
          (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat cap0) (cPReg q strat cap1) ds i := by
    refine sum_congr rfl fun i _ => ?_; rw [hf_eq, hf_eq]; rfl
  have hgk_eq : max (ellThreeCap (q + 1) k (q - b) nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) k) (fR (q - b) 0) +
      max (ellThreeCap (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2) k) (fR b 0) =
      gNestedTwoCap q (q + 1) k b nCard hW loss
        (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
        (cPReg q strat cap0) (cPReg q strat cap1) ds k := by
    rw [hf_eq0, hf_eq0]; rfl
  have hstot_eq : (if decide (hW = 0) = true then 0 else
      hW * (cSReachNested q (q - b) nCard hW loss ds 0 +
        if decide (q - b = b) = true then cSReachNested q (q - b) nCard hW loss ds 0
        else cSReachNested q b nCard hW loss ds 0)) =
      hW * sNested q (q + 1) b nCard hW loss ds := by
    by_cases hh0 : hW = 0
    · simp [hh0]
    · simp only [hh0, decide_false, Bool.false_eq_true, ↓reduceIte, gcSReachNested_eq hq1]
      by_cases hEq : q - b = b
      · simp only [hEq, decide_true, ↓reduceIte]; unfold sNested sReachNested; rw [hEq]
      · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hsum_eq, hgk_eq, hstot_eq] at heval'
  set cf0 := cap0 - dropBoost
  set cf1 := if cap1 = q then q else cap1 - dropBoost
  set cf2 := if cap2 = q then q else cap2 - dropBoost
  let fF : ℕ → ℕ → ℕ := fun R t =>
    ds.foldl (fun acc d =>
      let h := max hW (max 1 (nCard + d - (q + 1)))
      max acc (dpMonoTwoCap q d R (nCard - h) (cPFan q strat cf0) (cPFan q strat cf1) t -
        billNested q (q + 1) loss nCard hW d)) 0
  have hcf1_eq : (if decide (cap1 = q) = true then q else cap1 - dropBoost) = cf1 := by
    dsimp only [cf1]; by_cases h : cap1 = q <;> simp [h]
  have hcf2_eq : (if decide (cap2 = q) = true then q else cap2 - dropBoost) = cf2 := by
    dsimp only [cf2]; by_cases h : cap2 = q <;> simp [h]
  rw [hcf1_eq, hcf2_eq] at heval'
  by_cases hB : useBoost = true ∧ 0 < ckBoost ∧ 2 ≤ k
  · have hBb : (useBoost && decide (0 < ckBoost) && decide (2 ≤ k)) = true := by
      rw [hB.1, decide_eq_true hB.2.1, decide_eq_true hB.2.2]; rfl
    simp only [hBb, ↓reduceIte] at heval'
    have hdaf : cDeltaList q k (q - b) nCard hW loss strat cf0 cf1 true ds (cZeros k) =
        (List.range k).map (fF (q - b)) := by rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
    have hdbf : cDeltaList q k b nCard hW loss strat cf0 cf1 true ds (cZeros k) =
        (List.range k).map (fF b) := by rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
    rw [hdaf, hdbf] at heval'
    have hk_eq : k = (k - 1) + 1 := by omega
    set mg := cMinBoostDiff q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 (decide (q - b = b))
      (k - 1) 1
      ((List.range k).map (fR (q - b))).reverse ((List.range k).map (fR b)).reverse
      ((List.range k).map (fF (q - b))).reverse ((List.range k).map (fF b)).reverse 0 true
    have hboost_eq : (if decide (q - b = b) = true then
          ckBoost * (q + 1) * cMinBoostDiff q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 true (k - 1) 1
            ((List.range k).map (fR (q - b))).reverse ((List.range k).map (fR (q - b))).reverse
            ((List.range k).map (fF (q - b))).reverse ((List.range k).map (fF (q - b))).reverse 0 true
        else
          ckBoost * (q + 1) * cMinBoostDiff q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 false (k - 1) 1
            ((List.range k).map (fR (q - b))).reverse ((List.range k).map (fR b)).reverse
            ((List.range k).map (fF (q - b))).reverse ((List.range k).map (fF b)).reverse 0 true) =
        ckBoost * (q + 1) * mg := by
      dsimp only [mg]
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
    rw [hboost_eq] at heval'
    refine ⟨mg, fun _ _ _ j hj => ?_, ?_⟩
    · have hms := (gcMinBoostDiff_sound q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2
        (fR (q - b)) (fR b) (fF (q - b)) (fF b) (fun h => by rw [h]) (fun h => by rw [h])
        (k - 1) 1 0 true (by omega) (Or.inr (by omega))).2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
      rw [← hk_eq] at hms
      exact hms
    · rw [ite_eq_left hB]
      have hmid := quad_nat_endpoints (P := prefixTotal q ckPrefix useP0 k + hW)
        (g := gNestedTwoCap q (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat cap0) (cPReg q strat cap1) ds k)
        (R := (∑ j ∈ Icc 1 k, prefixWeight q ckPrefix useP0 j *
          gNestedTwoCap q (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
            (cPReg q strat cap0) (cPReg q strat cap1) ds j) + ckBoost * (q + 1) * mg +
          hW * sNested q (q + 1) b nCard hW loss ds)
        hxLo hxHi
        (by
          have h1 := heval'.1
          rw [show prefixTotal q ckPrefix useP0 k + xLo + hW = prefixTotal q ckPrefix useP0 k + hW + xLo by omega] at h1
          omega)
        (by
          have h2 := heval'.2
          rw [show prefixTotal q ckPrefix useP0 k + xHi + hW = prefixTotal q ckPrefix useP0 k + hW + xHi by omega] at h2
          omega)
      rw [show prefixTotal q ckPrefix useP0 k + x + hW = prefixTotal q ckPrefix useP0 k + hW + x by omega]
      omega
  · have hBb : (useBoost && decide (0 < ckBoost) && decide (2 ≤ k)) = false := by
      rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h1 : useBoost = true
      · by_cases h2 : 0 < ckBoost
        · exact Or.inr fun h3 => hB ⟨h1, h2, h3⟩
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl (by cases useBoost <;> simp_all))
    simp only [hBb, Bool.false_eq_true, ↓reduceIte] at heval'
    refine ⟨0, fun h1 h2 h3 => (hB ⟨h1, h2, h3⟩).elim, ?_⟩
    rw [ite_eq_right hB]
    have hmid := quad_nat_endpoints (P := prefixTotal q ckPrefix useP0 k + hW)
      (g := gNestedTwoCap q (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
        (cPReg q strat cap0) (cPReg q strat cap1) ds k)
      (R := (∑ j ∈ Icc 1 k, prefixWeight q ckPrefix useP0 j *
        gNestedTwoCap q (q + 1) k b nCard hW loss (cPReg q strat cap0) (cPReg q strat cap1) (cPReg q strat cap2)
          (cPReg q strat cap0) (cPReg q strat cap1) ds j) + 0 +
        hW * sNested q (q + 1) b nCard hW loss ds)
      hxLo hxHi
      (by
        have h1 := heval'.1
        rw [show prefixTotal q ckPrefix useP0 k + xLo + hW = prefixTotal q ckPrefix useP0 k + hW + xLo by omega] at h1
        omega)
      (by
        have h2 := heval'.2
        rw [show prefixTotal q ckPrefix useP0 k + xHi + hW = prefixTotal q ckPrefix useP0 k + hW + xHi by omega] at h2
        omega)
    rw [show prefixTotal q ckPrefix useP0 k + x + hW = prefixTotal q ckPrefix useP0 k + hW + x by omega]
    omega

/-! ### 3C. Tier 1 (`cBisectT1`, `cCheckT1K`, `cCheckT1KDown`, `cCheckTier1Q`) Soundness -/

/-- Exact Tier 1 leaf/box disjunction for `(q, k, strat, nx, lb, e, N, x)`. -/
def Tier1Discharged (q k strat lb e N x : ℕ) : Prop :=
  ((q + 1) * k + x + billSubdiag q (q + 1) (e + lb) N (q / 2) ≤ q * (q / 2)) ∨
  ((q + 1) * k + x) * ((q + 1) * k + x - 1) <
    (∑ j ∈ Icc 1 k, (q + 1) *
      gCapTwoCap q k (q / 2) N (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
        (cPReg q strat q) (cPReg q strat q) (cRectDsT1 q) j) +
    x * gCapTwoCap q k (q / 2) N (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
        (cPReg q strat q) (cPReg q strat q) (cRectDsT1 q) k ∨
  (∃ hW b ds,
    hW ≤ N ∧ (hW = 0 ∨ N ≤ q + 1 ∨ (N = q + 2 ∧ 2 ≤ hW)) ∧
    1 ≤ b ∧ b < q ∧ (∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) ∧
    ((q + 1) * k + x + hW) * ((q + 1) * k + x + hW - 1) <
      (∑ j ∈ Icc 1 k, (q + 1) *
        gNestedTwoCap q (q + 1) k b N hW (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
          (cPReg q strat q) (cPReg q strat q) ds j) +
      x * gNestedTwoCap q (q + 1) k b N hW (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
          (cPReg q strat q) (cPReg q strat q) ds k +
      hW * sNested q (q + 1) b N hW (e + lb) ds)

private theorem cBisectT1_sound {q k nx lb strat : ℕ}
    {hints : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ)}
    (hq4 : 4 ≤ q) (hk1 : 1 ≤ k) (hkb : k + 1 ≤ q / 2) (hnx : nx ≤ q + 1) :
    ∀ (fuel e0 e1 x0 x1 : ℕ), e1 + lb ≤ q - 1 →
      cBisectT1 q k (q / 2) nx ((q + 1) * k) lb strat (decide (q - q / 2 = q / 2))
        (dpTblOf q (q - q / 2) strat q k (cRectDsT1 q))
        (dpTblOf q (q / 2) strat q k (cRectDsT1 q)) hints fuel e0 e1 x0 x1 = true →
      ∀ (e N xPrime x : ℕ), e0 ≤ e → e ≤ e1 → x0 ≤ xPrime → xPrime ≤ x1 →
        1 ≤ N → N + xPrime = nx + e →
        (if N = q then xPrime - 1 else xPrime) ≤ x → x ≤ xPrime →
        Tier1Discharged q k strat lb e N x
  | 0, _, _, _, _, _, hcert, _, _, _, _, _, _, _, _, _, _, _, _ => by
    unfold cBisectT1 at hcert; simp at hcert
  | fuel + 1, e0, e1, x0, x1, he1_bd, hcert, e, N, xPrime, x, he0, he1, hx0, hx1, hN1, hNx, hxLo, hxHi => by
    unfold cBisectT1 at hcert
    simp only [gcForceNat_eq, gcNatMin_eq, gblt_eq_decide, gbeq_eq_decide, gble_eq_decide] at hcert
    have hxPrime_le : xPrime ≤ nx + e1 - 1 := by omega
    have hnot_empty : ¬ nx + e1 - 1 < x0 := by omega
    set x1' := min x1 (nx + e1 - 1)
    have hx1' : xPrime ≤ x1' := le_min hx1 hxPrime_le
    have hnot_bad : (decide (e1 < e0) || decide (x1' < x0)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
    simp only [hnot_empty, hnot_bad, decide_false, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hbox : cCheckShiftedBox q k (q / 2) nx ((q + 1) * k) lb strat q 0 e0 e1 x0 x1' 0 true
        (decide (q - q / 2 = q / 2))
        (dpTblOf q (q - q / 2) strat q k (cRectDsT1 q))
        (dpTblOf q (q / 2) strat q k (cRectDsT1 q)) = true
    · rcases cCheckShiftedBox_sound (cap0 := q) (cap1 := q) (useP0 := true) hq4 hk1 hkb hnx he1_bd
          (cRectDsT1_valid hq4) hbox he0 he1 hx0 hx1' hN1 hNx (Nat.zero_le x) hxHi with hlow | hstr
      · exact Or.inl hlow
      · exact Or.inr (Or.inl hstr)
    · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hcert
      by_cases hleaf : e0 = e1 ∧ x0 = x1'
      · have hlb : (decide (e0 = e1) && decide (x0 = x1')) = true := by
          rw [decide_eq_true hleaf.1, decide_eq_true hleaf.2]; rfl
        simp only [hlb, ↓reduceIte] at hcert
        have hee : e = e0 := by omega
        have hxx : xPrime = x0 := by omega
        subst hee; subst hxx
        unfold cCheckT1Leaf at hcert
        simp only [gcForceNat_eq, gbeq_eq_decide] at hcert
        have hNeq : nx + e - xPrime = N := by omega
        rw [hNeq] at hcert
        set xLo' := if decide (N = q) = true then xPrime - 1 else xPrime
        have hxLo_eq : xLo' = if N = q then xPrime - 1 else xPrime := by
          dsimp only [xLo']; by_cases h : N = q <;> simp [h]
        have hxLo' : xLo' ≤ x := hxLo_eq ▸ hxLo
        by_cases hpre : cCheckLeafPrecomp q k (q / 2) nx ((q + 1) * k) lb strat q q q 0 e xPrime xLo'
            true (decide (q - q / 2 = q / 2))
            (dpTblOf q (q - q / 2) strat q k (cRectDsT1 q))
            (dpTblOf q (q / 2) strat q k (cRectDsT1 q)) = true
        · exact Or.inr (Or.inl (cCheckLeafPrecomp_sound (useP0 := true) (by omega) hk1 hpre hNx hxLo' hxHi))
        · simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hcert
          cases hlk : lookupT1Hint k e N hints with
          | none => rw [hlk] at hcert; simp at hcert
          | some val =>
            rcases val with ⟨hW, bH, ds⟩
            rw [hlk] at hcert
            obtain ⟨hhW, hval, hb1, hbq, hds, _, _, hstr⟩ :=
              cCheckPointWith_sound (useP0 := true) (useBoost := false) (by omega) hk1 hcert hxLo' hxHi
            simp only [Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero] at hstr
            exact Or.inr (Or.inr ⟨hW, bH, ds, hhW, hval, hb1, hbq, hds, hstr⟩)
      · have hlb : (decide (e0 = e1) && decide (x0 = x1')) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_cases h1 : e0 = e1
          · exact Or.inr fun h2 => hleaf ⟨h1, h2⟩
          · exact Or.inl h1
        simp only [hlb, Bool.false_eq_true, ↓reduceIte] at hcert
        by_cases he_split : e0 < e1
        · simp only [he_split, decide_true, ↓reduceIte, Bool.and_eq_true] at hcert
          set em := (e0 + e1) / 2
          by_cases hel : e ≤ em
          · exact cBisectT1_sound hq4 hk1 hkb hnx fuel e0 em x0 x1' (by omega) hcert.1 e N xPrime x he0 hel hx0 hx1' hN1 hNx hxLo hxHi
          · exact cBisectT1_sound hq4 hk1 hkb hnx fuel (em + 1) e1 x0 x1' he1_bd hcert.2 e N xPrime x (by omega) he1 hx0 hx1' hN1 hNx hxLo hxHi
        · simp only [he_split, decide_false, Bool.false_eq_true, ↓reduceIte] at hcert
          by_cases hx0_split : x0 = 0 ∧ 2 ≤ x1'
          · have hxb : (decide (x0 = 0) && decide (2 ≤ x1')) = true := by
              rw [decide_eq_true hx0_split.1, decide_eq_true hx0_split.2]; rfl
            simp only [hxb, ↓reduceIte, Bool.and_eq_true] at hcert
            by_cases hxzero : xPrime = 0
            · exact cBisectT1_sound hq4 hk1 hkb hnx fuel e0 e1 0 0 he1_bd hcert.1 e N xPrime x he0 he1 (by omega) (by omega) hN1 hNx hxLo hxHi
            · exact cBisectT1_sound hq4 hk1 hkb hnx fuel e0 e1 1 x1' he1_bd hcert.2 e N xPrime x he0 he1 (by omega) hx1' hN1 hNx hxLo hxHi
          · have hxb : (decide (x0 = 0) && decide (2 ≤ x1')) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              by_cases h1 : x0 = 0
              · exact Or.inr fun h2 => hx0_split ⟨h1, h2⟩
              · exact Or.inl h1
            simp only [hxb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
            set xm := (x0 + x1') / 2
            by_cases hxl : xPrime ≤ xm
            · exact cBisectT1_sound hq4 hk1 hkb hnx fuel e0 e1 x0 xm he1_bd hcert.1 e N xPrime x he0 he1 hx0 hxl hN1 hNx hxLo hxHi
            · exact cBisectT1_sound hq4 hk1 hkb hnx fuel e0 e1 (xm + 1) x1' he1_bd hcert.2 e N xPrime x he0 he1 (by omega) hx1' hN1 hNx hxLo hxHi

private theorem cCheckT1KDown_extract {q b strat : ℕ}
    {hints : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ)} {ds : List ℕ} :
    ∀ (kLen k : ℕ), 1 ≤ k → k ≤ kLen →
      cCheckT1KDown q b strat (decide (q - b = b)) hints kLen
        (dpTblOf q (q - b) strat q kLen ds) (dpTblOf q b strat q kLen ds) = true →
      cCheckT1K q k b strat (decide (q - b = b))
        (dpTblOf q (q - b) strat q k ds) (dpTblOf q b strat q k ds) hints = true
  | 0, _, _, hk, _ => by omega
  | kLen + 1, k, hk1, hkLe, hcert => by
    unfold cCheckT1KDown at hcert
    rw [Bool.and_eq_true] at hcert
    by_cases heq : k = kLen + 1
    · exact heq ▸ hcert.1
    · cases kLen with
      | zero => omega
      | succ kLen' =>
        have h2 := hcert.2
        dsimp only at h2
        rw [gcForceTailTbl_eq, dpTblOf_tail] at h2
        by_cases hEq : q - b = b
        · rw [decide_eq_true hEq, ite_eq_left rfl] at h2
          have hAB : dpTblOf q (q - b) strat q (kLen' + 1) ds = dpTblOf q b strat q (kLen' + 1) ds := by rw [hEq]
          rw [hAB] at h2
          have h2' : cCheckT1KDown q b strat (decide (q - b = b)) hints (kLen' + 1)
              (dpTblOf q (q - b) strat q (kLen' + 1) ds) (dpTblOf q b strat q (kLen' + 1) ds) = true := by
            rw [decide_eq_true hEq, hAB]; exact h2
          exact cCheckT1KDown_extract (kLen' + 1) k hk1 (by omega) h2'
        · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, gcForceTailTbl_eq, dpTblOf_tail] at h2
          have h2' : cCheckT1KDown q b strat (decide (q - b = b)) hints (kLen' + 1)
              (dpTblOf q (q - b) strat q (kLen' + 1) ds) (dpTblOf q b strat q (kLen' + 1) ds) = true := by
            rw [decide_eq_false hEq]; exact h2
          exact cCheckT1KDown_extract (kLen' + 1) k hk1 (by omega) h2'

theorem tier1_q_cert {q : ℕ} (hlo : 30 ≤ q) (hhi : q ≤ 87) (hne31 : q ≠ 31) :
    cCheckTier1Q q = true := by
  by_cases h46 : 46 ≤ q
  · by_cases h67 : 67 ≤ q
    · exact cCheckRange_sound cert_tier1_67_87 h67 (by omega)
    · exact cCheckRange_sound cert_tier1_46_66 h46 (by omega)
  · apply cCheckList_sound cert_tier1_30_45
    have hcases : q = 30 ∨ q = 32 ∨ q = 33 ∨ q = 34 ∨ q = 35 ∨ q = 36 ∨ q = 37 ∨ q = 38 ∨
        q = 39 ∨ q = 40 ∨ q = 41 ∨ q = 42 ∨ q = 43 ∨ q = 44 ∨ q = 45 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Complete Tier 1 Certificate Extraction (`30 ≤ q ≤ 87, q ≠ 31`):**
Discharges EVERY valid `(k, e, N, x)` in Tier 1 into `Tier1Discharged`! -/
theorem tier1_cert_sound {q k e N xPrime x : ℕ}
    (hlo : 30 ≤ q) (hhi : q ≤ 87) (hne31 : q ≠ 31)
    (hk1 : 1 ≤ k) (hkMax : k ≤ cTier1KMax q)
    (hN1 : 1 ≤ N)
    (he_bd : e + (if cTier1Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
                  else if cTier1Strat q = 1 then 0
                  else (if k = q / 2 - 2 then 1 else 0)) ≤ q - 1)
    (hNx : N + xPrime = (if cTier1Strat q = 2 ∧ k = q / 2 - 1 then q else q + 1) + e)
    (hxLo : (if N = q then xPrime - 1 else xPrime) ≤ x) (hxHi : x ≤ xPrime) :
    Tier1Discharged q k (cTier1Strat q)
      (if cTier1Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
       else if cTier1Strat q = 1 then 0
       else (if k = q / 2 - 2 then 1 else 0)) e N x := by
  have hcert := tier1_q_cert hlo hhi hne31
  unfold cCheckTier1Q at hcert
  simp only [gcForceNat_eq, gcForceBool_eq, gcForceNatList_eq, gcForceTbl_eq, gbeq_eq_decide,
    dpTblOf_eq_map] at hcert
  set b := q / 2
  set strat := cTier1Strat q
  set kMax := cTier1KMax q
  have hkb : k + 1 ≤ b := by
    have hkM_le : kMax ≤ b - 1 := by
      dsimp only [kMax, b]; unfold cTier1KMax; simp only [gbeq_eq_decide, gble_eq_decide]; split_ifs <;> omega
    omega
  have hT1KDown : cCheckT1KDown q b strat (decide (q - b = b)) (tier1HintsFor q) kMax
      (dpTblOf q (q - b) strat q kMax (cRectDsT1 q)) (dpTblOf q b strat q kMax (cRectDsT1 q)) = true := by
    by_cases hEq : q - b = b
    · have hAB : dpTblOf q (q - b) strat q kMax (cRectDsT1 q) = dpTblOf q b strat q kMax (cRectDsT1 q) := by rw [hEq]
      rw [decide_eq_true hEq, ite_eq_left rfl] at hcert
      rw [decide_eq_true hEq, ← hAB]; exact hcert
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true] at hcert
      rw [decide_eq_false hEq]; exact hcert
  have hT1K := cCheckT1KDown_extract kMax k hk1 hkMax hT1KDown
  unfold cCheckT1K at hT1K
  simp only [gcForceNat_eq, gbeq_eq_decide] at hT1K
  set lb := if strat = 0 then (if k = b - 1 then 1 else 0)
            else if strat = 1 then 0
            else (if k = b - 2 then 1 else 0)
  set nx := if strat = 2 ∧ k = b - 1 then q else q + 1
  have hlb_eq : (if decide (strat = 0) = true then (if decide (k = b - 1) = true then 1 else 0)
      else if decide (strat = 1) = true then 0
      else if decide (k = b - 2) = true then 1 else 0) = lb := by
    dsimp only [lb]
    by_cases h0 : strat = 0 <;> by_cases h1 : strat = 1 <;>
      by_cases hk1' : k = b - 1 <;> by_cases hk2' : k = b - 2 <;> simp [h0, h1, hk1', hk2']
  have hnx_eq : (if (decide (strat = 2) && decide (k = b - 1)) = true then q else q + 1) = nx := by
    dsimp only [nx]
    by_cases h2 : strat = 2 <;> by_cases hk1' : k = b - 1 <;> simp [h2, hk1']
  rw [hlb_eq, hnx_eq] at hT1K
  by_cases hlow : lb = 0 ∧ nx = q + 1 ∧ cCheckLowDepthRS q k = true
  · left
    obtain ⟨hlb0, hnx0, hlowC⟩ := hlow
    rw [hlb0, Nat.add_zero]
    exact cCheckLowDepthRS_implies (by omega) (by omega) hN1 (by omega) hlowC
  · have hlowB : (decide (lb = 0) && decide (nx = q + 1) && cCheckLowDepthRS q k) = false := by
      rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h1 : lb = 0
      · by_cases h2 : nx = q + 1
        · exact Or.inr (by cases hc : cCheckLowDepthRS q k <;> simp_all)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    simp only [hlowB, Bool.false_eq_true, ↓reduceIte] at hT1K
    have hnx_le : nx ≤ q + 1 := by dsimp only [nx]; split_ifs <;> omega
    exact cBisectT1_sound (by omega) hk1 hkb hnx_le 18 0 (q - 1 - lb) 0 (nx + (q - 1 - lb) - 1)
      (by omega) hT1K e N xPrime x (Nat.zero_le e) (by omega) (Nat.zero_le xPrime) (by omega)
      hN1 hNx hxLo hxHi

/-! ### 4. Tier 2 (`9..29, 31`) Complete Fan-Budget Certificate Soundness (`tier2_cert_sound`) -/

/-- Precomputed per-`c_k` reversed DP table list for `ck = ck0 .. ck0 + nCk - 1`. -/
def ckListOf (q b strat kLen : ℕ) (ds : List ℕ) (nCk ck0 : ℕ) :
    List (ℕ × List (ℕ × List ℕ) × List (ℕ × List ℕ)) :=
  (List.range nCk).map (fun i =>
    (ck0 + i, dpTblOf q (q - b) strat (ck0 + i) kLen ds, dpTblOf q b strat (ck0 + i) kLen ds))

private theorem cBuildCkList_eq (q b strat kLen : ℕ) (ds : List ℕ) :
    ∀ (nCk ck0 : ℕ),
      cBuildCkList q b strat kLen (decide (q - b = b)) ds nCk ck0 =
        ckListOf q b strat kLen ds nCk ck0
  | 0, _ => rfl
  | nCk + 1, ck0 => by
    unfold cBuildCkList ckListOf
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, gcForceTbl_eq, dpTblOf_eq_map]
    simp only [Nat.add_zero]
    have hshift : (List.range nCk).map
        ((fun i => (ck0 + i, dpTblOf q (q - b) strat (ck0 + i) kLen ds, dpTblOf q b strat (ck0 + i) kLen ds)) ∘ Nat.succ) =
        ckListOf q b strat kLen ds nCk (ck0 + 1) := by
      unfold ckListOf
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      rw [show ck0 + (i + 1) = (ck0 + 1) + i by omega]
    rw [hshift]
    by_cases hEq : q - b = b
    · have hAB : dpTblOf q (q - b) strat ck0 kLen ds = dpTblOf q b strat ck0 kLen ds := by rw [hEq]
      rw [decide_eq_true hEq, ite_eq_left rfl, hAB]
      have ih := cBuildCkList_eq q b strat kLen ds nCk (ck0 + 1)
      rw [decide_eq_true hEq] at ih
      rw [ih]
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, gcForceTbl_eq, dpTblOf_eq_map]
      have ih := cBuildCkList_eq q b strat kLen ds nCk (ck0 + 1)
      rw [decide_eq_false hEq] at ih
      rw [ih]

private theorem gcForceCkList_eq {α : Type} (q b strat kLen : ℕ) (ds : List ℕ) :
    ∀ (nCk ck0 : ℕ) (f : List (ℕ × List (ℕ × List ℕ) × List (ℕ × List ℕ)) → α),
      cForceCkList (decide (q - b = b)) (ckListOf q b strat kLen ds nCk ck0) f =
        f (ckListOf q b strat kLen ds nCk ck0)
  | 0, _, _ => rfl
  | nCk + 1, ck0, f => by
    unfold ckListOf
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    have hshift : (List.range nCk).map
        ((fun i => (ck0 + i, dpTblOf q (q - b) strat (ck0 + i) kLen ds, dpTblOf q b strat (ck0 + i) kLen ds)) ∘ Nat.succ) =
        ckListOf q b strat kLen ds nCk (ck0 + 1) := by
      unfold ckListOf
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      rw [show ck0 + (i + 1) = (ck0 + 1) + i by omega]
    rw [hshift]
    unfold cForceCkList
    simp only [gcForceNat_eq, gcForceTbl_eq]
    by_cases hEq : q - b = b
    · have hAB : dpTblOf q (q - b) strat ck0 kLen ds = dpTblOf q b strat ck0 kLen ds := by rw [hEq]
      rw [decide_eq_true hEq, ite_eq_left rfl, hAB]
      have ih := gcForceCkList_eq q b strat kLen ds nCk (ck0 + 1)
        (fun rest' => f ((ck0, dpTblOf q b strat ck0 kLen ds, dpTblOf q b strat ck0 kLen ds) :: rest'))
      rw [decide_eq_true hEq] at ih
      exact ih
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
      have ih := gcForceCkList_eq q b strat kLen ds nCk (ck0 + 1)
        (fun rest' => f ((ck0, dpTblOf q (q - b) strat ck0 kLen ds, dpTblOf q b strat ck0 kLen ds) :: rest'))
      rw [decide_eq_false hEq] at ih
      exact ih

private theorem gcForceTailCkList_eq {α : Type} (q b strat k : ℕ) (ds : List ℕ) :
    ∀ (nCk ck0 : ℕ) (f : List (ℕ × List (ℕ × List ℕ) × List (ℕ × List ℕ)) → α),
      cForceTailCkList (decide (q - b = b)) (ckListOf q b strat (k + 1) ds nCk ck0) f =
        f (ckListOf q b strat k ds nCk ck0)
  | 0, _, _ => rfl
  | nCk + 1, ck0, f => by
    unfold ckListOf
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    have hshift1 : (List.range nCk).map
        ((fun i => (ck0 + i, dpTblOf q (q - b) strat (ck0 + i) (k + 1) ds, dpTblOf q b strat (ck0 + i) (k + 1) ds)) ∘ Nat.succ) =
        ckListOf q b strat (k + 1) ds nCk (ck0 + 1) := by
      unfold ckListOf
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      rw [show ck0 + (i + 1) = (ck0 + 1) + i by omega]
    have hshift0 : (List.range nCk).map
        ((fun i => (ck0 + i, dpTblOf q (q - b) strat (ck0 + i) k ds, dpTblOf q b strat (ck0 + i) k ds)) ∘ Nat.succ) =
        ckListOf q b strat k ds nCk (ck0 + 1) := by
      unfold ckListOf
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      rw [show ck0 + (i + 1) = (ck0 + 1) + i by omega]
    rw [hshift1]
    unfold cForceTailCkList
    rw [gcForceTailTbl_eq, dpTblOf_tail]
    rw [List.map_cons, List.map_map, hshift0]
    simp only [Nat.add_zero]
    by_cases hEq : q - b = b
    · have hAB : dpTblOf q (q - b) strat ck0 k ds = dpTblOf q b strat ck0 k ds := by rw [hEq]
      rw [decide_eq_true hEq, ite_eq_left rfl, hAB]
      have ih := gcForceTailCkList_eq q b strat k ds nCk (ck0 + 1)
        (fun rest' => f ((ck0, dpTblOf q b strat ck0 k ds, dpTblOf q b strat ck0 k ds) :: rest'))
      rw [decide_eq_true hEq] at ih
      exact ih
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, gcForceTailTbl_eq, dpTblOf_tail]
      have ih := gcForceTailCkList_eq q b strat k ds nCk (ck0 + 1)
        (fun rest' => f ((ck0, dpTblOf q (q - b) strat ck0 k ds, dpTblOf q b strat ck0 k ds) :: rest'))
      rw [decide_eq_false hEq] at ih
      exact ih

/-- Unified Tier 2 leaf/box discharge predicate for `(q, k, ck, dcF, dc2F, e, N, x)`. -/
def Tier2Discharged (q k ck dcF dc2F e N x : ℕ) : Prop :=
  let b := q / 2
  let strat := cTier2Strat q
  let a1 := if strat = 2 ∧ b ≤ k + 1 then 1 else 0
  let a2 := if strat = 0 then (if k = b - 1 then 1 else 0)
            else if strat = 2 then (if b ≤ k + 2 then 1 else 0)
            else 0
  let lb := (a2 - a1) + dc2F
  let cap1 := if dcF = 1 then q else ck
  let boxCap2 := if dcF = 1 ∨ dc2F = 1 ∨ (strat = 2 ∧ k = b - 1) then q else ck
  let isW4Top := strat = 2 ∧ k = b - 1 ∧ dcF = 0 ∧ dc2F = 0 ∧ q ≤ 24
  let dropB := if dcF = 0 ∧ dc2F = 0 then
      if strat = 2 ∧ k = b - 1 then (if 2 * ck < b then 1 else 0) else 1
    else 0
  -- 1. Standalone 13-singleton whitelist (discharged by Section 5 certificates!)
  (cIsSpecialTier2 q k ck dcF dc2F e N = true) ∨
  -- 2. Low-depth kill at `dL = q / 2`
  (cPMin q ck k + x + billSubdiag q (q + 1) (e + lb) N b ≤ q * b) ∨
  -- 3. Fast Path 1: `useP0 = true`, `cap = q` (`D(D+1)` monotonicity reduction!)
  (((q + 1) * k + x) * ((q + 1) * k + x - 1) <
    (∑ j ∈ Icc 1 k, (q + 1) *
      gCapTwoCap q k b N (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
        (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) j) +
    x * gCapTwoCap q k b N (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
        (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) k) ∨
  -- 4. Precomputed `gCapTwoCap` (`hW = 0, b = q / 2, useP0 = false`)
  (∃ cap0' cap1' cap2' dpCap',
    ck ≤ cap0' ∧ cap1 ≤ cap1' ∧ boxCap2 ≤ cap2' ∧ cap1 ≤ dpCap' ∧
    cap0' ≤ cap1' ∧ cap1' ≤ cap2' ∧ cap2' ≤ q ∧ dpCap' ≤ q ∧
    (cPMin q ck k + x) * (cPMin q ck k + x - 1) <
      (∑ j ∈ Icc 1 k, cDPMin q ck j *
        gCapTwoCap q k b N (e + lb) (cPReg q strat cap0') (cPReg q strat cap1') (cPReg q strat cap2')
          (cPReg q strat dpCap') (cPReg q strat dpCap') (cRectDsT2 q) j) +
      x * gCapTwoCap q k b N (e + lb) (cPReg q strat cap0') (cPReg q strat cap1') (cPReg q strat cap2')
          (cPReg q strat dpCap') (cPReg q strat dpCap') (cRectDsT2 q) k) ∨
  -- 5. Exact pointwise `gNestedTwoCap` (with optional sound `min_j` `P_boost` and `caseA` flag!)
  (∃ (hW bH : ℕ) (ds : List ℕ) (useBoost isCaseA : Bool) (minGain : ℕ),
    hW ≤ N ∧ (hW = 0 ∨ N ≤ q + 1 ∨ (N = q + 2 ∧ 2 ≤ hW)) ∧
    1 ≤ bH ∧ bH < q ∧ (∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) ∧
    (useBoost = true → dcF = 0 ∧ dc2F = 0) ∧
    (isCaseA = true → isW4Top ∧ x = 0 ∧ e ≤ 1) ∧
    (let cap2Use := if isCaseA then ck else boxCap2
     let cf0 := ck - dropB
     let cf1 := if cap1 = q then q else cap1 - dropB
     let cf2 := if cap2Use = q then q else cap2Use - dropB
     (useBoost = true → 0 < ck → 2 ≤ k → ∀ j ∈ Icc 1 (k - 1),
       minGain ≤
         gNestedTwoCap q (q + 1) k bH N hW (e + lb)
           (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2)
           (cPFan q strat cf0) (cPFan q strat cf1) ds j -
         gNestedTwoCap q (q + 1) k bH N hW (e + lb)
           (cPReg q strat ck) (cPReg q strat cap1) (cPReg q strat cap2Use)
           (cPReg q strat ck) (cPReg q strat cap1) ds j) ∧
     (cPMin q ck k + x + hW) * (cPMin q ck k + x + hW - 1) <
       (∑ j ∈ Icc 1 k, cDPMin q ck j *
         gNestedTwoCap q (q + 1) k bH N hW (e + lb)
           (cPReg q strat ck) (cPReg q strat cap1) (cPReg q strat cap2Use)
           (cPReg q strat ck) (cPReg q strat cap1) ds j) +
       (if useBoost = true ∧ 0 < ck ∧ 2 ≤ k then ck * (q + 1) * minGain else 0) +
       x * gNestedTwoCap q (q + 1) k bH N hW (e + lb)
         (cPReg q strat ck) (cPReg q strat cap1) (cPReg q strat cap2Use)
         (cPReg q strat ck) (cPReg q strat cap1) ds k +
       hW * sNested q (q + 1) bH N hW (e + lb) ds))

private theorem cBisectT2_sound {q k ck dcF dc2F : ℕ}
    {hints : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ)}
    (hq4 : 4 ≤ q) (hk1 : 1 ≤ k) (hkb : k + 1 ≤ q / 2) (hck : ck ≤ k / 2)
    (hdcF : dcF ≤ 1) (hdc2F : dc2F ≤ 1) :
    let b := q / 2
    let strat := cTier2Strat q
    let a1 := if strat = 2 ∧ b ≤ k + 1 then 1 else 0
    let a2 := if strat = 0 then (if k = b - 1 then 1 else 0)
              else if strat = 2 then (if b ≤ k + 2 then 1 else 0) else 0
    let lb := (a2 - a1) + dc2F
    let nx := q + 1 - a1 - dcF
    let cap1 := if dcF = 1 then q else ck
    let boxCap2 := if dcF = 1 ∨ dc2F = 1 ∨ (strat = 2 ∧ k = b - 1) then q else ck
    let isW4TopB := decide (strat = 2 ∧ k = b - 1 ∧ dcF = 0 ∧ dc2F = 0 ∧ q ≤ 24)
    let dropB := if dcF = 0 ∧ dc2F = 0 then
        if strat = 2 ∧ k = b - 1 then (if 2 * ck < b then 1 else 0) else 1
      else 0
    ∀ (fuel e0 e1 x0 x1 : ℕ), e1 + lb ≤ q - 1 →
      cBisectT2 q k b nx (cPMin q ck k) lb strat ck dcF dc2F ck cap1 boxCap2 dropB
        (decide (q - b = b)) isW4TopB
        (dpTblOf q (q - b) strat cap1 k (cRectDsT2 q))
        (dpTblOf q b strat cap1 k (cRectDsT2 q)) hints fuel e0 e1 x0 x1 = true →
      ∀ (e N xPrime x : ℕ), e0 ≤ e → e ≤ e1 → x0 ≤ xPrime → xPrime ≤ x1 →
        1 ≤ N → N + xPrime = nx + e →
        (if dcF = 1 then 0 else xPrime) ≤ x → x ≤ xPrime →
        Tier2Discharged q k ck dcF dc2F e N x := by
  intro b strat a1 a2 lb nx cap1 boxCap2 isW4TopB dropB fuel
  induction fuel with
  | zero =>
    intro e0 e1 x0 x1 _ hcert; unfold cBisectT2 at hcert; simp at hcert
  | succ fuel ih =>
    intro e0 e1 x0 x1 he1_bd hcert e N xPrime x he0 he1 hx0 hx1 hN1 hNx hxLo hxHi
    unfold cBisectT2 at hcert
    simp only [gcForceNat_eq, gcNatMin_eq, gblt_eq_decide, gbeq_eq_decide, gble_eq_decide] at hcert
    have hxPrime_le : xPrime ≤ nx + e1 - 1 := by omega
    have hnot_empty : ¬ nx + e1 - 1 < x0 := by omega
    set x1' := min x1 (nx + e1 - 1)
    have hx1' : xPrime ≤ x1' := le_min hx1 hxPrime_le
    have hnot_bad : (decide (e1 < e0) || decide (x1' < x0)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
    simp only [hnot_empty, hnot_bad, decide_false, Bool.false_eq_true, ↓reduceIte] at hcert
    set xEval := if decide (dcF = 1) = true then 0 else x0
    have hxEval_le : xEval ≤ x := by
      dsimp only [xEval]
      by_cases h1 : dcF = 1
      · simp [h1]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right h1] at hxLo; omega
    have hnx_le : nx ≤ q + 1 := by dsimp only [nx]; omega
    have hck_cap1 : ck ≤ cap1 := by dsimp only [cap1]; split_ifs <;> omega
    have hcap1_box : cap1 ≤ boxCap2 := by dsimp only [cap1, boxCap2]; split_ifs <;> omega
    have hbox_q : boxCap2 ≤ q := by dsimp only [boxCap2]; split_ifs <;> omega
    have hcap1_q : cap1 ≤ q := by omega
    by_cases hbox : cCheckShiftedBox q k b nx (cPMin q ck k) lb strat boxCap2 ck e0 e1 x0 x1' xEval
        false (decide (q - b = b))
        (dpTblOf q (q - b) strat cap1 k (cRectDsT2 q))
        (dpTblOf q b strat cap1 k (cRectDsT2 q)) = true
    · rcases cCheckShiftedBox_sound (cap0 := ck) (cap1 := cap1) (useP0 := false) hq4 hk1 hkb hnx_le he1_bd
          (cRectDsT2_valid hq4) hbox he0 he1 hx0 hx1' hN1 hNx hxEval_le hxHi with hlow | hstr
      · exact Or.inr (Or.inl hlow)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ck, cap1, boxCap2, cap1,
          le_rfl, le_rfl, le_rfl, le_rfl, hck_cap1, hcap1_box, hbox_q, hcap1_q, hstr⟩)))
    · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hcert
      by_cases hleaf : e0 = e1 ∧ x0 = x1'
      · have hlb : (decide (e0 = e1) && decide (x0 = x1')) = true := by
          rw [decide_eq_true hleaf.1, decide_eq_true hleaf.2]; rfl
        simp only [hlb, ↓reduceIte] at hcert
        have hee : e = e0 := by omega
        have hxx : xPrime = x0 := by omega
        subst hee; subst hxx
        unfold cCheckT2Leaf at hcert
        simp only [gcForceNat_eq, gbeq_eq_decide] at hcert
        have hNeq : nx + e - xPrime = N := by omega
        rw [hNeq] at hcert
        by_cases hsp : cIsSpecialTier2 q k ck dcF dc2F e N = true
        · exact Or.inl hsp
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hcert
          set xLo' := if decide (dcF = 1) = true then 0 else xPrime
          have hxLo' : xLo' ≤ x := by
            dsimp only [xLo']
            by_cases h1 : dcF = 1
            · simp [h1]
            · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; rwa [ite_eq_right h1] at hxLo
          by_cases hpre : cCheckLeafPrecomp q k b nx (cPMin q ck k) lb strat ck cap1 boxCap2 ck
              e xPrime xLo' false (decide (q - b = b))
              (dpTblOf q (q - b) strat cap1 k (cRectDsT2 q))
              (dpTblOf q b strat cap1 k (cRectDsT2 q)) = true
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ck, cap1, boxCap2, cap1,
              le_rfl, le_rfl, le_rfl, le_rfl, hck_cap1, hcap1_box, hbox_q, hcap1_q,
              cCheckLeafPrecomp_sound (useP0 := false) (by omega) hk1 hpre hNx hxLo' hxHi⟩)))
          · simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hcert
            cases hlk : lookupT2Hint k ck dcF dc2F e N hints with
            | none => rw [hlk] at hcert; simp at hcert
            | some val =>
              rcases val with ⟨hW, bH, ds, ub, cA⟩
              rw [hlk] at hcert
              dsimp only at hcert
              simp only [gble_eq_decide, Bool.and_eq_true, Bool.or_eq_true,
                decide_eq_true_eq] at hcert
              obtain ⟨⟨hubOk, hcAOk⟩, hpt⟩ := hcert
              set useBoost := decide (ub = 1)
              set isCaseA := decide (cA = 1)
              have hcap2_eq : (if cA = 1 then ck else boxCap2) =
                  (if isCaseA then ck else boxCap2) := by
                dsimp only [isCaseA]; by_cases h : cA = 1 <;> simp [h]
              rw [hcap2_eq] at hpt
              obtain ⟨hhW, hval, hb1, hbq, hds, minGain, hmg, hstr⟩ :=
                cCheckPointWith_sound (useP0 := false) (useBoost := useBoost) (by omega) hk1 hpt hxLo' hxHi
              have hub_imp : useBoost = true → dcF = 0 ∧ dc2F = 0 := by
                intro h1
                have hub1 : ub = 1 := of_decide_eq_true h1
                rcases hubOk with h0 | h00
                · omega
                · exact h00
              have hcA_imp : isCaseA = true → (strat = 2 ∧ k = b - 1 ∧ dcF = 0 ∧ dc2F = 0 ∧ q ≤ 24) ∧ x = 0 ∧ e ≤ 1 := by
                intro h1
                have hcA1 : cA = 1 := of_decide_eq_true h1
                rcases hcAOk with h0 | ⟨⟨hw4, hx0'⟩, he1'⟩
                · omega
                · exact ⟨of_decide_eq_true hw4, by omega, he1'⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hW, bH, ds, useBoost, isCaseA, minGain,
                hhW, hval, hb1, hbq, hds, hub_imp, hcA_imp, hmg, hstr⟩)))
      · have hlb : (decide (e0 = e1) && decide (x0 = x1')) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_cases h1 : e0 = e1
          · exact Or.inr fun h2 => hleaf ⟨h1, h2⟩
          · exact Or.inl h1
        simp only [hlb, Bool.false_eq_true, ↓reduceIte] at hcert
        by_cases he_split : e0 < e1
        · simp only [he_split, decide_true, ↓reduceIte, Bool.and_eq_true] at hcert
          set em := (e0 + e1) / 2
          by_cases hel : e ≤ em
          · exact ih e0 em x0 x1' (by omega) hcert.1 e N xPrime x he0 hel hx0 hx1' hN1 hNx hxLo hxHi
          · exact ih (em + 1) e1 x0 x1' he1_bd hcert.2 e N xPrime x (by omega) he1 hx0 hx1' hN1 hNx hxLo hxHi
        · simp only [he_split, decide_false, Bool.false_eq_true, ↓reduceIte] at hcert
          by_cases hx0_split : x0 = 0 ∧ 2 ≤ x1'
          · have hxb : (decide (x0 = 0) && decide (2 ≤ x1')) = true := by
              rw [decide_eq_true hx0_split.1, decide_eq_true hx0_split.2]; rfl
            simp only [hxb, ↓reduceIte, Bool.and_eq_true] at hcert
            by_cases hxzero : xPrime = 0
            · exact ih e0 e1 0 0 he1_bd hcert.1 e N xPrime x he0 he1 (by omega) (by omega) hN1 hNx hxLo hxHi
            · exact ih e0 e1 1 x1' he1_bd hcert.2 e N xPrime x he0 he1 (by omega) hx1' hN1 hNx hxLo hxHi
          · have hxb : (decide (x0 = 0) && decide (2 ≤ x1')) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              by_cases h1 : x0 = 0
              · exact Or.inr fun h2 => hx0_split ⟨h1, h2⟩
              · exact Or.inl h1
            simp only [hxb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
            set xm := (x0 + x1') / 2
            by_cases hxl : xPrime ≤ xm
            · exact ih e0 e1 x0 xm he1_bd hcert.1 e N xPrime x he0 he1 hx0 hxl hN1 hNx hxLo hxHi
            · exact ih e0 e1 (xm + 1) x1' he1_bd hcert.2 e N xPrime x he0 he1 (by omega) hx1' hN1 hNx hxLo hxHi

private theorem cCheckT2KDown_extract {q b strat nCk : ℕ}
    {hints : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ)} {ds : List ℕ} :
    ∀ (kLen k : ℕ), 1 ≤ k → k ≤ kLen →
      cCheckT2KDown q b strat (decide (q - b = b)) hints kLen
        (dpTblOf q (q - b) strat q kLen ds) (dpTblOf q b strat q kLen ds)
        (ckListOf q b strat kLen ds nCk 0) = true →
      cCheckT2K q k b strat (decide (q - b = b))
        (dpTblOf q (q - b) strat q k ds) (dpTblOf q b strat q k ds)
        (ckListOf q b strat k ds nCk 0) hints = true
  | 0, _, _, hk, _ => by omega
  | kLen + 1, k, hk1, hkLe, hcert => by
    unfold cCheckT2KDown at hcert
    rw [Bool.and_eq_true] at hcert
    by_cases heq : k = kLen + 1
    · exact heq ▸ hcert.1
    · cases kLen with
      | zero => omega
      | succ kLen' =>
        have h2 := hcert.2
        dsimp only at h2
        rw [gcForceTailTbl_eq, dpTblOf_tail, gcForceTailCkList_eq] at h2
        by_cases hEq : q - b = b
        · rw [decide_eq_true hEq, ite_eq_left rfl] at h2
          have hAB : dpTblOf q (q - b) strat q (kLen' + 1) ds = dpTblOf q b strat q (kLen' + 1) ds := by rw [hEq]
          rw [hAB] at h2
          have h2' : cCheckT2KDown q b strat (decide (q - b = b)) hints (kLen' + 1)
              (dpTblOf q (q - b) strat q (kLen' + 1) ds) (dpTblOf q b strat q (kLen' + 1) ds)
              (ckListOf q b strat (kLen' + 1) ds nCk 0) = true := by
            rw [decide_eq_true hEq, hAB]; exact h2
          exact cCheckT2KDown_extract (kLen' + 1) k hk1 (by omega) h2'
        · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, gcForceTailTbl_eq, dpTblOf_tail] at h2
          have h2' : cCheckT2KDown q b strat (decide (q - b = b)) hints (kLen' + 1)
              (dpTblOf q (q - b) strat q (kLen' + 1) ds) (dpTblOf q b strat q (kLen' + 1) ds)
              (ckListOf q b strat (kLen' + 1) ds nCk 0) = true := by
            rw [decide_eq_false hEq]; exact h2
          exact cCheckT2KDown_extract (kLen' + 1) k hk1 (by omega) h2'

private theorem cCheckT2CkList_extract {q k b a1 lb0 strat : ℕ} {ds : List ℕ}
    {hints : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ)} :
    ∀ (nCk ck0 ck : ℕ), ck0 ≤ ck → ck < ck0 + nCk → ck ≤ k / 2 →
      cCheckT2CkList q k b a1 lb0 strat (decide (q - b = b))
        (dpTblOf q (q - b) strat q k ds) (dpTblOf q b strat q k ds) hints
        (ckListOf q b strat k ds nCk ck0) = true →
      cCheckShiftedBox q k b (q + 1 - a1) (cPMin q ck k) lb0 strat q ck 0 (q - 1 - lb0) 0
          ((q + 1 - a1) + (q - 1 - lb0) - 1) 0 false (decide (q - b = b))
          (dpTblOf q (q - b) strat q k ds) (dpTblOf q b strat q k ds) = true ∨
      (cCheckT2Dc q k b a1 lb0 strat ck 0 (cPMin q ck k) (decide (q - b = b))
          (dpTblOf q (q - b) strat ck k ds) (dpTblOf q b strat ck k ds) hints = true ∧
       cCheckT2Dc q k b a1 lb0 strat ck 1 (cPMin q ck k) (decide (q - b = b))
          (dpTblOf q (q - b) strat q k ds) (dpTblOf q b strat q k ds) hints = true)
  | 0, _, _, _, hlt, _, _ => by omega
  | nCk + 1, ck0, ck, hlo, hhi, hck, hcert => by
    unfold ckListOf at hcert
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero] at hcert
    have hshift : (List.range nCk).map
        ((fun i => (ck0 + i, dpTblOf q (q - b) strat (ck0 + i) k ds, dpTblOf q b strat (ck0 + i) k ds)) ∘ Nat.succ) =
        ckListOf q b strat k ds nCk (ck0 + 1) := by
      unfold ckListOf
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      rw [show ck0 + (i + 1) = (ck0 + 1) + i by omega]
    rw [hshift] at hcert
    unfold cCheckT2CkList at hcert
    simp only [gblt_eq_decide, gcForceNat_eq] at hcert
    have hnotgt : ¬ k / 2 < ck0 := by omega
    simp only [hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
    by_cases hEq : ck = ck0
    · subst hEq
      have h1 := hcert.1
      by_cases hfast : cCheckShiftedBox q k b (q + 1 - a1) (cPMin q ck k) lb0 strat q ck 0 (q - 1 - lb0) 0
          ((q + 1 - a1) + (q - 1 - lb0) - 1) 0 false (decide (q - b = b))
          (dpTblOf q (q - b) strat q k ds) (dpTblOf q b strat q k ds) = true
      · exact Or.inl hfast
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
        exact Or.inr h1
    · exact cCheckT2CkList_extract nCk (ck0 + 1) ck (by omega) (by omega) hck hcert.2

theorem tier2_q_cert {q : ℕ} (hlo : 9 ≤ q) (hhi : q ≤ 31) (hne30 : q ≠ 30) :
    cCheckTier2Q q = true := by
  have hcases : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨
      q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 ∨ q = 25 ∨
      q = 26 ∨ q = 27 ∨ q = 28 ∨ q = 29 ∨ q = 31 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cCheckList_sound cert_tier2_9_13 (by decide)
  · exact cCheckList_sound cert_tier2_9_13 (by decide)
  · exact cCheckList_sound cert_tier2_9_13 (by decide)
  · exact cCheckList_sound cert_tier2_9_13 (by decide)
  · exact cCheckList_sound cert_tier2_9_13 (by decide)
  · exact cCheckList_sound cert_tier2_14_16 (by decide)
  · exact cCheckList_sound cert_tier2_14_16 (by decide)
  · exact cCheckList_sound cert_tier2_14_16 (by decide)
  · exact cCheckList_sound cert_tier2_17_19 (by decide)
  · exact cCheckList_sound cert_tier2_17_19 (by decide)
  · exact cCheckList_sound cert_tier2_17_19 (by decide)
  · exact cCheckList_sound cert_tier2_20_22 (by decide)
  · exact cCheckList_sound cert_tier2_20_22 (by decide)
  · exact cCheckList_sound cert_tier2_20_22 (by decide)
  · exact cCheckList_sound cert_tier2_23_25 (by decide)
  · exact cCheckList_sound cert_tier2_23_25 (by decide)
  · exact cCheckList_sound cert_tier2_23_25 (by decide)
  · exact cCheckList_sound cert_tier2_26_31 (by decide)
  · exact cCheckList_sound cert_tier2_26_31 (by decide)
  · exact cCheckList_sound cert_tier2_26_31 (by decide)
  · exact cCheckList_sound cert_tier2_26_31 (by decide)
  · exact cCheckList_sound cert_tier2_26_31 (by decide)

/-- **Complete Tier 2 Certificate Extraction (`9 ≤ q ≤ 31, q ≠ 30`):**
Discharges EVERY valid `(k, ck, dcF, dc2F, e, N, x)` in Tier 2 into `Tier2Discharged`! -/
theorem tier2_cert_sound {q k ck dcF dc2F e N xPrime x : ℕ}
    (hlo : 9 ≤ q) (hhi : q ≤ 31) (hne30 : q ≠ 30)
    (hk1 : 1 ≤ k) (hkMax : k ≤ cTier2KMax q) (hck : ck ≤ k / 2)
    (hdcF : dcF ≤ 1) (hdc2F : dc2F ≤ 1)
    (hN1 : 1 ≤ N)
    (he_bd : e + ((if cTier2Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
                   else if cTier2Strat q = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0) -
                  (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0) + dc2F) ≤ q - 1)
    (hNx : N + xPrime = (q + 1 - (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0) - dcF) + e)
    (hxLo : (if dcF = 1 then 0 else xPrime) ≤ x) (hxHi : x ≤ xPrime) :
    Tier2Discharged q k ck dcF dc2F e N x := by
  have hcert := tier2_q_cert hlo hhi hne30
  unfold cCheckTier2Q at hcert
  simp only [gcForceNat_eq, gcForceBool_eq, gcForceNatList_eq, gcForceTbl_eq, gbeq_eq_decide,
    dpTblOf_eq_map, cBuildCkList_eq, gcForceCkList_eq] at hcert
  set b := q / 2
  set strat := cTier2Strat q
  set kMax := cTier2KMax q
  have hkb : k + 1 ≤ b := by
    have hkM_le : kMax ≤ b - 1 := by
      dsimp only [kMax, b]; unfold cTier2KMax; simp only [gbeq_eq_decide]; split_ifs <;> omega
    omega
  have hT2KDown : cCheckT2KDown q b strat (decide (q - b = b)) (tier2HintsFor q) kMax
      (dpTblOf q (q - b) strat q kMax (cRectDsT2 q))
      (dpTblOf q b strat q kMax (cRectDsT2 q))
      (ckListOf q b strat kMax (cRectDsT2 q) (kMax / 2 + 1) 0) = true := by
    by_cases hEq : q - b = b
    · have hAB : dpTblOf q (q - b) strat q kMax (cRectDsT2 q) = dpTblOf q b strat q kMax (cRectDsT2 q) := by rw [hEq]
      rw [decide_eq_true hEq, ite_eq_left rfl] at hcert
      rw [decide_eq_true hEq, ← hAB]; exact hcert
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true] at hcert
      rw [decide_eq_false hEq]; exact hcert
  have hT2K := cCheckT2KDown_extract kMax k hk1 hkMax hT2KDown
  unfold cCheckT2K at hT2K
  simp only [gcForceNat_eq, gbeq_eq_decide, gble_eq_decide] at hT2K
  set a1 := if strat = 2 ∧ b ≤ k + 1 then 1 else 0
  set a2 := if strat = 0 then (if k = b - 1 then 1 else 0)
            else if strat = 2 then (if b ≤ k + 2 then 1 else 0) else 0
  have ha1_eq : (if (decide (strat = 2) && decide (b ≤ k + 1)) = true then 1 else 0) = a1 := by
    dsimp only [a1]; by_cases h1 : strat = 2 <;> by_cases h2 : b ≤ k + 1 <;> simp [h1, h2]
  have ha2_eq : (if decide (strat = 0) = true then (if decide (k = b - 1) = true then 1 else 0)
      else if decide (strat = 2) = true then (if decide (b ≤ k + 2) = true then 1 else 0) else 0) = a2 := by
    dsimp only [a2]
    by_cases h0 : strat = 0 <;> by_cases h2 : strat = 2 <;>
      by_cases hk1' : k = b - 1 <;> by_cases hk2' : b ≤ k + 2 <;> simp [h0, h2, hk1', hk2']
  rw [ha1_eq, ha2_eq] at hT2K
  set nx0 := q + 1 - a1
  set lb0 := a2 - a1
  set lb := lb0 + dc2F
  set nx := q + 1 - a1 - dcF
  have hbill_anti : billSubdiag q (q + 1) (e + lb) N b ≤ billSubdiag q (q + 1) (e + lb0) N b :=
    billSubdiag_mono_N_anti_loss hN1 le_rfl (by dsimp only [lb]; omega) (by dsimp only [b]; omega)
  have hbill_goal : billSubdiag q (q + 1)
      (e + (((if cTier2Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
              else if cTier2Strat q = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0) -
             (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0)) + dc2F)) N (q / 2) ≤
      billSubdiag q (q + 1) (e + lb0) N (q / 2) := hbill_anti
  have hPmin_le : cPMin q ck k ≤ (q + 1) * k := cPMin_le_p0 q ck k
  -- Fast Path 0: low-depth RS kill!
  by_cases hlow0 : lb0 = 0 ∧ nx0 = q + 1 ∧ cCheckLowDepthRS q k = true
  · refine Or.inr (Or.inl ?_)
    obtain ⟨hlb0, hnx0, hlowC⟩ := hlow0
    have hNx_le : N + x ≤ (q + 1) + e := by
      dsimp only [nx0, a1, b, strat] at hnx0; split_ifs at hnx0 hNx <;> omega
    have h1 := cCheckLowDepthRS_implies (by omega) (by omega) hN1 hNx_le hlowC
    have hbg : billSubdiag q (q + 1)
        (e + (((if cTier2Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
                else if cTier2Strat q = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0) -
               (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0)) + dc2F)) N (q / 2) ≤
        billSubdiag q (q + 1) e N (q / 2) := by
      simpa only [hlb0, Nat.add_zero] using hbill_goal
    exact (Nat.add_le_add (Nat.add_le_add_right hPmin_le x) hbg).trans h1
  · have hlow0B : (decide (lb0 = 0) && decide (nx0 = q + 1) && cCheckLowDepthRS q k) = false := by
      rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h1 : lb0 = 0
      · by_cases h2 : nx0 = q + 1
        · exact Or.inr (by cases hc : cCheckLowDepthRS q k <;> simp_all)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    simp only [hlow0B, Bool.false_eq_true, ↓reduceIte] at hT2K
    set eHi0 := q - 1 - lb0
    set xPrime0 := xPrime + dcF
    have hNx0 : N + xPrime0 = nx0 + e := by
      have ha1_le : a1 ≤ 1 := by dsimp only [a1]; split_ifs <;> omega
      dsimp only [xPrime0, nx0]; omega
    have hnx0_le : nx0 ≤ q + 1 := by dsimp only [nx0]; omega
    have he_le0 : e ≤ eHi0 := by dsimp only [eHi0, lb0, lb]; omega
    have hxP0_le : xPrime0 ≤ nx0 + eHi0 - 1 := by dsimp only [xPrime0, eHi0, nx0]; omega
    have hxxP0 : x ≤ xPrime0 := by dsimp only [xPrime0]; omega
    -- Fast Path 1: `useP0 = true`, `cap = q` (`D(D+1)` reduction!)
    by_cases hfp1 : cCheckShiftedBox q k b nx0 ((q + 1) * k) lb0 strat q 0 0 eHi0 0 (nx0 + eHi0 - 1) 0
        true (decide (q - b = b))
        (dpTblOf q (q - b) strat q k (cRectDsT2 q))
        (dpTblOf q b strat q k (cRectDsT2 q)) = true
    · rcases cCheckShiftedBox_sound (cap0 := q) (cap1 := q) (useP0 := true) (by omega) hk1 hkb hnx0_le
          (by dsimp only [eHi0]; omega) (cRectDsT2_valid (by omega)) hfp1 (Nat.zero_le e) he_le0
          (Nat.zero_le xPrime0) hxP0_le hN1 hNx0 (Nat.zero_le x) hxxP0 with hlow | hstr
      · exact Or.inr (Or.inl (by simp only [prefixTotal, ↓reduceIte] at hlow; omega))
      · refine Or.inr (Or.inr (Or.inl ?_))
        have hlift_sum : ∑ j ∈ Icc 1 k, (q + 1) *
            gCapTwoCap q k b N (e + lb0) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
              (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) j ≤
          ∑ j ∈ Icc 1 k, (q + 1) *
            gCapTwoCap q k b N (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
              (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) j :=
          sum_le_sum fun j _ => Nat.mul_le_mul_left _
            (gCapTwoCap_mono_loss (by omega) (fun d hd => (cRectDsT2_valid (by omega) d hd).1) (by dsimp only [lb]; omega))
        have hlift_k : x * gCapTwoCap q k b N (e + lb0) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
              (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) k ≤
          x * gCapTwoCap q k b N (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
              (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) k :=
          Nat.mul_le_mul_left x
            (gCapTwoCap_mono_loss (by omega) (fun d hd => (cRectDsT2_valid (by omega) d hd).1) (by dsimp only [lb]; omega))
        exact lt_of_lt_of_le hstr (Nat.add_le_add hlift_sum hlift_k)
    · simp only [hfp1, Bool.false_eq_true, ↓reduceIte] at hT2K
      have hck_lt : ck < 0 + (kMax / 2 + 1) := by omega
      rcases cCheckT2CkList_extract (kMax / 2 + 1) 0 ck (Nat.zero_le ck) hck_lt hck hT2K with hfp2 | ⟨hdc0, hdc1⟩
      · -- Fast Path 2: `useP0 = false`, `dpPAlt`!
        rcases cCheckShiftedBox_sound (cap0 := q) (cap1 := q) (useP0 := false) (by omega) hk1 hkb hnx0_le
            (by omega) (cRectDsT2_valid (by omega)) hfp2 (Nat.zero_le e) he_le0
            (Nat.zero_le xPrime0) hxP0_le hN1 hNx0 (Nat.zero_le x) hxxP0 with hlow | hstr
        · exact Or.inr (Or.inl (by simp only [prefixTotal, Bool.false_eq_true, ↓reduceIte] at hlow; omega))
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          have hlift_sum : ∑ j ∈ Icc 1 k, cDPMin q ck j *
              gCapTwoCap q k b N (e + lb0) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
                (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) j ≤
            ∑ j ∈ Icc 1 k, cDPMin q ck j *
              gCapTwoCap q k b N (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
                (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) j :=
            sum_le_sum fun j _ => Nat.mul_le_mul_left _
              (gCapTwoCap_mono_loss (by omega) (fun d hd => (cRectDsT2_valid (by omega) d hd).1) (by dsimp only [lb]; omega))
          have hlift_k : x * gCapTwoCap q k b N (e + lb0) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
                (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) k ≤
            x * gCapTwoCap q k b N (e + lb) (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
                (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q) k :=
            Nat.mul_le_mul_left x
              (gCapTwoCap_mono_loss (by omega) (fun d hd => (cRectDsT2_valid (by omega) d hd).1) (by dsimp only [lb]; omega))
          refine ⟨q, q, q, q, by omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
            le_rfl, le_rfl, le_rfl, le_rfl, lt_of_lt_of_le hstr (Nat.add_le_add hlift_sum hlift_k)⟩
      · -- Select `dcF ∈ {0, 1}`!
        set cap1 := if dcF = 1 then q else ck
        have hdc_sel : cCheckT2Dc q k b a1 lb0 strat ck dcF (cPMin q ck k) (decide (q - b = b))
            (dpTblOf q (q - b) strat cap1 k (cRectDsT2 q))
            (dpTblOf q b strat cap1 k (cRectDsT2 q)) (tier2HintsFor q) = true := by
          rcases (by omega : dcF = 0 ∨ dcF = 1) with rfl | rfl
          · simpa only [cap1, show ¬ (0 : ℕ) = 1 by decide, ↓reduceIte] using hdc0
          · simpa only [cap1, ↓reduceIte] using hdc1
        unfold cCheckT2Dc at hdc_sel
        simp only [gcForceNat_eq] at hdc_sel
        have hnx_le : nx ≤ q + 1 := by dsimp only [nx]; omega
        have hxP_le0 : xPrime ≤ nx + eHi0 - 1 := by dsimp only [nx, eHi0]; omega
        by_cases hfp3 : cCheckShiftedBox q k b nx (cPMin q ck k) lb0 strat q ck 0 eHi0 0 (nx + eHi0 - 1) 0
            false (decide (q - b = b))
            (dpTblOf q (q - b) strat cap1 k (cRectDsT2 q))
            (dpTblOf q b strat cap1 k (cRectDsT2 q)) = true
        · rcases cCheckShiftedBox_sound (cap0 := ck) (cap1 := cap1) (useP0 := false) (by omega) hk1 hkb hnx_le
              (by dsimp only [eHi0]; omega) (cRectDsT2_valid (by omega)) hfp3 (Nat.zero_le e) he_le0
              (Nat.zero_le xPrime) hxP_le0 hN1 hNx (Nat.zero_le x) hxHi with hlow | hstr
          · exact Or.inr (Or.inl (by simp only [prefixTotal, Bool.false_eq_true, ↓reduceIte] at hlow; omega))
          · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
            have hlift_sum : ∑ j ∈ Icc 1 k, cDPMin q ck j *
                gCapTwoCap q k b N (e + lb0) (cPReg q strat ck) (cPReg q strat cap1) (cPReg q strat q)
                  (cPReg q strat cap1) (cPReg q strat cap1) (cRectDsT2 q) j ≤
              ∑ j ∈ Icc 1 k, cDPMin q ck j *
                gCapTwoCap q k b N (e + lb) (cPReg q strat ck) (cPReg q strat cap1) (cPReg q strat q)
                  (cPReg q strat cap1) (cPReg q strat cap1) (cRectDsT2 q) j :=
              sum_le_sum fun j _ => Nat.mul_le_mul_left _
                (gCapTwoCap_mono_loss (by omega) (fun d hd => (cRectDsT2_valid (by omega) d hd).1) (by dsimp only [lb]; omega))
            have hlift_k : x * gCapTwoCap q k b N (e + lb0) (cPReg q strat ck) (cPReg q strat cap1) (cPReg q strat q)
                  (cPReg q strat cap1) (cPReg q strat cap1) (cRectDsT2 q) k ≤
              x * gCapTwoCap q k b N (e + lb) (cPReg q strat ck) (cPReg q strat cap1) (cPReg q strat q)
                  (cPReg q strat cap1) (cPReg q strat cap1) (cRectDsT2 q) k :=
              Nat.mul_le_mul_left x
                (gCapTwoCap_mono_loss (by omega) (fun d hd => (cRectDsT2_valid (by omega) d hd).1) (by dsimp only [lb]; omega))
            refine ⟨ck, cap1, q, cap1, le_rfl, le_rfl, by split_ifs <;> omega, le_rfl,
              by dsimp only [cap1]; split_ifs <;> omega, by dsimp only [cap1]; split_ifs <;> omega,
              le_rfl, by dsimp only [cap1]; split_ifs <;> omega,
              lt_of_lt_of_le hstr (Nat.add_le_add hlift_sum hlift_k)⟩
        · dsimp only [nx, eHi0] at hfp3
          simp only [hfp3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hdc_sel
          have hdc2_sel : cCheckT2Dc2 q k b a1 lb0 strat ck dcF dc2F (cPMin q ck k) (decide (q - b = b))
              (dpTblOf q (q - b) strat cap1 k (cRectDsT2 q))
              (dpTblOf q b strat cap1 k (cRectDsT2 q)) (tier2HintsFor q) = true := by
            rcases (by omega : dc2F = 0 ∨ dc2F = 1) with rfl | rfl
            · exact hdc_sel.1
            · exact hdc_sel.2
          unfold cCheckT2Dc2 at hdc2_sel
          simp only [gcForceNat_eq, gcForceBool_eq, gble_eq_decide, gbeq_eq_decide, gblt_eq_decide] at hdc2_sel
          have hnotqlb : ¬ q ≤ lb0 + dc2F := by dsimp only [lb, lb0] at he_bd ⊢; omega
          simp only [hnotqlb, decide_false, Bool.false_eq_true, ↓reduceIte] at hdc2_sel
          have hcap1_eq : (if decide (dcF = 1) = true then q else ck) = cap1 := by
            dsimp only [cap1]; by_cases h : dcF = 1 <;> simp [h]
          set boxCap2 := if dcF = 1 ∨ dc2F = 1 ∨ (strat = 2 ∧ k = b - 1) then q else ck
          have hbox_eq : (if (decide (dcF = 1) || decide (dc2F = 1) || (decide (strat = 2) && decide (k = b - 1))) = true
              then q else ck) = boxCap2 := by
            dsimp only [boxCap2]
            by_cases h1 : dcF = 1 <;> by_cases h2 : dc2F = 1 <;> by_cases h3 : strat = 2 <;>
              by_cases h4 : k = b - 1 <;> simp [h1, h2, h3, h4]
          set isW4TopB := decide (strat = 2 ∧ k = b - 1 ∧ dcF = 0 ∧ dc2F = 0 ∧ q ≤ 24)
          have hw4_eq : (decide (strat = 2) && decide (k = b - 1) && decide (dcF = 0) && decide (dc2F = 0) && decide (q ≤ 24)) = isW4TopB := by
            dsimp only [isW4TopB]
            by_cases h1 : strat = 2 <;> by_cases h2 : k = b - 1 <;> by_cases h3 : dcF = 0 <;>
              by_cases h4 : dc2F = 0 <;> by_cases h5 : q ≤ 24 <;> simp [h1, h2, h3, h4, h5]
          set dropB := if dcF = 0 ∧ dc2F = 0 then
              if strat = 2 ∧ k = b - 1 then (if 2 * ck < b then 1 else 0) else 1
            else 0
          have hdrop_eq : (if (decide (dcF = 0) && decide (dc2F = 0)) = true then
              if (decide (strat = 2) && decide (k = b - 1)) = true then
                if decide (2 * ck < b) = true then 1 else 0
              else 1
            else 0) = dropB := by
            dsimp only [dropB]
            by_cases h1 : dcF = 0 <;> by_cases h2 : dc2F = 0 <;> by_cases h3 : strat = 2 <;>
              by_cases h4 : k = b - 1 <;> by_cases h5 : 2 * ck < b <;> simp [h1, h2, h3, h4, h5]
          rw [hcap1_eq, hbox_eq, hw4_eq, hdrop_eq] at hdc2_sel
          have he_le_lb : e ≤ q - 1 - lb := by
            dsimp only [lb, lb0, a1, a2, b, strat] at he_bd ⊢; omega
          exact cBisectT2_sound (by omega) hk1 hkb hck hdcF hdc2F 18 0 (q - 1 - lb) 0 (nx + (q - 1 - lb) - 1)
            (by dsimp only [lb, lb0, a1, a2, b, strat] at he_bd ⊢; omega) hdc2_sel e N xPrime x (Nat.zero_le e)
            he_le_lb (Nat.zero_le xPrime) (by dsimp only [nx]; omega) hN1 hNx hxLo hxHi


/-! ### 5. Standalone Special Certificate Soundness (LP-Dual, `i₁`-Split, `Weapon 6D`, Case B2b) -/

/-! #### 5A. 3-Line LP-Dual Verifier (`cCheckDual3Line_sound` & `cert_dual3Line_q16/18/20/21_sound`) -/

/-- Exact antitone dual vector `y_j = min(y_{j-1}, g_reg(j), g_fan(j) - β)` (`1 ≤ j < k`) and
`y_k = min(y_{k-1}, g_reg(k))` mirrored by `cDualSumAux`. -/
def dualY (k beta : ℕ) (gR gF : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => if k = 1 then gR 1 else min (gR 1) (gF 1 - beta)
  | j + 2 =>
    let prev := dualY k beta gR gF (j + 1)
    if j + 2 = k then min prev (gR (j + 2))
    else min prev (min (gR (j + 2)) (gF (j + 2) - beta))

private theorem dualY_step_le (k beta : ℕ) (gR gF : ℕ → ℕ) {j : ℕ} (hj1 : 1 ≤ j) :
    dualY k beta gR gF (j + 1) ≤ dualY k beta gR gF j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  conv_lhs => unfold dualY
  dsimp only
  split_ifs <;> exact min_le_left _ _

theorem dualY_antitone (k beta : ℕ) (gR gF : ℕ → ℕ) {j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    dualY k beta gR gF j₂ ≤ dualY k beta gR gF j₁ := by
  induction hle with
  | refl => exact le_rfl
  | step hm ih => exact (dualY_step_le k beta gR gF (hj1.trans hm)).trans ih

theorem dualY_le_gR (k beta : ℕ) (gR gF : ℕ → ℕ) {j : ℕ} (hj1 : 1 ≤ j) :
    dualY k beta gR gF j ≤ gR j := by
  cases j with
  | zero => omega
  | succ j' =>
    cases j' with
    | zero =>
      unfold dualY
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    | succ m =>
      unfold dualY
      dsimp only
      split_ifs
      · exact min_le_right _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)

theorem dualY_le_gF_sub (k beta : ℕ) (gR gF : ℕ → ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    dualY k beta gR gF j ≤ gF j - beta := by
  cases j with
  | zero => omega
  | succ j' =>
    cases j' with
    | zero =>
      unfold dualY
      rw [ite_eq_right (by omega : ¬ k = 1)]
      exact min_le_right _ _
    | succ m =>
      unfold dualY
      dsimp only
      rw [ite_eq_right (by omega : ¬ m + 2 = k)]
      exact (min_le_right _ _).trans (min_le_right _ _)

private theorem ellNested_ge_P1 {r k R nCard hW loss j : ℕ} {P : ℕ → ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hR1 : 1 ≤ R) (hjk : j < k) :
    P 1 ≤ ellNested r k R nCard hW loss P j := by
  have hmono : ∀ {a b}, a ≤ b → P a ≤ P b := fun hab => by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hPmono _)
  rw [← ellThreeCap_same]
  unfold ellThreeCap
  dsimp only
  by_cases hR : R ≤ k - j
  · rw [ite_eq_left hR]; exact hmono hR1
  · rw [ite_eq_right hR]
    have h1 : P 1 ≤ P (k - j) := hmono (by omega)
    split_ifs <;> omega

private theorem cPFan_gNested_ge_two_q1 {q k b nCard hW loss strat cap j : ℕ} {ds : List ℕ}
    (hq4 : 4 ≤ q) (hb1 : 1 ≤ b) (hbq : b < q) (hjk : j < k) :
    2 * (q + 1) ≤ gNested q (q + 1) k b nCard hW loss (cPFan q strat cap) ds j := by
  unfold gNested
  have hP1 : cPFan q strat cap 1 = q + 1 := cPFan_one_eq hq4
  have hmono := cPFan_mono (by omega : 1 ≤ q) strat cap
  have ha := ellNested_ge_P1 (r := q + 1) (nCard := nCard) (hW := hW) (loss := loss)
    hmono (by omega : 1 ≤ q - b) hjk
  have hb := ellNested_ge_P1 (r := q + 1) (nCard := nCard) (hW := hW) (loss := loss)
    hmono hb1 hjk
  rw [hP1] at ha hb
  have h1 : q + 1 ≤ max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat cap) j)
      (deltaMaxNested q (q + 1) k (q - b) nCard hW loss (cPFan q strat cap) ds j) :=
    ha.trans (le_max_left _ _)
  have h2 : q + 1 ≤ max (ellNested (q + 1) k b nCard hW loss (cPFan q strat cap) j)
      (deltaMaxNested q (q + 1) k b nCard hW loss (cPFan q strat cap) ds j) :=
    hb.trans (le_max_left _ _)
  omega

private theorem gcDualSumAux_eq (q k b nCard hW loss strat ck beta : ℕ)
    (fA fB fAf fBf : ℕ → ℕ)
    (hAB : q - b = b → fA = fB) (hABf : q - b = b → fAf = fBf) :
    let gR := fun i =>
      max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat ck) i) (fA (k - i)) +
      max (ellNested (q + 1) k b nCard hW loss (cPReg q strat ck) i) (fB (k - i))
    let gF := fun i =>
      max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) i) (fAf (k - i)) +
      max (ellNested (q + 1) k b nCard hW loss (cPFan q strat (ck - 1)) i) (fBf (k - i))
    ∀ (rem j prevY acc : ℕ) (isFirst : Bool),
      1 ≤ j → j + rem = k + 1 →
      (isFirst = true ↔ j = 1) →
      (2 ≤ j → prevY = dualY k beta gR gF (j - 1)) →
      cDualSumAux q k b nCard hW loss strat ck beta (decide (q - b = b)) rem j
        ((List.range rem).map fA).reverse ((List.range rem).map fB).reverse
        ((List.range rem).map fAf).reverse ((List.range rem).map fBf).reverse
        prevY isFirst acc =
      acc + ∑ i ∈ Icc j k, cDPMin q ck i * dualY k beta gR gF i := by
  intro gR gF rem
  induction rem with
  | zero =>
    intro j prevY acc isFirst _ hsum _ _
    have hgt : k < j := by omega
    unfold cDualSumAux
    rw [Icc_eq_empty (by omega), sum_empty, Nat.add_zero]
  | succ rem ih =>
    intro j prevY acc isFirst hj1 hsum hfirst hprev
    rw [range_map_reverse_cons_gcs fA rem, range_map_reverse_cons_gcs fB rem,
        range_map_reverse_cons_gcs fAf rem, range_map_reverse_cons_gcs fBf rem]
    unfold cDualSumAux
    dsimp only
    simp only [gcForceNat_eq, gcNatMax_eq, gcNatMin_eq, gcEllGen_eq, ellThreeCap_same,
      gcPVal_false, gcPVal_true, gbeq_eq_decide]
    have hkj : k - j = rem := by omega
    have hgj : (if decide (q - b = b) = true then
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat ck) j) (fA rem) +
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat ck) j) (fA rem)
        else
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat ck) j) (fA rem) +
          max (ellNested (q + 1) k b nCard hW loss (cPReg q strat ck) j) (fB rem)) = gR j := by
      dsimp only [gR]; rw [hkj]
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hEq, hAB hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
    have hgfj : (if decide (q - b = b) = true then
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) j) (fAf rem) +
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) j) (fAf rem)
        else
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) j) (fAf rem) +
          max (ellNested (q + 1) k b nCard hW loss (cPFan q strat (ck - 1)) j) (fBf rem)) = gF j := by
      dsimp only [gF]; rw [hkj]
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hEq, hABf hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
    rw [hgj]
    have hyj : (if decide (rem = 0) = true then
          if isFirst = true then gR j else min prevY (gR j)
        else
          if isFirst = true then
            min (gR j) ((if decide (q - b = b) = true then
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) j) (fAf rem) +
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) j) (fAf rem)
            else
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) j) (fAf rem) +
              max (ellNested (q + 1) k b nCard hW loss (cPFan q strat (ck - 1)) j) (fBf rem)) - beta)
          else
            min prevY (min (gR j) ((if decide (q - b = b) = true then
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) j) (fAf rem) +
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) j) (fAf rem)
            else
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat (ck - 1)) j) (fAf rem) +
              max (ellNested (q + 1) k b nCard hW loss (cPFan q strat (ck - 1)) j) (fBf rem)) - beta))) =
        dualY k beta gR gF j := by
      rw [hgfj]
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero =>
          have hft : isFirst = true := hfirst.mpr rfl
          rw [hft]; unfold dualY
          by_cases hrem0 : rem = 0
          · have hk1 : k = 1 := by omega
            simp [hrem0, hk1]
          · have hk1 : k ≠ 1 := by omega
            simp [hrem0, hk1]
        | succ m =>
          have hff : isFirst = false := by
            cases isFirst with
            | false => rfl
            | true => have := hfirst.mp rfl; omega
          have hp : prevY = dualY k beta gR gF (m + 1) := by
            have := hprev (by omega); simpa using this
          rw [hff, hp]; conv_rhs => unfold dualY
          dsimp only
          by_cases hrem0 : rem = 0
          · have hmk : m + 2 = k := by omega
            simp [hrem0, hmk]
          · have hmk : m + 2 ≠ k := by omega
            simp [hrem0, hmk]
    rw [hyj]
    have hrec := ih (j + 1) (dualY k beta gR gF j) (acc + cDPMin q ck j * dualY k beta gR gF j) false
      (by omega) (by omega) (by simp; omega) (by intro _; rw [Nat.add_sub_cancel])
    rw [hrec]
    have hIcc : Icc j k = insert j (Icc (j + 1) k) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
    omega

/-- **Soundness of `cCheckDual3Line` (3-Line LP-Dual Verifier):**
Extracts the valid parameters and the antitone dual vector `y = dualY k beta gR gF` satisfying
`y_j ≤ gR j` (`1 ≤ j ≤ k`), `y_j + β ≤ gF j` (`1 ≤ j < k`), and the strict double-counting breach. -/
theorem cCheckDual3Line_sound {q k strat ck e nCard hW b beta : ℕ} {ds : List ℕ}
    (hq4 : 4 ≤ q) (_hk1 : 1 ≤ k) (hbeta : beta ≤ 2 * (q + 1))
    (hcert : cCheckDual3Line q k strat ck e nCard hW b ds beta = true) :
    let gR := gNested q (q + 1) k b nCard hW e (cPReg q strat ck) ds
    let gF := gNested q (q + 1) k b nCard hW e (cPFan q strat (ck - 1)) ds
    let y := dualY k beta gR gF
    hW ≤ nCard ∧ nCard ≤ q + 1 ∧ 1 ≤ b ∧ b < q ∧ 1 ≤ ck ∧ 2 * ck < q / 2 ∧
    (∀ d ∈ ds, 2 ≤ d ∧ d ≤ q ∧ hW ≤ nCard ∧ nCard + d ≤ q + 1 + nCard) ∧
    (∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ k → y j₂ ≤ y j₁) ∧
    (∀ j, 1 ≤ j → j ≤ k → y j ≤ gR j) ∧
    (∀ j, 1 ≤ j → j < k → y j + beta ≤ gF j) ∧
    (cPMin q ck k + hW) * (cPMin q ck k + hW - 1) <
      (∑ j ∈ Icc 1 k, cDPMin q ck j * y j) + ck * (q + 1) * beta +
      hW * sNested q (q + 1) b nCard hW e ds := by
  intro gR gF y
  unfold cCheckDual3Line at hcert
  simp only [gcForceNat_eq, gcForceBool_eq, gcForceNatList_eq, gble_eq_decide, gblt_eq_decide,
    gbeq_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨hhW, hnCard⟩, hb1⟩, hbq⟩, hck1⟩, h2ck⟩, hdsB⟩, hlt⟩ := hcert
  have hds := cAllDsValid_sound hdsB
  have hq1 : 1 ≤ q := by omega
  let fA := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d (q - b) (nCard - h) (cPReg q strat ck) (cPReg q strat ck) t -
      billNested q (q + 1) e nCard hW d)) 0
  let fB := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d b (nCard - h) (cPReg q strat ck) (cPReg q strat ck) t -
      billNested q (q + 1) e nCard hW d)) 0
  let fAf := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d (q - b) (nCard - h) (cPFan q strat (ck - 1)) (cPFan q strat (ck - 1)) t -
      billNested q (q + 1) e nCard hW d)) 0
  let fBf := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d b (nCard - h) (cPFan q strat (ck - 1)) (cPFan q strat (ck - 1)) t -
      billNested q (q + 1) e nCard hW d)) 0
  have hda : cDeltaList q k (q - b) nCard hW e strat ck ck false ds (cZeros k) = (List.range k).map fA := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hdb : cDeltaList q k b nCard hW e strat ck ck false ds (cZeros k) = (List.range k).map fB := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hdaf : cDeltaList q k (q - b) nCard hW e strat (ck - 1) (ck - 1) true ds (cZeros k) = (List.range k).map fAf := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hdbf : cDeltaList q k b nCard hW e strat (ck - 1) (ck - 1) true ds (cZeros k) = (List.range k).map fBf := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hAB : q - b = b → fA = fB := fun h => by dsimp only [fA, fB]; rw [h]
  have hABf : q - b = b → fAf = fBf := fun h => by dsimp only [fAf, fBf]; rw [h]
  have hdb_sel : (if q - b = b then ((List.range k).map fA).reverse else ((List.range k).map fB).reverse) =
      ((List.range k).map fB).reverse := by
    by_cases hEq : q - b = b
    · rw [ite_eq_left hEq, hAB hEq]
    · rw [ite_eq_right hEq]
  have hdbf_sel : (if q - b = b then ((List.range k).map fAf).reverse else ((List.range k).map fBf).reverse) =
      ((List.range k).map fBf).reverse := by
    by_cases hEq : q - b = b
    · rw [ite_eq_left hEq, hABf hEq]
    · rw [ite_eq_right hEq]
  rw [hda, hdb, hdaf, hdbf, hdb_sel, hdbf_sel] at hlt
  have hsum_eq := gcDualSumAux_eq q k b nCard hW e strat ck beta fA fB fAf fBf hAB hABf
    k 1 0 0 true le_rfl (by omega) (by simp) (by omega)
  rw [hsum_eq, Nat.zero_add] at hlt
  have hgR_eq : (fun i =>
      max (ellNested (q + 1) k (q - b) nCard hW e (cPReg q strat ck) i) (fA (k - i)) +
      max (ellNested (q + 1) k b nCard hW e (cPReg q strat ck) i) (fB (k - i))) = gR := by
    funext i
    dsimp only [gR, fA, fB]; unfold gNested
    rw [← deltaMaxNestedTwoCap_same, ← deltaMaxNestedTwoCap_same]; rfl
  have hgF_eq : (fun i =>
      max (ellNested (q + 1) k (q - b) nCard hW e (cPFan q strat (ck - 1)) i) (fAf (k - i)) +
      max (ellNested (q + 1) k b nCard hW e (cPFan q strat (ck - 1)) i) (fBf (k - i))) = gF := by
    funext i
    dsimp only [gF, fAf, fBf]; unfold gNested
    rw [← deltaMaxNestedTwoCap_same, ← deltaMaxNestedTwoCap_same]; rfl
  rw [hgR_eq, hgF_eq] at hlt
  have hstot : (if hW = 0 then 0 else
      hW * (cSReachNested q (q - b) nCard hW e ds 0 +
            if q - b = b then cSReachNested q (q - b) nCard hW e ds 0
            else cSReachNested q b nCard hW e ds 0)) = hW * sNested q (q + 1) b nCard hW e ds := by
    by_cases h0 : hW = 0
    · rw [ite_eq_left h0, h0, Nat.zero_mul]
    · rw [ite_eq_right h0]
      congr 1; unfold sNested
      rw [gcSReachNested_eq hq1, gcSReachNested_eq hq1]
      by_cases hEq : q - b = b
      · rw [ite_eq_left hEq, hEq]; rfl
      · rw [ite_eq_right hEq]; rfl
  rw [hstot] at hlt
  refine ⟨hhW, hnCard, hb1, hbq, hck1, h2ck, fun d hd => by have := hds d hd; omega,
    fun j₁ j₂ h1 h12 _ => dualY_antitone k beta gR gF h1 h12,
    fun j h1 _ => dualY_le_gR k beta gR gF h1,
    fun j h1 hjk => ?_, hlt⟩
  have hsub := dualY_le_gF_sub k beta gR gF h1 hjk
  have hge := cPFan_gNested_ge_two_q1 (nCard := nCard) (hW := hW) (loss := e) (strat := strat)
    (cap := ck - 1) (ds := ds) hq4 hb1 hbq hjk
  dsimp only [y, gF] at hsub ⊢; omega

/-- Reducible shorthand for the conclusion of `cCheckDual3Line_sound`. -/
abbrev Dual3LineProp (q k strat ck e nCard hW b : ℕ) (ds : List ℕ) (beta : ℕ) : Prop :=
  let gR := gNested q (q + 1) k b nCard hW e (cPReg q strat ck) ds
  let gF := gNested q (q + 1) k b nCard hW e (cPFan q strat (ck - 1)) ds
  let y := dualY k beta gR gF
  hW ≤ nCard ∧ nCard ≤ q + 1 ∧ 1 ≤ b ∧ b < q ∧ 1 ≤ ck ∧ 2 * ck < q / 2 ∧
  (∀ d ∈ ds, 2 ≤ d ∧ d ≤ q ∧ hW ≤ nCard ∧ nCard + d ≤ q + 1 + nCard) ∧
  (∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ k → y j₂ ≤ y j₁) ∧
  (∀ j, 1 ≤ j → j ≤ k → y j ≤ gR j) ∧
  (∀ j, 1 ≤ j → j < k → y j + beta ≤ gF j) ∧
  (cPMin q ck k + hW) * (cPMin q ck k + hW - 1) <
    (∑ j ∈ Icc 1 k, cDPMin q ck j * y j) + ck * (q + 1) * beta +
    hW * sNested q (q + 1) b nCard hW e ds

/-- Packaged 3-line LP-dual certificate soundnesses for all 4 singletons
(`q = 16, 18, 20, 21`). -/
theorem cert_dual3Line_q16_sound : Dual3LineProp 16 7 2 2 1 17 4 7 [3, 4, 5] 8 :=
  cCheckDual3Line_sound (by omega) (by omega) (by omega) cert_dual_3line.1

theorem cert_dual3Line_q18_sound : Dual3LineProp 18 8 2 2 1 19 5 9 [4, 5] 7 :=
  cCheckDual3Line_sound (by omega) (by omega) (by omega) cert_dual_3line.2.1

theorem cert_dual3Line_q20_sound : Dual3LineProp 20 9 2 2 1 21 5 10 [4, 5] 6 :=
  cCheckDual3Line_sound (by omega) (by omega) (by omega) cert_dual_3line.2.2.1

theorem cert_dual3Line_q21_sound : Dual3LineProp 21 8 0 2 0 22 3 7 [2, 3, 6, 7] 6 :=
  cCheckDual3Line_sound (by omega) (by omega) (by omega) cert_dual_3line.2.2.2

/-! #### 5B. Exact `i₁`-Split Standard Verifier (`gcI1Accum_sound`, `cCheckI1Std_sound`, `i1Std_certs_q14/16/19`) -/

private theorem gcI1Accum_sound (q k b nCard hW loss strat i1 : ℕ)
    (fA fB fAf fBf fA0 fB0 : ℕ → ℕ)
    (hAB : q - b = b → fA = fB) (hABf : q - b = b → fAf = fBf) (hAB0 : q - b = b → fA0 = fB0) :
    let g1 := fun i =>
      max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 1) i) (fA (k - i)) +
      max (ellNested (q + 1) k b nCard hW loss (cPReg q strat 1) i) (fB (k - i))
    let gF := fun i =>
      max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) i) (fAf (k - i)) +
      max (ellNested (q + 1) k b nCard hW loss (cPFan q strat 0) i) (fBf (k - i))
    let g0 := fun i =>
      max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) i) (fA0 (k - i)) +
      max (ellNested (q + 1) k b nCard hW loss (cPReg q strat 0) i) (fB0 (k - i))
    let a0Max := if i1 + 2 < k then i1 + 2 else if i1 + 1 < k then i1 + 1 else 0
    ∀ (rem j acc mFan : ℕ) (fFan : Bool) (mA0 : ℕ) (fA0_b : Bool),
      j + rem = k + 1 →
      let res := cI1Accum q k b nCard hW loss strat i1 (decide (q - b = b)) rem j
        ((List.range rem).map fA).reverse ((List.range rem).map fB).reverse
        ((List.range rem).map fAf).reverse ((List.range rem).map fBf).reverse
        ((List.range rem).map fA0).reverse ((List.range rem).map fB0).reverse
        acc mFan fFan mA0 fA0_b
      res.1 = acc + ∑ i ∈ Icc j k, (if i = i1 + 1 then q else q + 1) * g1 i ∧
      ((fFan = false → res.2.1 ≤ mFan) ∧ (∀ i, j ≤ i → i < k → i1 ≤ i → res.2.1 ≤ gF i - g1 i)) ∧
      ((fA0_b = false → res.2.2 ≤ mA0) ∧ (∀ i, j ≤ i → i ≤ a0Max → 1 ≤ a0Max → res.2.2 ≤ g0 i - g1 i)) := by
  intro g1 gF g0 a0Max rem
  induction rem with
  | zero =>
    intro j acc mFan fFan mA0 fA0_b hsum
    dsimp only; unfold cI1Accum
    refine ⟨?_, ⟨fun _ => le_rfl, fun i hi1 hi2 _ => by omega⟩,
      ⟨fun _ => le_rfl, fun i hi1 hi2 ha => ?_⟩⟩
    · rw [Icc_eq_empty (by omega), sum_empty, Nat.add_zero]
    · have ha_lt : a0Max < k := by dsimp only [a0Max] at ha ⊢; split_ifs at ha ⊢ <;> omega
      omega
  | succ rem ih =>
    intro j acc mFan fFan mA0 fA0_b hsum
    dsimp only
    rw [range_map_reverse_cons_gcs fA rem, range_map_reverse_cons_gcs fB rem,
        range_map_reverse_cons_gcs fAf rem, range_map_reverse_cons_gcs fBf rem,
        range_map_reverse_cons_gcs fA0 rem, range_map_reverse_cons_gcs fB0 rem]
    unfold cI1Accum
    dsimp only
    simp only [gcForceNat_eq, gcNatMax_eq, gcNatMin_eq, gcEllGen_eq, ellThreeCap_same,
      gcPVal_false, gcPVal_true, gble_eq_decide, gblt_eq_decide, gbeq_eq_decide]
    have hkj : k - j = rem := by omega
    have hg1j : (if decide (q - b = b) = true then
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 1) j) (fA rem) +
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 1) j) (fA rem)
        else
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 1) j) (fA rem) +
          max (ellNested (q + 1) k b nCard hW loss (cPReg q strat 1) j) (fB rem)) = g1 j := by
      dsimp only [g1]; rw [hkj]
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hEq, hAB hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
    have hgFj : (if decide (q - b = b) = true then
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) j) (fAf rem) +
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) j) (fAf rem)
        else
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) j) (fAf rem) +
          max (ellNested (q + 1) k b nCard hW loss (cPFan q strat 0) j) (fBf rem)) = gF j := by
      dsimp only [gF]; rw [hkj]
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hEq, hABf hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
    have hg0j : (if decide (q - b = b) = true then
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) j) (fA0 rem) +
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) j) (fA0 rem)
        else
          max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) j) (fA0 rem) +
          max (ellNested (q + 1) k b nCard hW loss (cPReg q strat 0) j) (fB0 rem)) = g0 j := by
      dsimp only [g0]; rw [hkj]
      by_cases hEq : q - b = b
      · rw [decide_eq_true hEq, ite_eq_left rfl, hEq, hAB0 hEq]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true]
    have hwj : (if decide (j = i1 + 1) = true then q else q + 1) =
        (if j = i1 + 1 then q else q + 1) := by
      by_cases h : j = i1 + 1 <;> simp [h]
    have ha0Max_eq : (if decide (i1 + 2 < k) = true then i1 + 2
        else if decide (i1 + 1 < k) = true then i1 + 1 else 0) = a0Max := by
      dsimp only [a0Max]
      by_cases h1 : i1 + 2 < k <;> by_cases h2 : i1 + 1 < k <;> simp [h1, h2]
    rw [hg1j, hwj, ha0Max_eq]
    set pFan : ℕ × Bool :=
      if (decide (i1 ≤ j) && decide (j < k)) = true then
        (if fFan = true then gF j - g1 j else min mFan (gF j - g1 j), false)
      else (mFan, fFan)
    set pA0 : ℕ × Bool :=
      if (decide (1 ≤ a0Max) && decide (j ≤ a0Max)) = true then
        (if fA0_b = true then g0 j - g1 j else min mA0 (g0 j - g1 j), false)
      else (mA0, fA0_b)
    have hpFan_eq : (if (decide (i1 ≤ j) && decide (j < k)) = true then
        (if fFan = true then
            (if decide (q - b = b) = true then
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) j) (fAf rem) +
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) j) (fAf rem)
            else
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) j) (fAf rem) +
              max (ellNested (q + 1) k b nCard hW loss (cPFan q strat 0) j) (fBf rem)) - g1 j
          else min mFan
            ((if decide (q - b = b) = true then
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) j) (fAf rem) +
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) j) (fAf rem)
            else
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPFan q strat 0) j) (fAf rem) +
              max (ellNested (q + 1) k b nCard hW loss (cPFan q strat 0) j) (fBf rem)) - g1 j), false)
        else (mFan, fFan)) = pFan := by rw [hgFj]
    have hpA0_eq : (if (decide (1 ≤ a0Max) && decide (j ≤ a0Max)) = true then
        (if fA0_b = true then
            (if decide (q - b = b) = true then
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) j) (fA0 rem) +
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) j) (fA0 rem)
            else
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) j) (fA0 rem) +
              max (ellNested (q + 1) k b nCard hW loss (cPReg q strat 0) j) (fB0 rem)) - g1 j
          else min mA0
            ((if decide (q - b = b) = true then
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) j) (fA0 rem) +
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) j) (fA0 rem)
            else
              max (ellNested (q + 1) k (q - b) nCard hW loss (cPReg q strat 0) j) (fA0 rem) +
              max (ellNested (q + 1) k b nCard hW loss (cPReg q strat 0) j) (fB0 rem)) - g1 j), false)
        else (mA0, fA0_b)) = pA0 := by rw [hg0j]
    rw [hpFan_eq, hpA0_eq]
    have hpFan_prev : fFan = false → pFan.2 = false ∧ pFan.1 ≤ mFan := by
      intro hf
      dsimp only [pFan]
      by_cases hc : (decide (i1 ≤ j) && decide (j < k)) = true
      · rw [ite_eq_left hc, hf]; simp
      · rw [ite_eq_right hc, hf]; exact ⟨rfl, le_rfl⟩
    have hpFan_now : i1 ≤ j → j < k → pFan.2 = false ∧ pFan.1 ≤ gF j - g1 j := by
      intro h1 h2
      have hc : (decide (i1 ≤ j) && decide (j < k)) = true := by
        rw [decide_eq_true h1, decide_eq_true h2]; rfl
      dsimp only [pFan]; rw [ite_eq_left hc]
      cases fFan with
      | true => simp
      | false => simp
    have hpA0_prev : fA0_b = false → pA0.2 = false ∧ pA0.1 ≤ mA0 := by
      intro hf
      dsimp only [pA0]
      by_cases hc : (decide (1 ≤ a0Max) && decide (j ≤ a0Max)) = true
      · rw [ite_eq_left hc, hf]; simp
      · rw [ite_eq_right hc, hf]; exact ⟨rfl, le_rfl⟩
    have hpA0_now : 1 ≤ a0Max → j ≤ a0Max → pA0.2 = false ∧ pA0.1 ≤ g0 j - g1 j := by
      intro h1 h2
      have hc : (decide (1 ≤ a0Max) && decide (j ≤ a0Max)) = true := by
        rw [decide_eq_true h1, decide_eq_true h2]; rfl
      dsimp only [pA0]; rw [ite_eq_left hc]
      cases fA0_b with
      | true => simp
      | false => simp
    have hrec := ih (j + 1) (acc + (if j = i1 + 1 then q else q + 1) * g1 j) pFan.1 pFan.2 pA0.1 pA0.2 (by omega)
    dsimp only at hrec
    refine ⟨?_, ⟨fun hf => (hrec.2.1.1 (hpFan_prev hf).1).trans (hpFan_prev hf).2, fun i hi1 hi2 hi3 => ?_⟩,
      ⟨fun hf => (hrec.2.2.1 (hpA0_prev hf).1).trans (hpA0_prev hf).2, fun i hi1 hi2 hi3 => ?_⟩⟩
    · rw [hrec.1]
      have hIcc : Icc j k = insert j (Icc (j + 1) k) := by
        ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
      omega
    · by_cases hij : i = j
      · subst hij; exact (hrec.2.1.1 (hpFan_now hi3 hi2).1).trans (hpFan_now hi3 hi2).2
      · exact hrec.2.1.2 i (by omega) hi2 hi3
    · by_cases hij : i = j
      · subst hij; exact (hrec.2.2.1 (hpA0_now hi3 hi2).1).trans (hpA0_now hi3 hi2).2
      · exact hrec.2.2.2 i (by omega) hi2 hi3

/-- Discharged numeric certificate bundle for `cCheckI1Std`. -/
def I1StdDischarged (q k strat e nCard i1 : ℕ) : Prop :=
  ∃ (hW b : ℕ) (ds : List ℕ) (mFan mA0 : ℕ),
    let g1 := gNested q (q + 1) k b nCard hW e (cPReg q strat 1) ds
    let gF := gNested q (q + 1) k b nCard hW e (cPFan q strat 0) ds
    let g0 := gNested q (q + 1) k b nCard hW e (cPReg q strat 0) ds
    let a0Max := if i1 + 2 < k then i1 + 2 else if i1 + 1 < k then i1 + 1 else 0
    let a0Size := if i1 + 2 < k then 2 * q + 1 else if i1 + 1 < k then q else 0
    hW ≤ nCard ∧ nCard ≤ q + 1 ∧ 1 ≤ b ∧ b < q ∧ 1 ≤ i1 ∧ i1 < k ∧ 2 < q / 2 ∧
    (∀ d ∈ ds, 2 ≤ d ∧ d ≤ q ∧ hW ≤ nCard ∧ nCard + d ≤ q + 1 + nCard) ∧
    (∀ j, i1 ≤ j → j < k → mFan ≤ gF j - g1 j) ∧
    (∀ j, 1 ≤ j → j ≤ a0Max → 1 ≤ a0Max → mA0 ≤ g0 j - g1 j) ∧
    ((q + 1) * k - 1 + hW) * ((q + 1) * k - 1 + hW - 1) <
      (∑ j ∈ Icc 1 k, (if j = i1 + 1 then q else q + 1) * g1 j) +
      (q + 1) * mFan + a0Size * mA0 + hW * sNested q (q + 1) b nCard hW e ds

/-- **Soundness of `cCheckI1Std` (Exact `i₁`-Split Standard Verifier):** -/
theorem cCheckI1Std_sound {q k strat e nCard i1 hW b : ℕ} {ds : List ℕ}
    (hq1 : 1 ≤ q) (hcert : cCheckI1Std q k strat e nCard i1 hW b ds = true) :
    I1StdDischarged q k strat e nCard i1 := by
  unfold cCheckI1Std at hcert
  simp only [gcForceNat_eq, gcForceBool_eq, gcForceNatList_eq, gble_eq_decide, gblt_eq_decide,
    gbeq_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hhW, hnCard⟩, hb1⟩, hbq⟩, hi1_1⟩, hi1_k⟩, h2q⟩, hdsB⟩, hlt⟩ := hcert
  have hds := cAllDsValid_sound hdsB
  let fA := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d (q - b) (nCard - h) (cPReg q strat 1) (cPReg q strat 1) t -
      billNested q (q + 1) e nCard hW d)) 0
  let fB := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d b (nCard - h) (cPReg q strat 1) (cPReg q strat 1) t -
      billNested q (q + 1) e nCard hW d)) 0
  let fAf := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d (q - b) (nCard - h) (cPFan q strat 0) (cPFan q strat 0) t -
      billNested q (q + 1) e nCard hW d)) 0
  let fBf := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d b (nCard - h) (cPFan q strat 0) (cPFan q strat 0) t -
      billNested q (q + 1) e nCard hW d)) 0
  let fA0 := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d (q - b) (nCard - h) (cPReg q strat 0) (cPReg q strat 0) t -
      billNested q (q + 1) e nCard hW d)) 0
  let fB0 := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (nCard + d - (q + 1)))
    max acc (dpMonoTwoCap q d b (nCard - h) (cPReg q strat 0) (cPReg q strat 0) t -
      billNested q (q + 1) e nCard hW d)) 0
  have hda : cDeltaList q k (q - b) nCard hW e strat 1 1 false ds (cZeros k) = (List.range k).map fA := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hdb : cDeltaList q k b nCard hW e strat 1 1 false ds (cZeros k) = (List.range k).map fB := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hdaf : cDeltaList q k (q - b) nCard hW e strat 0 0 true ds (cZeros k) = (List.range k).map fAf := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hdbf : cDeltaList q k b nCard hW e strat 0 0 true ds (cZeros k) = (List.range k).map fBf := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hda0 : cDeltaList q k (q - b) nCard hW e strat 0 0 false ds (cZeros k) = (List.range k).map fA0 := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hdb0 : cDeltaList q k b nCard hW e strat 0 0 false ds (cZeros k) = (List.range k).map fB0 := by
    rw [gcZeros_eq, gcDeltaList_eq hq1]; rfl
  have hAB : q - b = b → fA = fB := fun h => by dsimp only [fA, fB]; rw [h]
  have hABf : q - b = b → fAf = fBf := fun h => by dsimp only [fAf, fBf]; rw [h]
  have hAB0 : q - b = b → fA0 = fB0 := fun h => by dsimp only [fA0, fB0]; rw [h]
  have hsel : ∀ (gX gY : ℕ → ℕ), (q - b = b → gX = gY) →
      (if q - b = b then ((List.range k).map gX).reverse else ((List.range k).map gY).reverse) =
      ((List.range k).map gY).reverse := fun gX gY hXY => by
    by_cases hEq : q - b = b
    · rw [ite_eq_left hEq, hXY hEq]
    · rw [ite_eq_right hEq]
  rw [hda, hdb, hdaf, hdbf, hda0, hdb0, hsel fA fB hAB, hsel fAf fBf hABf, hsel fA0 fB0 hAB0] at hlt
  have hacc := gcI1Accum_sound q k b nCard hW e strat i1 fA fB fAf fBf fA0 fB0 hAB hABf hAB0
    k 1 0 0 true 0 true (by omega)
  dsimp only at hacc
  set res := cI1Accum q k b nCard hW e strat i1 (decide (q - b = b)) k 1
    ((List.range k).map fA).reverse ((List.range k).map fB).reverse
    ((List.range k).map fAf).reverse ((List.range k).map fBf).reverse
    ((List.range k).map fA0).reverse ((List.range k).map fB0).reverse 0 0 true 0 true
  rcases hres : res with ⟨base, mFan, mA0⟩
  rw [hres] at hacc hlt
  dsimp only at hacc hlt
  have hg1_eq : ∀ i,
      max (ellNested (q + 1) k (q - b) nCard hW e (cPReg q strat 1) i) (fA (k - i)) +
      max (ellNested (q + 1) k b nCard hW e (cPReg q strat 1) i) (fB (k - i)) =
      gNested q (q + 1) k b nCard hW e (cPReg q strat 1) ds i := fun i => by
    dsimp only [fA, fB]; unfold gNested
    rw [← deltaMaxNestedTwoCap_same, ← deltaMaxNestedTwoCap_same]; rfl
  have hgF_eq : ∀ i,
      max (ellNested (q + 1) k (q - b) nCard hW e (cPFan q strat 0) i) (fAf (k - i)) +
      max (ellNested (q + 1) k b nCard hW e (cPFan q strat 0) i) (fBf (k - i)) =
      gNested q (q + 1) k b nCard hW e (cPFan q strat 0) ds i := fun i => by
    dsimp only [fAf, fBf]; unfold gNested
    rw [← deltaMaxNestedTwoCap_same, ← deltaMaxNestedTwoCap_same]; rfl
  have hg0_eq : ∀ i,
      max (ellNested (q + 1) k (q - b) nCard hW e (cPReg q strat 0) i) (fA0 (k - i)) +
      max (ellNested (q + 1) k b nCard hW e (cPReg q strat 0) i) (fB0 (k - i)) =
      gNested q (q + 1) k b nCard hW e (cPReg q strat 0) ds i := fun i => by
    dsimp only [fA0, fB0]; unfold gNested
    rw [← deltaMaxNestedTwoCap_same, ← deltaMaxNestedTwoCap_same]; rfl
  have hbase : base = ∑ j ∈ Icc 1 k, (if j = i1 + 1 then q else q + 1) *
      gNested q (q + 1) k b nCard hW e (cPReg q strat 1) ds j := by
    rw [hacc.1, Nat.zero_add]
    exact sum_congr rfl fun j _ => by rw [hg1_eq j]
  have hstot : (if hW = 0 then 0 else
      hW * (cSReachNested q (q - b) nCard hW e ds 0 +
            if q - b = b then cSReachNested q (q - b) nCard hW e ds 0
            else cSReachNested q b nCard hW e ds 0)) = hW * sNested q (q + 1) b nCard hW e ds := by
    by_cases h0 : hW = 0
    · rw [ite_eq_left h0, h0, Nat.zero_mul]
    · rw [ite_eq_right h0]
      congr 1; unfold sNested
      rw [gcSReachNested_eq hq1, gcSReachNested_eq hq1]
      by_cases hEq : q - b = b
      · rw [ite_eq_left hEq, hEq]; rfl
      · rw [ite_eq_right hEq]; rfl
  rw [hbase, hstot] at hlt
  refine ⟨hW, b, ds, mFan, mA0, hhW, hnCard, hb1, hbq, hi1_1, hi1_k, h2q,
    fun d hd => by have := hds d hd; omega, ?_, ?_, hlt⟩
  · intro j hj1 hjk
    have := hacc.2.1.2 j (by omega) hjk hj1
    rwa [hgF_eq j, hg1_eq j] at this
  · intro j hj1 hj2 ha
    have := hacc.2.2.2 j hj1 hj2 ha
    rwa [hg0_eq j, hg1_eq j] at this

theorem i1Std_certs_q14 {i1 : ℕ} (h1 : 1 ≤ i1) (h2 : i1 < 6) :
    I1StdDischarged 14 6 2 0 14 i1 := by
  rcases (by omega : i1 = 1 ∨ i1 = 2 ∨ i1 = 3 ∨ i1 = 4 ∨ i1 = 5) with rfl | rfl | rfl | rfl | rfl
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q14.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q14.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q14.2.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q14.2.2.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q14.2.2.2.2

theorem i1Std_certs_q16 {i1 : ℕ} (h1 : 1 ≤ i1) (h2 : i1 < 7) :
    I1StdDischarged 16 7 2 0 16 i1 := by
  rcases (by omega : i1 = 1 ∨ i1 = 2 ∨ i1 = 3 ∨ i1 = 4 ∨ i1 = 5 ∨ i1 = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q16.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q16.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q16.2.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q16.2.2.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q16.2.2.2.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q16.2.2.2.2.2

theorem i1Std_certs_q19 {i1 : ℕ} (h1 : 1 ≤ i1) (h2 : i1 < 7) :
    I1StdDischarged 19 7 0 0 20 i1 := by
  rcases (by omega : i1 = 1 ∨ i1 = 2 ∨ i1 = 3 ∨ i1 = 4 ∨ i1 = 5 ∨ i1 = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q19.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q19.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q19.2.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q19.2.2.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q19.2.2.2.2.1
  · exact cCheckI1Std_sound (by omega) cert_i1_std_q19.2.2.2.2.2

/-! #### 5C. Weapon 6D Verifiers (`cCheckW6DSink_sound`, `cCheckW6DBranch_sound`, `cCheckW6DBranch_i1_sound`) -/

private theorem gcBillSink_eq (q loss hW d : ℕ) :
    cBillSink q loss hW d = billSink (q + 1) loss (q + 1) hW d := by
  unfold cBillSink billSink
  simp only [gcForceNat_eq, gcNatMax_eq, Nat.add_sub_cancel_left]

private theorem gcBillFullCollar_eq (q loss hW d : ℕ) :
    cBillFullCollar q loss hW d = billFullCollar q loss hW d := rfl

private theorem gcDeltaListSink_eq (q k R hW loss cap : ℕ) (isFan : Bool) :
    ∀ (ds : List ℕ) (f : ℕ → ℕ),
      cDeltaListSink q k R hW loss cap isFan ds ((List.range k).map f) =
        (List.range k).map (fun t =>
          ds.foldl (fun acc d =>
            let h := max hW (max 1 (q + 1 + d - (q + 1)))
            max acc (dpMonoSharp q d R (q + 1 - h) (cPVal q 2 cap isFan) t -
              billSink (q + 1) loss (q + 1) hW d))
            (f t))
  | [], f => by simp [cDeltaListSink]
  | d :: rest, f => by
    unfold cDeltaListSink
    simp only [gcForceNat_eq, gcNatMax_eq, gcBillSink_eq, gcDpMonoList_same_eq, gcSubList_map,
      gcMaxLists_map]
    rw [gcDeltaListSink_eq q k R hW loss cap isFan rest]
    refine List.map_congr_left fun t _ => ?_
    simp only [List.foldl_cons, Nat.add_sub_cancel_left]

private theorem gcSReachSink_eq (q R hW loss : ℕ) :
    ∀ (ds : List ℕ) (acc : ℕ),
      cSReachSink q R hW loss ds acc =
        ds.foldl (fun a d => max a (dpIter q d R 0 0 false - billSink (q + 1) loss (q + 1) hW d)) acc
  | [], _ => rfl
  | d :: rest, acc => by
    unfold cSReachSink
    simp only [gcForceNat_eq, gcNatMax_eq, gcDpIter_eq, gcBillSink_eq]
    exact gcSReachSink_eq q R hW loss rest _

/-- **Soundness of `cCheckW6DSink` (Weapon 6D Branch A: Sink-in-`N`, `peel = 0`):** -/
theorem cCheckW6DSink_sound {q k ck loss hW b : ℕ} {ds : List ℕ}
    (hk1 : 1 ≤ k) (hcert : cCheckW6DSink q k ck loss hW b ds = true) :
    hW ≤ q + 1 ∧ 1 ≤ b ∧ b < q ∧ (ck = 0 ∨ 2 * ck < q / 2) ∧
    (∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) ∧
    ∃ minGain : ℕ,
      (0 < ck ∧ 2 ≤ k → ∀ j, 1 ≤ j → j < k →
        minGain ≤ gSink q (q + 1) k b (q + 1) hW loss (cPFan q 2 (ck - 1)) ds j -
          gSink q (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) ds j) ∧
      (cPMin q ck k + hW) * (cPMin q ck k + hW - 1) <
        (∑ j ∈ Icc 1 k, cDPMin q ck j * gSink q (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) ds j) +
        (if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * minGain else 0) +
        hW * sSink q (q + 1) b (q + 1) hW loss ds := by
  unfold cCheckW6DSink at hcert
  simp only [gcForceNat_eq, gcForceBool_eq, gcForceNatList_eq, gble_eq_decide, gblt_eq_decide,
    gbeq_eq_decide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨hhW, hb1⟩, hbq⟩, hckOk⟩, hdsB⟩, hlt⟩ := hcert
  have hds := cAllDsValid_sound hdsB
  let fA := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (dpMonoSharp q d (q - b) (q + 1 - h) (cPReg q 2 ck) t -
      billSink (q + 1) loss (q + 1) hW d)) 0
  let fB := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (dpMonoSharp q d b (q + 1 - h) (cPReg q 2 ck) t -
      billSink (q + 1) loss (q + 1) hW d)) 0
  have hda : cDeltaListSink q k (q - b) hW loss ck false ds (cZeros k) = (List.range k).map fA := by
    rw [gcZeros_eq, gcDeltaListSink_eq]; rfl
  have hdb : cDeltaListSink q k b hW loss ck false ds (cZeros k) = (List.range k).map fB := by
    rw [gcZeros_eq, gcDeltaListSink_eq]; rfl
  have hAB : q - b = b → fA = fB := fun h => by dsimp only [fA, fB]; rw [h]
  have hdb_sel : (if q - b = b then ((List.range k).map fA).reverse else ((List.range k).map fB).reverse) =
      ((List.range k).map fB).reverse := by
    by_cases hEq : q - b = b
    · rw [ite_eq_left hEq, hAB hEq]
    · rw [ite_eq_right hEq]
  rw [hda, hdb, hdb_sel] at hlt
  have hacc := gcAccumSum_eq q k b (q + 1) hW loss 2 ck ck ck ck false fA fB hAB k 1 0 0 (by omega) hk1
  rw [hacc, Nat.zero_add] at hlt
  dsimp only at hlt
  have hgR_eq : ∀ i,
      max (ellThreeCap (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) i) (fA (k - i)) +
      max (ellThreeCap (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) i) (fB (k - i)) =
      gSink q (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) ds i := fun i => by
    rw [ellThreeCap_same, ellThreeCap_same]; rfl
  have hlhs_eq : ∑ i ∈ Icc 1 k, prefixWeight q ck false i *
      (max (ellThreeCap (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) i) (fA (k - i)) +
       max (ellThreeCap (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) i) (fB (k - i))) =
      ∑ j ∈ Icc 1 k, cDPMin q ck j * gSink q (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) ds j :=
    sum_congr rfl fun j _ => by rw [hgR_eq j]; rfl
  have hstot : (if hW = 0 then 0 else
      hW * (cSReachSink q (q - b) hW loss ds 0 +
            if q - b = b then cSReachSink q (q - b) hW loss ds 0
            else cSReachSink q b hW loss ds 0)) = hW * sSink q (q + 1) b (q + 1) hW loss ds := by
    by_cases h0 : hW = 0
    · rw [ite_eq_left h0, h0, Nat.zero_mul]
    · rw [ite_eq_right h0]
      congr 1; unfold sSink
      rw [gcSReachSink_eq, gcSReachSink_eq]
      by_cases hEq : q - b = b
      · rw [ite_eq_left hEq, hEq]; rfl
      · rw [ite_eq_right hEq]; rfl
  rw [hlhs_eq, hstot] at hlt
  refine ⟨hhW, hb1, hbq, hckOk, fun d hd => ⟨(hds d hd).1, (hds d hd).2.1⟩, ?_⟩
  by_cases hbst : 0 < ck ∧ 2 ≤ k
  · rw [ite_eq_left hbst] at hlt
    let fAf := fun t => ds.foldl (fun acc d =>
      let h := max hW (max 1 (q + 1 + d - (q + 1)))
      max acc (dpMonoSharp q d (q - b) (q + 1 - h) (cPFan q 2 (ck - 1)) t -
        billSink (q + 1) loss (q + 1) hW d)) 0
    let fBf := fun t => ds.foldl (fun acc d =>
      let h := max hW (max 1 (q + 1 + d - (q + 1)))
      max acc (dpMonoSharp q d b (q + 1 - h) (cPFan q 2 (ck - 1)) t -
        billSink (q + 1) loss (q + 1) hW d)) 0
    have hdaf : cDeltaListSink q k (q - b) hW loss (ck - 1) true ds (cZeros k) = (List.range k).map fAf := by
      rw [gcZeros_eq, gcDeltaListSink_eq]; rfl
    have hdbf : cDeltaListSink q k b hW loss (ck - 1) true ds (cZeros k) = (List.range k).map fBf := by
      rw [gcZeros_eq, gcDeltaListSink_eq]; rfl
    have hABf : q - b = b → fAf = fBf := fun h => by dsimp only [fAf, fBf]; rw [h]
    have hdbf_sel : (if q - b = b then ((List.range k).map fAf).reverse else ((List.range k).map fBf).reverse) =
        ((List.range k).map fBf).reverse := by
      by_cases hEq : q - b = b
      · rw [ite_eq_left hEq, hABf hEq]
      · rw [ite_eq_right hEq]
    rw [hdaf, hdbf, hdbf_sel] at hlt
    have hk_eq : k - 1 + 1 = k := by omega
    have hmg := gcMinBoostDiff_sound q k b (q + 1) hW loss 2 ck ck ck (ck - 1) (ck - 1) (ck - 1)
      fA fB fAf fBf hAB hABf (k - 1) 1 0 true (by omega) (Or.inr (by omega))
    dsimp only at hmg
    rw [hk_eq] at hmg
    refine ⟨cMinBoostDiff q k b (q + 1) hW loss 2 ck ck ck (ck - 1) (ck - 1) (ck - 1) (decide (q - b = b))
      (k - 1) 1 ((List.range k).map fA).reverse ((List.range k).map fB).reverse
      ((List.range k).map fAf).reverse ((List.range k).map fBf).reverse 0 true, ?_, ?_⟩
    · intro _ j hj1 hjk
      have h1 := hmg.2 j hj1 (by omega)
      have hgF_eq :
          max (ellThreeCap (q + 1) k (q - b) (q + 1) hW loss (cPFan q 2 (ck - 1)) (cPFan q 2 (ck - 1)) (cPFan q 2 (ck - 1)) j) (fAf (k - j)) +
          max (ellThreeCap (q + 1) k b (q + 1) hW loss (cPFan q 2 (ck - 1)) (cPFan q 2 (ck - 1)) (cPFan q 2 (ck - 1)) j) (fBf (k - j)) =
          gSink q (q + 1) k b (q + 1) hW loss (cPFan q 2 (ck - 1)) ds j := by
        rw [ellThreeCap_same, ellThreeCap_same]; rfl
      rwa [hgF_eq, hgR_eq j] at h1
    · rwa [ite_eq_left hbst]
  · rw [ite_eq_right hbst] at hlt
    refine ⟨0, fun h => (hbst h).elim, ?_⟩
    rwa [ite_eq_right hbst]

private theorem gcDeltaListNoSink_eq {q : ℕ} (hq1 : 1 ≤ q) (k R hW loss cap : ℕ) (isFan : Bool) :
    ∀ (ds : List ℕ) (f : ℕ → ℕ),
      cDeltaListNoSink q k R hW loss cap isFan ds ((List.range k).map f) =
        (List.range k).map (fun t =>
          ds.foldl (fun acc d =>
            let h := max hW (max 1 (q + 1 + d - (q + 1)))
            max acc (max
              (dpMonoSharp q d R (q + 1 - h) (cPVal q 2 cap isFan) t -
                billNested q (q + 1) loss (q + 1) hW d)
              (dpMonoSharp q d R 0 (cPVal q 2 cap isFan) t -
                billFullCollar q loss hW d)))
            (f t))
  | [], f => by simp [cDeltaListNoSink]
  | d :: rest, f => by
    unfold cDeltaListNoSink
    simp only [gcForceNat_eq, gcNatMax_eq, gcBillNested_eq hq1, gcBillFullCollar_eq,
      gcDpMonoList_same_eq, gcSubList_map, gcMaxLists_map]
    rw [gcDeltaListNoSink_eq hq1 k R hW loss cap isFan rest]
    refine List.map_congr_left fun t _ => ?_
    simp only [List.foldl_cons, Nat.add_sub_cancel_left]

private theorem gcDpMono1_eq (q d R nmh ck : ℕ) :
    cDpMono1 q d R nmh ck = dpMonoSharp q d R nmh (cPReg q 2 ck) 1 := by
  unfold cDpMono1
  rw [gcNatMax_eq, gcDpRaw_eq, gcDpRaw_eq, dpRawTwoCap_same, dpRawTwoCap_same]
  rfl

private theorem gcReachNoSink_eq {q : ℕ} (hq1 : 1 ≤ q) (R hW loss ck : ℕ) :
    ∀ (ds : List ℕ) (rStd rB1 rB2b rCh1 rCh3 : ℕ),
      cReachNoSink q R hW loss ck ds rStd rB1 rB2b rCh1 rCh3 =
        let fStd := ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d R (cPReg q 2 ck))) rStd
        let fB1 := ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d R (cPReg q 2 ck))) rB1
        let fB2b := ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d R (cPReg q 2 ck))) rB2b
        let fCh1 := ds.foldl (fun acc d =>
          max acc (max (dpIter q d (R - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                       (dpIter q d (R - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) rCh1
        let fCh3 := ds.foldl (fun acc d =>
          max acc (max (dpIter q d (R - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                       (dpIter q d (R - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) rCh3
        (fStd, max fStd fB1, max fStd fB2b, fCh1, fCh3)
  | [], rStd, rB1, rB2b, rCh1, rCh3 => by
    unfold cReachNoSink; simp only [gcNatMax_eq, List.foldl_nil]
  | d :: rest, rStd, rB1, rB2b, rCh1, rCh3 => by
    unfold cReachNoSink
    simp only [gcForceNat_eq, gcNatMax_eq, gcBillNested_eq hq1, gcBillFullCollar_eq,
      gcDpIter_eq, gcDpMono1_eq, gbeq_eq_decide, decide_eq_true_eq]
    rw [gcReachNoSink_eq hq1 R hW loss ck rest]
    dsimp only [List.foldl_cons, sStepNoSinkStd, sStepFullCollar, sStepNoSinkB1, sStepNoSinkB2b]
    simp only [Nat.add_sub_cancel_left]

/-- Unified 7-branch LHS expression matching all 7 disjuncts of
`Weapon6EvenClose.closed_layer_noSink_weapon6D_sum` (`brIdx ∈ 0..6`). -/
def w6dBranchVal (q k b hW loss brIdx : ℕ) (P0 : ℕ → ℕ) (ds : List ℕ) (uSum : ℕ) : ℕ :=
  let gk := gNoSink q k b hW loss P0 ds k
  let d1 := gChordW6 q k b hW loss (q - 1) P0 ds - gk
  let d3 := gChordW6 q k b hW loss (q + 1) P0 ds - gk
  let sStd := sNoSinkStd q b loss hW P0 ds
  let sB1 := sNoSinkB1 q b loss hW P0 ds
  let sB2b := sNoSinkB2b q b loss hW P0 ds
  if brIdx = 0 then uSum + hW * sB1
  else if brIdx = 1 then uSum + d3 + hW * sB2b
  else if brIdx = 2 then uSum + 3 * d1 + hW * sStd
  else if brIdx = 3 then
    let nhit := (hW * ((q + 2) / 2) + q) / (q + 1)
    uSum + d3 + d1 + nhit * sB2b + (hW - nhit) * sStd
  else if brIdx = 4 then uSum + 2 * d1 + sB1 + (hW - 1) * sStd
  else if brIdx = 5 then uSum + d3 + sB1 + (hW - 1) * min sB1 sB2b
  else
    let na := (hW * (q - 1) + q) / (q + 1)
    uSum + d1 + na * sB1 + (hW - na) * sStd

/-- **Soundness of `cCheckW6DBranch` (Standard `i1 = 0` Case, All 7 Weapon 6D Branches):** -/
theorem cCheckW6DBranch_sound {q k ck loss hW b brIdx : ℕ} {ds : List ℕ}
    (hk1 : 1 ≤ k) (hcert : cCheckW6DBranch q k ck loss hW b ds brIdx 0 = true) :
    (1 ≤ hW ∧ hW ≤ q + 1 ∧ 2 ≤ b ∧ b + 2 ≤ q ∧ ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) ∧
    (ck = 0 ∨ 2 * ck < q / 2) ∧
    ∃ minGain : ℕ,
      (0 < ck ∧ 2 ≤ k → ∀ j, 1 ≤ j → j < k →
        minGain ≤ gNoSink q k b hW loss (cPFan q 2 (ck - 1)) ds j -
          gNoSink q k b hW loss (cPReg q 2 ck) ds j) ∧
      (cPMin q ck k + hW) * (cPMin q ck k + hW - 1) <
        w6dBranchVal q k b hW loss brIdx (cPReg q 2 ck) ds
          ((∑ j ∈ Icc 1 k, cDPMin q ck j * gNoSink q k b hW loss (cPReg q 2 ck) ds j) +
           if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * minGain else 0) := by
  unfold cCheckW6DBranch at hcert
  simp only [gcForceNat_eq, gcForceBool_eq, gcForceNatList_eq, gble_eq_decide, gblt_eq_decide,
    gbeq_eq_decide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨hhW1, hhWq⟩, hb2⟩, hbq2⟩, hckOk⟩, hdsB⟩, _⟩, hlt⟩ := hcert
  have hds := cAllDsValid_sound hdsB
  have hq1 : 1 ≤ q := by omega
  simp only [show ¬ (0 : ℕ) < 0 by omega, ↓reduceIte] at hlt
  let fA := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (max
      (dpMonoSharp q d (q - b) (q + 1 - h) (cPReg q 2 ck) t - billNested q (q + 1) loss (q + 1) hW d)
      (dpMonoSharp q d (q - b) 0 (cPReg q 2 ck) t - billFullCollar q loss hW d))) 0
  let fB := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (max
      (dpMonoSharp q d b (q + 1 - h) (cPReg q 2 ck) t - billNested q (q + 1) loss (q + 1) hW d)
      (dpMonoSharp q d b 0 (cPReg q 2 ck) t - billFullCollar q loss hW d))) 0
  have hda : cDeltaListNoSink q k (q - b) hW loss ck false ds (cZeros k) = (List.range k).map fA := by
    rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
  have hdb : cDeltaListNoSink q k b hW loss ck false ds (cZeros k) = (List.range k).map fB := by
    rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
  have hAB : q - b = b → fA = fB := fun h => by dsimp only [fA, fB]; rw [h]
  have hdb_sel : (if q - b = b then ((List.range k).map fA).reverse else ((List.range k).map fB).reverse) =
      ((List.range k).map fB).reverse := by
    by_cases hEq : q - b = b
    · rw [ite_eq_left hEq, hAB hEq]
    · rw [ite_eq_right hEq]
  rw [hda, hdb, hdb_sel] at hlt
  have hacc := gcAccumSum_eq q k b (q + 1) hW loss 2 ck ck ck ck false fA fB hAB k 1 0 0 (by omega) hk1
  rw [hacc, Nat.zero_add] at hlt
  dsimp only at hlt
  have hgR_eq : ∀ i,
      max (ellThreeCap (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) i) (fA (k - i)) +
      max (ellThreeCap (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) i) (fB (k - i)) =
      gNoSink q k b hW loss (cPReg q 2 ck) ds i := fun i => by
    rw [ellThreeCap_same, ellThreeCap_same]; rfl
  have hgk_eq :
      max (ellThreeCap (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) k) (fA 0) +
      max (ellThreeCap (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) k) (fB 0) =
      gNoSink q k b hW loss (cPReg q 2 ck) ds k := by
    simpa only [Nat.sub_self] using hgR_eq k
  have hbase_eq : ∑ i ∈ Icc 1 k, prefixWeight q ck false i *
      (max (ellThreeCap (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) i) (fA (k - i)) +
       max (ellThreeCap (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) (cPReg q 2 ck) (cPReg q 2 ck) i) (fB (k - i))) =
      ∑ j ∈ Icc 1 k, cDPMin q ck j * gNoSink q k b hW loss (cPReg q 2 ck) ds j :=
    sum_congr rfl fun j _ => by rw [hgR_eq j]; rfl
  have hrA := gcReachNoSink_eq hq1 (q - b) hW loss ck ds 0 0 0 0 0
  have hrB := gcReachNoSink_eq hq1 b hW loss ck ds 0 0 0 0 0
  have hreach_sel : ∀ (A B : ℕ × ℕ × ℕ × ℕ × ℕ),
      (q - b = b → A = B) → (if q - b = b then A else B) = B := fun A B hAB' => by
    by_cases hEq : q - b = b
    · rw [ite_eq_left hEq, hAB' hEq]
    · rw [ite_eq_right hEq]
  rw [hbase_eq, hgk_eq, hrA, hrB] at hlt
  dsimp only at hlt
  rw [hreach_sel _ _ (fun hEq => by rw [hEq])] at hlt
  dsimp only at hlt
  simp only [gcNatMax_eq, gcNatMin_eq, gcEllGen_eq, ellThreeCap_same, gcPVal_false] at hlt
  have hbr_eq : ∀ uSum : ℕ,
      (if brIdx = 0 then
          uSum + hW * (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0)
                           (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 ck))) 0) +
                       max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
                           (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 ck))) 0))
       else if brIdx = 1 then
          uSum + (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 ck) ds k) +
          hW * (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0)
                    (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d (q - b) (cPReg q 2 ck))) 0) +
                max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
                    (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d b (cPReg q 2 ck))) 0))
       else if brIdx = 2 then
          uSum + 3 * (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) k)
                          (ds.foldl (fun acc d => max acc (max
                            (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                            (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) +
                      max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) k)
                          (ds.foldl (fun acc d => max acc (max
                            (dpIter q d (b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                            (dpIter q d (b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) -
                      gNoSink q k b hW loss (cPReg q 2 ck) ds k) +
          hW * (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0 +
                ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
       else if brIdx = 3 then
          uSum + (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 ck) ds k) +
                 (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 ck) ds k) +
          (hW * ((q + 2) / 2) + q) / (q + 1) *
            (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d (q - b) (cPReg q 2 ck))) 0) +
             max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d b (cPReg q 2 ck))) 0)) +
          (hW - (hW * ((q + 2) / 2) + q) / (q + 1)) *
            (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0 +
             ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
       else if brIdx = 4 then
          uSum + 2 * (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) k)
                          (ds.foldl (fun acc d => max acc (max
                            (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                            (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) +
                      max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) k)
                          (ds.foldl (fun acc d => max acc (max
                            (dpIter q d (b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                            (dpIter q d (b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) -
                      gNoSink q k b hW loss (cPReg q 2 ck) ds k) +
          (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0)
               (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 ck))) 0) +
           max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
               (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 ck))) 0)) +
          (hW - 1) * (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0 +
                      ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
       else if brIdx = 5 then
          uSum + (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 ck) ds k) +
          (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0)
               (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 ck))) 0) +
           max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
               (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 ck))) 0)) +
          (hW - 1) * min
            (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 ck))) 0) +
             max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 ck))) 0))
            (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d (q - b) (cPReg q 2 ck))) 0) +
             max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d b (cPReg q 2 ck))) 0))
       else
          uSum + (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 ck) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 ck) ds k) +
          (hW * (q - 1) + q) / (q + 1) *
            (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 ck))) 0) +
             max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 ck))) 0)) +
          (hW - (hW * (q - 1) + q) / (q + 1)) *
            (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 ck))) 0 +
             ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 ck))) 0)) =
      w6dBranchVal q k b hW loss brIdx (cPReg q 2 ck) ds uSum := fun _ => rfl
  rw [hbr_eq] at hlt
  refine ⟨⟨hhW1, hhWq, hb2, hbq2, fun d hd => ⟨(hds d hd).1, (hds d hd).2.1⟩⟩, hckOk, ?_⟩
  by_cases hbst : 0 < ck ∧ 2 ≤ k
  · rw [ite_eq_left hbst] at hlt
    let fAf := fun t => ds.foldl (fun acc d =>
      let h := max hW (max 1 (q + 1 + d - (q + 1)))
      max acc (max
        (dpMonoSharp q d (q - b) (q + 1 - h) (cPFan q 2 (ck - 1)) t - billNested q (q + 1) loss (q + 1) hW d)
        (dpMonoSharp q d (q - b) 0 (cPFan q 2 (ck - 1)) t - billFullCollar q loss hW d))) 0
    let fBf := fun t => ds.foldl (fun acc d =>
      let h := max hW (max 1 (q + 1 + d - (q + 1)))
      max acc (max
        (dpMonoSharp q d b (q + 1 - h) (cPFan q 2 (ck - 1)) t - billNested q (q + 1) loss (q + 1) hW d)
        (dpMonoSharp q d b 0 (cPFan q 2 (ck - 1)) t - billFullCollar q loss hW d))) 0
    have hdaf : cDeltaListNoSink q k (q - b) hW loss (ck - 1) true ds (cZeros k) = (List.range k).map fAf := by
      rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
    have hdbf : cDeltaListNoSink q k b hW loss (ck - 1) true ds (cZeros k) = (List.range k).map fBf := by
      rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
    have hABf : q - b = b → fAf = fBf := fun h => by dsimp only [fAf, fBf]; rw [h]
    have hdbf_sel : (if q - b = b then ((List.range k).map fAf).reverse else ((List.range k).map fBf).reverse) =
        ((List.range k).map fBf).reverse := by
      by_cases hEq : q - b = b
      · rw [ite_eq_left hEq, hABf hEq]
      · rw [ite_eq_right hEq]
    rw [hdaf, hdbf, hdbf_sel] at hlt
    have hk_eq : k - 1 + 1 = k := by omega
    have hmg := gcMinBoostDiff_sound q k b (q + 1) hW loss 2 ck ck ck (ck - 1) (ck - 1) (ck - 1)
      fA fB fAf fBf hAB hABf (k - 1) 1 0 true (by omega) (Or.inr (by omega))
    dsimp only at hmg
    rw [hk_eq] at hmg
    refine ⟨cMinBoostDiff q k b (q + 1) hW loss 2 ck ck ck (ck - 1) (ck - 1) (ck - 1) (decide (q - b = b))
      (k - 1) 1 ((List.range k).map fA).reverse ((List.range k).map fB).reverse
      ((List.range k).map fAf).reverse ((List.range k).map fBf).reverse 0 true, ?_, ?_⟩
    · intro _ j hj1 hjk
      have h1 := hmg.2 j hj1 (by omega)
      have hgF_eq :
          max (ellThreeCap (q + 1) k (q - b) (q + 1) hW loss (cPFan q 2 (ck - 1)) (cPFan q 2 (ck - 1)) (cPFan q 2 (ck - 1)) j) (fAf (k - j)) +
          max (ellThreeCap (q + 1) k b (q + 1) hW loss (cPFan q 2 (ck - 1)) (cPFan q 2 (ck - 1)) (cPFan q 2 (ck - 1)) j) (fBf (k - j)) =
          gNoSink q k b hW loss (cPFan q 2 (ck - 1)) ds j := by
        rw [ellThreeCap_same, ellThreeCap_same]; rfl
      rwa [hgF_eq, hgR_eq j] at h1
    · rwa [ite_eq_left hbst]
  · rw [ite_eq_right hbst] at hlt
    refine ⟨0, fun h => (hbst h).elim, ?_⟩
    rwa [ite_eq_right hbst]

/-- **Soundness of `cCheckW6DBranch` (`0 < i1` `i₁`-Split Case, `ck = 1`, All 7 Weapon 6D Branches):** -/
theorem cCheckW6DBranch_i1_sound {q k ck loss hW b brIdx i1 : ℕ} {ds : List ℕ}
    (hk1 : 1 ≤ k) (hi1 : 0 < i1)
    (hcert : cCheckW6DBranch q k ck loss hW b ds brIdx i1 = true) :
    ck = 1 ∧ i1 < k ∧
    (1 ≤ hW ∧ hW ≤ q + 1 ∧ 2 ≤ b ∧ b + 2 ≤ q ∧ ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) ∧
    ∃ mFan mA0 : ℕ,
      let g1 := gNoSink q k b hW loss (cPReg q 2 1) ds
      let gF := gNoSink q k b hW loss (cPFan q 2 0) ds
      let g0 := gNoSink q k b hW loss (cPReg q 2 0) ds
      let a0Max := if i1 + 2 < k then i1 + 2 else if i1 + 1 < k then i1 + 1 else 0
      let a0Size := if i1 + 2 < k then 2 * q + 1 else if i1 + 1 < k then q else 0
      (∀ j, i1 ≤ j → j < k → mFan ≤ gF j - g1 j) ∧
      (∀ j, 1 ≤ j → j ≤ a0Max → 1 ≤ a0Max → mA0 ≤ g0 j - g1 j) ∧
      (cPMin q 1 k + hW) * (cPMin q 1 k + hW - 1) <
        w6dBranchVal q k b hW loss brIdx (cPReg q 2 1) ds
          ((∑ j ∈ Icc 1 k, (if j = i1 + 1 then q else q + 1) * g1 j) +
           (q + 1) * mFan + a0Size * mA0) := by
  unfold cCheckW6DBranch at hcert
  simp only [gcForceNat_eq, gcForceBool_eq, gcForceNatList_eq, gble_eq_decide, gblt_eq_decide,
    gbeq_eq_decide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨hhW1, hhWq⟩, hb2⟩, hbq2⟩, _⟩, hdsB⟩, hi1Ok⟩, hlt⟩ := hcert
  have hck1 : ck = 1 := by
    rcases hi1Ok with h0 | ⟨h1, _⟩
    · omega
    · exact h1
  have hi1k : i1 < k := by
    rcases hi1Ok with h0 | ⟨_, h2⟩
    · omega
    · exact h2
  subst hck1
  have hds := cAllDsValid_sound hdsB
  have hq1 : 1 ≤ q := by omega
  rw [ite_eq_left hi1] at hlt
  let fA := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (max
      (dpMonoSharp q d (q - b) (q + 1 - h) (cPReg q 2 1) t - billNested q (q + 1) loss (q + 1) hW d)
      (dpMonoSharp q d (q - b) 0 (cPReg q 2 1) t - billFullCollar q loss hW d))) 0
  let fB := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (max
      (dpMonoSharp q d b (q + 1 - h) (cPReg q 2 1) t - billNested q (q + 1) loss (q + 1) hW d)
      (dpMonoSharp q d b 0 (cPReg q 2 1) t - billFullCollar q loss hW d))) 0
  let fAf := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (max
      (dpMonoSharp q d (q - b) (q + 1 - h) (cPFan q 2 0) t - billNested q (q + 1) loss (q + 1) hW d)
      (dpMonoSharp q d (q - b) 0 (cPFan q 2 0) t - billFullCollar q loss hW d))) 0
  let fBf := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (max
      (dpMonoSharp q d b (q + 1 - h) (cPFan q 2 0) t - billNested q (q + 1) loss (q + 1) hW d)
      (dpMonoSharp q d b 0 (cPFan q 2 0) t - billFullCollar q loss hW d))) 0
  let fA0 := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (max
      (dpMonoSharp q d (q - b) (q + 1 - h) (cPReg q 2 0) t - billNested q (q + 1) loss (q + 1) hW d)
      (dpMonoSharp q d (q - b) 0 (cPReg q 2 0) t - billFullCollar q loss hW d))) 0
  let fB0 := fun t => ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - (q + 1)))
    max acc (max
      (dpMonoSharp q d b (q + 1 - h) (cPReg q 2 0) t - billNested q (q + 1) loss (q + 1) hW d)
      (dpMonoSharp q d b 0 (cPReg q 2 0) t - billFullCollar q loss hW d))) 0
  have hda : cDeltaListNoSink q k (q - b) hW loss 1 false ds (cZeros k) = (List.range k).map fA := by
    rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
  have hdb : cDeltaListNoSink q k b hW loss 1 false ds (cZeros k) = (List.range k).map fB := by
    rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
  have hdaf : cDeltaListNoSink q k (q - b) hW loss 0 true ds (cZeros k) = (List.range k).map fAf := by
    rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
  have hdbf : cDeltaListNoSink q k b hW loss 0 true ds (cZeros k) = (List.range k).map fBf := by
    rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
  have hda0 : cDeltaListNoSink q k (q - b) hW loss 0 false ds (cZeros k) = (List.range k).map fA0 := by
    rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
  have hdb0 : cDeltaListNoSink q k b hW loss 0 false ds (cZeros k) = (List.range k).map fB0 := by
    rw [gcZeros_eq, gcDeltaListNoSink_eq hq1]; rfl
  have hAB : q - b = b → fA = fB := fun h => by dsimp only [fA, fB]; rw [h]
  have hABf : q - b = b → fAf = fBf := fun h => by dsimp only [fAf, fBf]; rw [h]
  have hAB0 : q - b = b → fA0 = fB0 := fun h => by dsimp only [fA0, fB0]; rw [h]
  have hsel : ∀ (gX gY : ℕ → ℕ), (q - b = b → gX = gY) →
      (if q - b = b then ((List.range k).map gX).reverse else ((List.range k).map gY).reverse) =
      ((List.range k).map gY).reverse := fun gX gY hXY => by
    by_cases hEq : q - b = b
    · rw [ite_eq_left hEq, hXY hEq]
    · rw [ite_eq_right hEq]
  rw [hda, hdb, hdaf, hdbf, hda0, hdb0, hsel fA fB hAB, hsel fAf fBf hABf, hsel fA0 fB0 hAB0] at hlt
  have hacc1 := gcI1Accum_sound q k b (q + 1) hW loss 2 i1 fA fB fAf fBf fA0 fB0 hAB hABf hAB0
    k 1 0 0 true 0 true (by omega)
  dsimp only at hacc1
  set res := cI1Accum q k b (q + 1) hW loss 2 i1 (decide (q - b = b)) k 1
    ((List.range k).map fA).reverse ((List.range k).map fB).reverse
    ((List.range k).map fAf).reverse ((List.range k).map fBf).reverse
    ((List.range k).map fA0).reverse ((List.range k).map fB0).reverse 0 0 true 0 true
  rcases hres : res with ⟨base, mFan, mA0⟩
  have hacc_gk := gcAccumSum_eq q k b (q + 1) hW loss 2 1 1 1 1 false fA fB hAB k 1 0 0 (by omega) hk1
  rw [hres, hacc_gk] at hlt
  rw [hres] at hacc1
  dsimp only at hacc1 hlt
  have hg1_eq : ∀ i,
      max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 1) i) (fA (k - i)) +
      max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 1) i) (fB (k - i)) =
      gNoSink q k b hW loss (cPReg q 2 1) ds i := fun _ => rfl
  have hgF_eq : ∀ i,
      max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPFan q 2 0) i) (fAf (k - i)) +
      max (ellNested (q + 1) k b (q + 1) hW loss (cPFan q 2 0) i) (fBf (k - i)) =
      gNoSink q k b hW loss (cPFan q 2 0) ds i := fun _ => rfl
  have hg0_eq : ∀ i,
      max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 0) i) (fA0 (k - i)) +
      max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 0) i) (fB0 (k - i)) =
      gNoSink q k b hW loss (cPReg q 2 0) ds i := fun _ => rfl
  have hgk_eq :
      max (ellThreeCap (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 1) (cPReg q 2 1) (cPReg q 2 1) k) (fA 0) +
      max (ellThreeCap (q + 1) k b (q + 1) hW loss (cPReg q 2 1) (cPReg q 2 1) (cPReg q 2 1) k) (fB 0) =
      gNoSink q k b hW loss (cPReg q 2 1) ds k := by
    rw [ellThreeCap_same, ellThreeCap_same]
    simpa only [Nat.sub_self] using hg1_eq k
  have hbase_eq : base = ∑ j ∈ Icc 1 k, (if j = i1 + 1 then q else q + 1) *
      gNoSink q k b hW loss (cPReg q 2 1) ds j := by
    rw [hacc1.1, Nat.zero_add]
    exact sum_congr rfl fun j _ => by rw [hg1_eq j]
  have hrA := gcReachNoSink_eq hq1 (q - b) hW loss 1 ds 0 0 0 0 0
  have hrB := gcReachNoSink_eq hq1 b hW loss 1 ds 0 0 0 0 0
  have hreach_sel : ∀ (A B : ℕ × ℕ × ℕ × ℕ × ℕ),
      (q - b = b → A = B) → (if q - b = b then A else B) = B := fun A B hAB' => by
    by_cases hEq : q - b = b
    · rw [ite_eq_left hEq, hAB' hEq]
    · rw [ite_eq_right hEq]
  rw [hbase_eq, hgk_eq, hrA, hrB] at hlt
  dsimp only at hlt
  rw [hreach_sel _ _ (fun hEq => by rw [hEq])] at hlt
  dsimp only at hlt
  simp only [gcNatMax_eq, gcNatMin_eq, gcEllGen_eq, ellThreeCap_same, gcPVal_false] at hlt
  have hbr_eq : ∀ uSum : ℕ,
      (if brIdx = 0 then
          uSum + hW * (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0)
                           (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 1))) 0) +
                       max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
                           (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 1))) 0))
       else if brIdx = 1 then
          uSum + (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 1) ds k) +
          hW * (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0)
                    (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d (q - b) (cPReg q 2 1))) 0) +
                max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
                    (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d b (cPReg q 2 1))) 0))
       else if brIdx = 2 then
          uSum + 3 * (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 1) k)
                          (ds.foldl (fun acc d => max acc (max
                            (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                            (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) +
                      max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 1) k)
                          (ds.foldl (fun acc d => max acc (max
                            (dpIter q d (b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                            (dpIter q d (b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) -
                      gNoSink q k b hW loss (cPReg q 2 1) ds k) +
          hW * (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0 +
                ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
       else if brIdx = 3 then
          uSum + (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 1) ds k) +
                 (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 1) ds k) +
          (hW * ((q + 2) / 2) + q) / (q + 1) *
            (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d (q - b) (cPReg q 2 1))) 0) +
             max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d b (cPReg q 2 1))) 0)) +
          (hW - (hW * ((q + 2) / 2) + q) / (q + 1)) *
            (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0 +
             ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
       else if brIdx = 4 then
          uSum + 2 * (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 1) k)
                          (ds.foldl (fun acc d => max acc (max
                            (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                            (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) +
                      max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 1) k)
                          (ds.foldl (fun acc d => max acc (max
                            (dpIter q d (b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                            (dpIter q d (b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) -
                      gNoSink q k b hW loss (cPReg q 2 1) ds k) +
          (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0)
               (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 1))) 0) +
           max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
               (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 1))) 0)) +
          (hW - 1) * (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0 +
                      ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
       else if brIdx = 5 then
          uSum + (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q + 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 1) ds k) +
          (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0)
               (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 1))) 0) +
           max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
               (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 1))) 0)) +
          (hW - 1) * min
            (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 1))) 0) +
             max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 1))) 0))
            (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d (q - b) (cPReg q 2 1))) 0) +
             max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d b (cPReg q 2 1))) 0))
       else
          uSum + (max (ellNested (q + 1) k (q - b) (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (q - b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) +
                  max (ellNested (q + 1) k b (q + 1) hW loss (cPReg q 2 1) k)
                      (ds.foldl (fun acc d => max acc (max
                        (dpIter q d (b - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d)
                        (dpIter q d (b - 1) 0 (max d (q - 1)) false - billFullCollar q loss hW d))) 0) -
                  gNoSink q k b hW loss (cPReg q 2 1) ds k) +
          (hW * (q - 1) + q) / (q + 1) *
            (max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d (q - b) (cPReg q 2 1))) 0) +
             max (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)
                 (ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d b (cPReg q 2 1))) 0)) +
          (hW - (hW * (q - 1) + q) / (q + 1)) *
            (ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d (q - b) (cPReg q 2 1))) 0 +
             ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d b (cPReg q 2 1))) 0)) =
      w6dBranchVal q k b hW loss brIdx (cPReg q 2 1) ds uSum := fun _ => rfl
  rw [hbr_eq] at hlt
  refine ⟨rfl, hi1k, ⟨hhW1, hhWq, hb2, hbq2, fun d hd => ⟨(hds d hd).1, (hds d hd).2.1⟩⟩,
    mFan, mA0, ?_, ?_, hlt⟩
  · intro j hj1 hjk
    have := hacc1.2.1.2 j (by omega) hjk hj1
    rwa [hgF_eq j, hg1_eq j] at this
  · intro j hj1 hj2 ha
    have := hacc1.2.2.2 j hj1 hj2 ha
    rwa [hg0_eq j, hg1_eq j] at this

/-- Packaged 7-branch Weapon 6D + `i₁`-split certificates for `(q = 16, k = 7, ck = 1, e = 1, N = 17)`. -/
theorem w6d_q16_i1_certs {i1 : ℕ} (h1 : 1 ≤ i1) (h2 : i1 < 7) :
    ∃ hW1 b1 ds1 hW2 b2 ds2 hW3 b3 ds3 hW4 b4 ds4 hW5 b5 ds5 hW6 b6 ds6 hW7 b7 ds7,
      cCheckW6DBranch 16 7 1 1 hW1 b1 ds1 0 i1 = true ∧
      cCheckW6DBranch 16 7 1 1 hW2 b2 ds2 1 i1 = true ∧
      cCheckW6DBranch 16 7 1 1 hW3 b3 ds3 2 i1 = true ∧
      cCheckW6DBranch 16 7 1 1 hW4 b4 ds4 3 i1 = true ∧
      cCheckW6DBranch 16 7 1 1 hW5 b5 ds5 4 i1 = true ∧
      cCheckW6DBranch 16 7 1 1 hW6 b6 ds6 5 i1 = true ∧
      cCheckW6DBranch 16 7 1 1 hW7 b7 ds7 6 i1 = true := by
  rcases (by omega : i1 = 1 ∨ i1 = 2 ∨ i1 = 3 ∨ i1 = 4 ∨ i1 = 5 ∨ i1 = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4, 8, [3, 4], 4, 8, [3, 4], 4, 8, [3, 4], 4, 8, [3, 4], 4, 8, [3, 4], 4, 8, [3, 4], 4, 8, [3, 4],
      cert_i1_w6d_q16_i1.2⟩
  · exact ⟨4, 8, [3, 4], 4, 8, [2, 4], 4, 8, [3, 4], 4, 8, [2, 4], 4, 8, [3, 4], 4, 8, [3, 4], 4, 8, [2, 4],
      cert_i1_w6d_q16_i2⟩
  · exact ⟨4, 8, [2, 4], 4, 8, [2, 4], 4, 8, [2, 4], 4, 8, [2, 4], 4, 8, [2, 4], 4, 8, [2, 4], 4, 8, [2, 4],
      cert_i1_w6d_q16_i3⟩
  · exact ⟨4, 8, [2, 4], 3, 8, [2, 4], 4, 8, [2, 4], 3, 8, [2, 4], 4, 8, [2, 4], 4, 8, [2, 4], 4, 8, [2, 4],
      cert_i1_w6d_q16_i4⟩
  · exact ⟨4, 8, [2, 4], 3, 8, [2, 4], 4, 8, [2, 4], 3, 8, [2, 4], 4, 8, [2, 4], 4, 8, [2, 4], 4, 8, [2, 4],
      cert_i1_w6d_q16_i5⟩
  · exact ⟨1, 6, [3, 5], 1, 6, [3, 5], 1, 7, [3, 5], 1, 7, [3, 5], 1, 7, [3, 5], 1, 6, [3, 5], 1, 6, [3, 5],
      cert_i1_w6d_q16_i6⟩

/-! #### 5D. Case B2b High-`m` Verifier (`cCheckCaseBHighM_sound` & `caseB_high_m_certs`) -/

private theorem ellNested_cPReg_q_eq_pAlt {q k R nCard hW loss j : ℕ} (hR2q : R ≤ 2 * q) :
    ellNested (q + 1) k R nCard hW loss (cPReg q 1 q) j =
      ellNested (q + 1) k R nCard hW loss (pAlt q) j := by
  rw [← ellThreeCap_same, ← ellThreeCap_same]
  unfold ellThreeCap
  dsimp only
  by_cases hR : R ≤ k - j
  · rw [ite_eq_left hR, ite_eq_left hR]
    exact cPReg_cap_q_eq_pAlt hR2q
  · rw [ite_eq_right hR, ite_eq_right hR]
    have h0 : cPReg q 1 q (k - j) = pAlt q (k - j) := cPReg_cap_q_eq_pAlt (by omega)
    rw [h0]
    by_cases h1 : k - j + 1 ≤ R
    · have hp1 : cPReg q 1 q (k - j + 1) = pAlt q (k - j + 1) := cPReg_cap_q_eq_pAlt (by omega)
      rw [ite_eq_left h1, ite_eq_left h1, hp1]
      by_cases h2 : k - j + 2 ≤ R
      · have hp2 : cPReg q 1 q (k - j + 2) = pAlt q (k - j + 2) := cPReg_cap_q_eq_pAlt (by omega)
        rw [ite_eq_left h2, ite_eq_left h2, hp2]
      · rw [ite_eq_right h2, ite_eq_right h2]
    · have h2 : ¬ k - j + 2 ≤ R := by omega
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]

private theorem dpRawSharp_cPReg_q_eq_pAlt {q d R nmh t : ℕ} (hR2q : R ≤ 2 * q) :
    dpRawSharp q d R nmh (cPReg q 1 q) t = dpRawSharp q d R nmh (pAlt q) t := by
  unfold dpRawSharp
  by_cases hRt : R ≤ t
  · rw [ite_eq_left hRt, ite_eq_left hRt]
    exact cPReg_cap_q_eq_pAlt hR2q
  · rw [ite_eq_right hRt, ite_eq_right hRt]
    have hp0 : (if 1 ≤ t then cPReg q 1 q (t - 1) else 0) = (if 1 ≤ t then pAlt q (t - 1) else 0) := by
      split_ifs with ht
      · exact cPReg_cap_q_eq_pAlt (by omega)
      · rfl
    have hp1 : cPReg q 1 q t = pAlt q t := cPReg_cap_q_eq_pAlt (by omega)
    have hp2 : cPReg q 1 q (t + 1) = pAlt q (t + 1) := cPReg_cap_q_eq_pAlt (by omega)
    dsimp only
    rw [hp0, hp1, hp2]

private theorem dpMonoSharp_cPReg_q_eq_pAlt {q d R nmh : ℕ} (hR2q : R ≤ 2 * q) :
    ∀ t, dpMonoSharp q d R nmh (cPReg q 1 q) t = dpMonoSharp q d R nmh (pAlt q) t
  | 0 => dpRawSharp_cPReg_q_eq_pAlt hR2q
  | t + 1 => by
    unfold dpMonoSharp
    rw [dpMonoSharp_cPReg_q_eq_pAlt hR2q t, dpRawSharp_cPReg_q_eq_pAlt hR2q]

private theorem gcCaseBSumAux_eq (q k b : ℕ) (f : ℕ → ℕ) :
    ∀ (rem j acc : ℕ), j + rem = k + 1 →
      cCaseBSumAux q k b rem j ((List.range rem).map f).reverse acc =
        acc + ∑ i ∈ Icc j k, (q + 1) * (2 *
          max (ellNested (q + 1) k b (q + 1) 0 0 (cPReg q 1 q) i) (f (k - i) - b))
  | 0, j, acc, hsum => by
    unfold cCaseBSumAux
    rw [Icc_eq_empty (by omega), sum_empty, Nat.add_zero]
  | rem + 1, j, acc, hsum => by
    rw [range_map_reverse_cons_gcs f rem]
    unfold cCaseBSumAux
    dsimp only
    simp only [gcForceNat_eq, gcNatMax_eq, gcEllGen_eq, ellThreeCap_same, gcPVal_false]
    have hkj : k - j = rem := by omega
    rw [gcCaseBSumAux_eq q k b f rem (j + 1) _ (by omega)]
    have hIcc : Icc j k = insert j (Icc (j + 1) k) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), hkj]
    omega

/-- **Soundness of `cCheckCaseBHighM` (Subcase B2b High-`m` Verifier):** -/
theorem cCheckCaseBHighM_sound {q : ℕ} (hq4 : 4 ≤ q) (hcert : cCheckCaseBHighM q = true) :
    let b := q / 2
    let k := b - 1
    ((q + 1) * k) * ((q + 1) * k - 1) <
      ∑ j ∈ Icc 1 k, (q + 1) * (2 *
        max (ellNested (q + 1) k b (q + 1) 0 0 (pAlt q) j)
            (dpMonoSharp q b b (b + 1) (pAlt q) (k - j) - b)) := by
  intro b k
  unfold cCheckCaseBHighM at hcert
  simp only [gcForceNat_eq, gcForceNatList_eq, gblt_eq_decide, decide_eq_true_eq] at hcert
  rw [gcDpMonoList_same_eq, gcCaseBSumAux_eq q k b _ k 1 0 (by omega), Nat.zero_add] at hcert
  have hb2q : b ≤ 2 * q := by dsimp only [b]; omega
  have hsum : ∑ i ∈ Icc 1 k, (q + 1) * (2 *
      max (ellNested (q + 1) k b (q + 1) 0 0 (cPReg q 1 q) i)
          (dpMonoSharp q b b (b + 1) (cPReg q 1 q) (k - i) - b)) =
    ∑ j ∈ Icc 1 k, (q + 1) * (2 *
      max (ellNested (q + 1) k b (q + 1) 0 0 (pAlt q) j)
          (dpMonoSharp q b b (b + 1) (pAlt q) (k - j) - b)) :=
    sum_congr rfl fun j _ => by
      rw [ellNested_cPReg_q_eq_pAlt hb2q, dpMonoSharp_cPReg_q_eq_pAlt hb2q]
  exact hsum ▸ hcert

/-- Packaged Case B2b high-`m` certificates for ALL even `12 ≤ q ≤ 24`. -/
theorem caseB_high_m_certs {q : ℕ} (hlo : 12 ≤ q) (hhi : q ≤ 24) (heven : q % 2 = 0) :
    let b := q / 2
    let k := b - 1
    ((q + 1) * k) * ((q + 1) * k - 1) <
      ∑ j ∈ Icc 1 k, (q + 1) * (2 *
        max (ellNested (q + 1) k b (q + 1) 0 0 (pAlt q) j)
            (dpMonoSharp q b b (b + 1) (pAlt q) (k - j) - b)) := by
  rcases (by omega : q = 12 ∨ q = 14 ∨ q = 16 ∨ q = 18 ∨ q = 20 ∨ q = 22 ∨ q = 24) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cCheckCaseBHighM_sound (by omega) (cCheckList_sound cert_caseB_high_m (by decide))
  · exact cCheckCaseBHighM_sound (by omega) (cCheckList_sound cert_caseB_high_m (by decide))
  · exact cCheckCaseBHighM_sound (by omega) (cCheckList_sound cert_caseB_high_m (by decide))
  · exact cCheckCaseBHighM_sound (by omega) (cCheckList_sound cert_caseB_high_m (by decide))
  · exact cCheckCaseBHighM_sound (by omega) (cCheckList_sound cert_caseB_high_m (by decide))
  · exact cCheckCaseBHighM_sound (by omega) (cCheckList_sound cert_caseB_high_m (by decide))
  · exact cCheckCaseBHighM_sound (by omega) (cCheckList_sound cert_caseB_high_m (by decide))

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.closed_layer_nested_twoCap_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_layer_nested_twoCap_pointwise

/-- info: 'LeanCH.Subdiagonal.order_gt_subdiag1_88_363' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.order_gt_subdiag1_88_363

/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag1_88_363' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag1_88_363
