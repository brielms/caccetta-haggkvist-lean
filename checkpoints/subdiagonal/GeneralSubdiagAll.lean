import checkpoints.subdiagonal.GeneralCertSoundness
import checkpoints.subdiagonal.GeneralSubdiagBridge
import checkpoints.subdiagonal.BiregularAllQ
import checkpoints.subdiagonal.RootStratifiedAllQ

/-!
# Unconditional General First-Subdiagonal Caccetta–Häggkvist Conjecture (`CHdegAt q (q + 1)`)
(`checkpoints/subdiagonal/GeneralSubdiagAll.lean`)

Closes the **general (non-bi-regular) first-subdiagonal Caccetta–Häggkvist conjecture**
`CHdegAt q (q + 1)` unconditionally for **ALL `q ≥ 1`** (zero `sorry`, zero `native_decide`,
axioms strictly `[propext, Classical.choice, Quot.sound]`):

- **`1 ≤ q ≤ 8`:** `BiregularAllQ.chdegAt_r_le_9_all` (`r = q + 1 ≤ 9`, via `degree_one_to_nine`).
- **`9 ≤ q ≤ 31, q ≠ 30` (Tier 2):** Simultaneous fan-budgeted strong induction for all roots
  (`shift = 0`, `bfs`) and all complete fans (`shift = 1`, `setLayer`), combining:
  - `GeneralCertSoundness.tier2_cert_sound` (`cert_tier2_9_13`..`cert_tier2_26_31`),
  - `GeneralSubdiagBridge.sum_layer_drop_D_sq_reduction` (`useP0` fast path) and
    `GeneralSubdiagBridge.sum_layer_shift1_to_shift0` (`shift = 1 ⇒ shift = 0` reduction),
  - All 13 standalone specials (`cert_dual_3line`, `i1Std_certs_q14/16/19`,
    `cert_w6d_q12/14/18_*`, `cert_i1_w6d_q16_i1..i6`),
  - Exact Case A / Case B (`B1`, `B2c`, `B2b` via `caseB_high_m_certs`, `B2a` via
    `even_shifted_of_fanCap_or_caseB2a`) on `W4_even` (`q ∈ {12..24}`),
  - Dispatch to `odd_tilted_of_fanCap_floor` (`odd 9..31`), `ballWalk_fan_potential_chdegAt`
    (`q = 10`), and `even_shifted_of_fanCap_or_caseB2a` (`even 12..28`).
- **`30 ≤ q ≤ 87, q ≠ 31` (Tier 1):** Pure `P_alt` (`BiregularAllQ.pAlt_all_ge_9`) +
  `layerFanCount` induction + `D(D + 1)` monotonicity reduction (`tier1_cert_sound`), dispatched
  to `odd_tilted_of_fanCap_floor` (`odd 33..87`), `even_shifted_of_fanCap_floor` (`even 30, 32, 34`),
  and `ballWalk_fan_potential_chdegAt` (`even 36..86`).
- **`88 ≤ q ≤ 363` (Tier 0A / Tier 0B):** `GeneralCertSoundness.chdegAt_subdiag1_88_363`.
- **`364 ≤ q`:** `RootStratifiedAllQ.chdegAt_subdiag1_ge_364`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results
open LeanCH.Subdiagonal.GeneralCerts

/-! ### 1. Pure Congruence, Truncation, Layer & Fan-Cap Helpers -/

private theorem cForceNat_eq_gsa {α : Type} (x : ℕ) (f : ℕ → α) : cForceNat x f = f x := by
  cases x <;> rfl

private theorem ble_eq_dec (a b : ℕ) : a.ble b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hb : a.ble b with
    | false => rfl
    | true => exact (h (Nat.ble_eq.mp hb)).elim

private theorem beq_eq_dec : ∀ (a b : ℕ), a.beq b = decide (a = b)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => by
    change a.beq b = decide (a + 1 = b + 1)
    rw [beq_eq_dec a b]
    by_cases h : a = b <;> simp [h]

private theorem billNested_zero_le_billSubdiag (q r loss nCard d : ℕ) :
    billNested q r loss nCard 0 d ≤ billSubdiag q r loss nCard d := by
  unfold billNested billSubdiag
  dsimp only
  rw [Nat.zero_max, Nat.sub_zero]
  have hp := peelSharp_le_peelCap q nCard (max 1 (nCard + d - r))
  split_ifs <;> omega

/-- Truncates a fast floor `P_fast` at depth `lim` by falling back to `max (P_fast lim) (P_slow s)`
for `s > lim`, preserving monotonicity and pointwise puncture validity up to any depth while
matching `P_fast` identically on `s ≤ lim`. -/
def truncP (P_fast P_slow : ℕ → ℕ) (lim s : ℕ) : ℕ :=
  if s ≤ lim then P_fast s else max (P_fast lim) (P_slow s)

private theorem truncP_eq_of_le (P_fast P_slow : ℕ → ℕ) {lim s : ℕ} (hs : s ≤ lim) :
    truncP P_fast P_slow lim s = P_fast s := by
  unfold truncP; rw [ite_eq_left hs]

private theorem truncP_mono {P_fast P_slow : ℕ → ℕ} (lim : ℕ)
    (hf : ∀ s, P_fast s ≤ P_fast (s + 1)) (hs : ∀ s, P_slow s ≤ P_slow (s + 1)) :
    ∀ s, truncP P_fast P_slow lim s ≤ truncP P_fast P_slow lim (s + 1) := by
  intro s
  unfold truncP
  by_cases h1 : s + 1 ≤ lim
  · rw [ite_eq_left (by omega : s ≤ lim), ite_eq_left h1]; exact hf s
  · by_cases h0 : s ≤ lim
    · have hseq : s = lim := by omega
      rw [ite_eq_left h0, ite_eq_right h1, hseq]; exact le_max_left _ _
    · rw [ite_eq_right h0, ite_eq_right h1]
      exact max_le_max le_rfl (hs s)

private theorem truncP_le_puncture {D : CH.Digraph} {V : Finset ℕ} {z lim k : ℕ}
    {P_fast P_slow : ℕ → ℕ}
    (hf : ∀ s, s ≤ lim → s ≤ k + 1 → P_fast s ≤ (puncture D V z s).card)
    (hs : ∀ s, s ≤ k + 1 → P_slow s ≤ (puncture D V z s).card) :
    ∀ s, s ≤ k + 1 → truncP P_fast P_slow lim s ≤ (puncture D V z s).card := by
  intro s hsk
  unfold truncP
  by_cases hle : s ≤ lim
  · rw [ite_eq_left hle]; exact hf s hle hsk
  · rw [ite_eq_right hle]
    have h1 : P_fast lim ≤ (puncture D V z s).card :=
      (hf lim le_rfl (by omega)).trans (card_le_card (puncture_mono (by omega)))
    exact max_le h1 (hs s hsk)

private theorem ellNested_congr {r k R nCard hW loss j : ℕ} {P₁ P₂ : ℕ → ℕ}
    (heq : ∀ s ≤ k - j + 2, P₁ s = P₂ s) :
    ellNested r k R nCard hW loss P₁ j = ellNested r k R nCard hW loss P₂ j := by
  unfold ellNested ellTrue
  dsimp only
  by_cases hRt : R ≤ k - j
  · rw [ite_eq_left hRt, ite_eq_left hRt]; exact heq R (by omega)
  · rw [ite_eq_right hRt, ite_eq_right hRt]
    rw [heq (k - j) (by omega), heq (k - j + 1) (by omega), heq (k - j + 2) le_rfl]

private theorem dpRawSharp_congr {q d R nmh t : ℕ} {P₁ P₂ : ℕ → ℕ}
    (heq : ∀ s ≤ t + 1, P₁ s = P₂ s) :
    dpRawSharp q d R nmh P₁ t = dpRawSharp q d R nmh P₂ t := by
  unfold dpRawSharp
  by_cases hRt : R ≤ t
  · rw [ite_eq_left hRt, ite_eq_left hRt]; exact heq R (by omega)
  · rw [ite_eq_right hRt, ite_eq_right hRt]
    have h0 : P₁ t = P₂ t := heq t (by omega)
    have h1 : P₁ (t + 1) = P₂ (t + 1) := heq (t + 1) le_rfl
    have hm : (if 1 ≤ t then P₁ (t - 1) else 0) = (if 1 ≤ t then P₂ (t - 1) else 0) := by
      split_ifs <;> [exact heq (t - 1) (by omega); rfl]
    dsimp only; rw [hm, h0, h1]

private theorem dpMonoSharp_congr {q d R nmh : ℕ} {P₁ P₂ : ℕ → ℕ} :
    ∀ {t : ℕ}, (∀ s ≤ t + 1, P₁ s = P₂ s) →
      dpMonoSharp q d R nmh P₁ t = dpMonoSharp q d R nmh P₂ t
  | 0, heq => dpRawSharp_congr heq
  | t + 1, heq => by
    unfold dpMonoSharp
    rw [dpMonoSharp_congr (fun s hs => heq s (by omega)), dpRawSharp_congr heq]

private theorem foldl_congr_gsa {α β : Type*} {f g : β → α → β} :
    ∀ (l : List α) (acc : β), (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldl f acc = l.foldl g acc
  | [], _, _ => rfl
  | a :: rest, acc, hfg => by
    simp only [List.foldl_cons]
    rw [hfg a (List.mem_cons_self ..) acc]
    exact foldl_congr_gsa rest _ (fun x hx b => hfg x (List.mem_cons_of_mem a hx) b)

private theorem gNested_congr {q r k b nCard hW loss j : ℕ} {P₁ P₂ : ℕ → ℕ} {ds : List ℕ}
    (heq : ∀ s ≤ k - j + 2, P₁ s = P₂ s) :
    gNested q r k b nCard hW loss P₁ ds j = gNested q r k b nCard hW loss P₂ ds j := by
  have hdel : ∀ R, deltaMaxNested q r k R nCard hW loss P₁ ds j =
      deltaMaxNested q r k R nCard hW loss P₂ ds j := fun R =>
    foldl_congr_gsa ds 0 fun d _ acc => by
      unfold deltaNested; dsimp only; rw [dpMonoSharp_congr (fun s hs => heq s (by omega))]
  unfold gNested
  rw [ellNested_congr heq, ellNested_congr heq, hdel (q - b), hdel b]

private theorem gSink_congr {q r k b nCard hW loss j : ℕ} {P₁ P₂ : ℕ → ℕ} {ds : List ℕ}
    (heq : ∀ s ≤ k - j + 2, P₁ s = P₂ s) :
    gSink q r k b nCard hW loss P₁ ds j = gSink q r k b nCard hW loss P₂ ds j := by
  have hdel : ∀ R, deltaMaxSink q r k R nCard hW loss P₁ ds j =
      deltaMaxSink q r k R nCard hW loss P₂ ds j := fun R =>
    foldl_congr_gsa ds 0 fun d _ acc => by
      unfold deltaSink; dsimp only; rw [dpMonoSharp_congr (fun s hs => heq s (by omega))]
  unfold gSink
  rw [ellNested_congr heq, ellNested_congr heq, hdel (q - b), hdel b]

private theorem gNoSink_congr {q k b hW loss j : ℕ} {P₁ P₂ : ℕ → ℕ} {ds : List ℕ}
    (heq : ∀ s ≤ k - j + 2, P₁ s = P₂ s) :
    gNoSink q k b hW loss P₁ ds j = gNoSink q k b hW loss P₂ ds j := by
  have hdel : ∀ R, deltaMaxNoSink q k R hW loss P₁ ds j =
      deltaMaxNoSink q k R hW loss P₂ ds j := fun R =>
    foldl_congr_gsa ds 0 fun d _ acc => by
      unfold deltaNoSink deltaNested; dsimp only
      rw [dpMonoSharp_congr (fun s hs => heq s (by omega)),
        dpMonoSharp_congr (fun s hs => heq s (by omega))]
  unfold gNoSink
  rw [ellNested_congr heq, ellNested_congr heq, hdel (q - b), hdel b]

private theorem gChordW6_congr {q k b hW loss degU : ℕ} {P₁ P₂ : ℕ → ℕ} {ds : List ℕ}
    (heq : ∀ s ≤ 2, P₁ s = P₂ s) :
    gChordW6 q k b hW loss degU P₁ ds = gChordW6 q k b hW loss degU P₂ ds := by
  unfold gChordW6
  have heq' : ∀ s ≤ k - k + 2, P₁ s = P₂ s := fun s hs => heq s (by omega)
  rw [ellNested_congr heq', ellNested_congr heq']

private theorem sNoSinkStd_congr {q b loss hW : ℕ} {P₁ P₂ : ℕ → ℕ} {ds : List ℕ}
    (heq2 : P₁ 2 = P₂ 2) :
    sNoSinkStd q b loss hW P₁ ds = sNoSinkStd q b loss hW P₂ ds := by
  have hr : ∀ R, sReachNoSinkStd q loss hW R P₁ ds = sReachNoSinkStd q loss hW R P₂ ds := fun R =>
    foldl_congr_gsa ds 0 fun d _ acc => by
      unfold sStepNoSinkStd sStepFullCollar; rw [heq2]
  unfold sNoSinkStd; rw [hr (q - b), hr b]

private theorem sNoSinkB1_congr {q b loss hW : ℕ} {P₁ P₂ : ℕ → ℕ} {ds : List ℕ}
    (heq : ∀ s ≤ 2, P₁ s = P₂ s) :
    sNoSinkB1 q b loss hW P₁ ds = sNoSinkB1 q b loss hW P₂ ds := by
  have hrStd : ∀ R, sReachNoSinkStd q loss hW R P₁ ds = sReachNoSinkStd q loss hW R P₂ ds := fun R =>
    foldl_congr_gsa ds 0 fun d _ acc => by
      unfold sStepNoSinkStd sStepFullCollar; rw [heq 2 le_rfl]
  have hrB1 : ∀ R, sReachNoSinkB1 q loss hW R P₁ ds = sReachNoSinkB1 q loss hW R P₂ ds := fun R =>
    foldl_congr_gsa ds 0 fun d _ acc => by
      unfold sStepNoSinkB1; dsimp only
      rw [dpMonoSharp_congr heq, dpMonoSharp_congr heq]
  unfold sNoSinkB1; rw [hrStd (q - b), hrStd b, hrB1 (q - b), hrB1 b]

private theorem sNoSinkB2b_congr {q b loss hW : ℕ} {P₁ P₂ : ℕ → ℕ} {ds : List ℕ}
    (heq2 : P₁ 2 = P₂ 2) :
    sNoSinkB2b q b loss hW P₁ ds = sNoSinkB2b q b loss hW P₂ ds := by
  have hrStd : ∀ R, sReachNoSinkStd q loss hW R P₁ ds = sReachNoSinkStd q loss hW R P₂ ds := fun R =>
    foldl_congr_gsa ds 0 fun d _ acc => by
      unfold sStepNoSinkStd sStepFullCollar; rw [heq2]
  have hrB2b : ∀ R, sReachNoSinkB2b q loss hW R P₁ ds = sReachNoSinkB2b q loss hW R P₂ ds := fun R =>
    foldl_congr_gsa ds 0 fun d _ acc => by
      unfold sStepNoSinkB2b; rw [heq2]
  unfold sNoSinkB2b; rw [hrStd (q - b), hrStd b, hrB2b (q - b), hrB2b b]

private theorem w6dBranchVal_congr {q k b hW loss brIdx uSum : ℕ} {P₁ P₂ : ℕ → ℕ} {ds : List ℕ}
    (heq : ∀ s ≤ 2, P₁ s = P₂ s) :
    w6dBranchVal q k b hW loss brIdx P₁ ds uSum = w6dBranchVal q k b hW loss brIdx P₂ ds uSum := by
  unfold w6dBranchVal
  have heq' : ∀ s ≤ k - k + 2, P₁ s = P₂ s := fun s hs => heq s (by omega)
  rw [gNoSink_congr heq', gChordW6_congr heq, gChordW6_congr heq,
    sNoSinkStd_congr (heq 2 le_rfl), sNoSinkB1_congr heq, sNoSinkB2b_congr (heq 2 le_rfl)]

private theorem w6dBranchVal_eq_add (q k b hW loss brIdx : ℕ) (P0 : ℕ → ℕ) (ds : List ℕ) (uSum : ℕ) :
    w6dBranchVal q k b hW loss brIdx P0 ds uSum =
      uSum + w6dBranchVal q k b hW loss brIdx P0 ds 0 := by
  unfold w6dBranchVal
  dsimp only
  split_ifs <;> omega

private def allIccLe (f g : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, j => (f j).ble (g j) && allIccLe f g rem (j + 1)

private theorem allIccLe_sound {f g : ℕ → ℕ} :
    ∀ {rem j : ℕ}, allIccLe f g rem j = true → ∀ i, j ≤ i → i < j + rem → f i ≤ g i
  | 0, _, _, _, hi1, hi2 => by omega
  | rem + 1, j, h, i, hi1, hi2 => by
    unfold allIccLe at h
    simp only [Bool.and_eq_true, ble_eq_dec, decide_eq_true_eq] at h
    by_cases heq : i = j
    · subst heq; exact h.1
    · exact allIccLe_sound h.2 i (by omega) (by omega)

private theorem cPReg_le_cPFan {q : ℕ} (hq6 : 6 ≤ q) (strat cap1 cap2 s : ℕ) :
    cPReg q strat cap1 s ≤ cPFan q strat cap2 s := by
  cases s with
  | zero => simp [cPReg_zero, cPFan_zero]
  | succ s' =>
    unfold cPReg cPFan cPAlt
    simp only [beq_eq_dec, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold cNatMax cNatMin
    simp only [cForceNat_eq_gsa, ble_eq_dec, decide_eq_true_eq]
    have ha := cAVal_le_one q strat (s' + 1)
    by_cases hs1 : s' = 0
    · subst hs1
      have ha1 : cAVal q strat 1 = 0 := by
        unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      rw [ha1]; split_ifs <;> omega
    · by_cases hs2 : s' = 1
      · subst hs2
        have ha2 : cAVal q strat 2 = 0 := by
          unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
        rw [ha2]; split_ifs <;> omega
      · split_ifs <;> omega

private theorem cPReg_le_two_eq {q ck s : ℕ} (hq6 : 6 ≤ q) (hs : s ≤ 2) :
    cPReg q 2 ck s =
      if s = 0 then 0 else if s = 1 then q + 1 else if ck = 0 then 2 * (q + 1) else 2 * (q + 1) - 1 := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · rfl
  · unfold cPReg cPAlt cAVal cNatMax cNatMin
    simp only [cForceNat_eq_gsa, beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
    split_ifs <;> omega
  · unfold cPReg cPAlt cAVal cNatMax cNatMin
    simp only [cForceNat_eq_gsa, beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
    split_ifs <;> omega

private theorem cPReg_eq_pAlt_le_two_of_ck1 {q s : ℕ} (hq6 : 6 ≤ q) (hs : s ≤ 2) :
    cPReg q 2 1 s = pAlt q s := by
  rw [cPReg_le_two_eq hq6 hs]
  unfold pAlt
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> simp [Nat.mul_comm]

/-- Every layer `L j` (`1 ≤ j ≤ k + 2`) is nonempty whenever `(L 1).Nonempty` and the prefix
`S(j - 1)` has size `≤ q * q` (otherwise `S(j - 1)` is out-closed, contradicting `outClosed_card_gt_q_sq`). -/
private theorem layer_nonempty_of_small_biUnion {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k j : ℕ}
    (free : QFree D V q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (hL1ne : (L 1).Nonempty)
    (hj1 : 1 ≤ j) (hjk : j ≤ k + 2)
    (hsmall : ((Icc 1 (j - 1)).biUnion L).card ≤ q * q) :
    (L j).Nonempty := by
  by_cases hj_eq : j = 1
  · exact hj_eq ▸ hL1ne
  · by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    let S := (Icc 1 (j - 1)).biUnion L
    have hSV : S ⊆ V := fun v hv => by
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
    have hSne : S.Nonempty := by
      obtain ⟨u, hu⟩ := hL1ne
      exact ⟨u, mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, hu⟩⟩
    have hSclosed : ∀ v ∈ S, outN D V v ⊆ S := fun v hv y hy => by
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
      obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i hi1 (by omega) v hvi hy)
      obtain ⟨ha1, hai⟩ := mem_Icc.mp ha
      by_cases haj : a ≤ j - 1
      · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, haj⟩, hya⟩
      · have haeq : a = j := by omega
        rw [haeq, hE] at hya
        exact absurd hya (notMem_empty y)
    have hgt := outClosed_card_gt_q_sq free hSV hSne hSclosed (fun v hv => by have := deg v (hSV hv); omega)
    dsimp only [S] at hgt
    omega

private theorem hsafe_or_of_le_q_add_one_add_e {q N e lb : ℕ}
    (hq2 : 2 ≤ q) (hN : N ≤ q + 1 + e) :
    (N - 1) / q ≤ e + lb ∨ (e + lb = 0 ∧ N = q + 1) := by
  by_cases he0 : e = 0
  · subst he0
    by_cases hNq : N ≤ q
    · left; have : (N - 1) / q = 0 := Nat.div_eq_of_lt (by omega); omega
    · have hNeq : N = q + 1 := by omega
      by_cases hlb0 : lb = 0
      · right; exact ⟨by omega, hNeq⟩
      · left; rw [hNeq, Nat.add_sub_cancel, Nat.div_self (by omega)]; omega
  · left
    have hlt : N - 1 < q * (e + 1) := by
      have h1 : q * 1 ≤ q * e := Nat.mul_le_mul_left q (by omega)
      have h2 : e < q * e := by
        have : 2 * e ≤ q * e := Nat.mul_le_mul_right e hq2
        omega
      have h3 : q * (e + 1) = q * e + q := by ring
      omega
    have hdiv : (N - 1) / q < e + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hlt)
    omega

private theorem layerFanCount_mono {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    {L : ℕ → Finset ℕ} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    layerFanCount D V q L s₁ ≤ layerFanCount D V q L s₂ := by
  classical
  unfold layerFanCount
  refine card_le_card (filter_subset_filter _ ?_)
  intro i hi
  exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩

private theorem layerFanCount_le_half_shift {D : CH.Digraph} {V : Finset ℕ} {q shift : ℕ}
    {L : ℕ → Finset ℕ} (hshift : shift ≤ 1)
    (hno1 : shift = 1 → ¬ IsCompleteFan D V q (L 1) (L 2)) :
    ∀ s, layerFanCount D V q L s ≤ (s - shift) / 2 := by
  by_cases hs0 : shift = 0
  · subst hs0; intro s; simpa only [Nat.sub_zero] using layerFanCount_le_half D V q L s
  · have hs1 : shift = 1 := by omega
    subst hs1
    have hnot1 := hno1 rfl
    intro s
    induction s using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => rw [layerFanCount_zero]
      | 1 => rw [layerFanCount_one]
      | 2 =>
        rw [layerFanCount_succ_of_not_fan D V q L (s := 1) le_rfl hnot1, layerFanCount_one]
      | m + 3 =>
        by_cases hf : IsCompleteFan D V q (L (m + 2)) (L (m + 3))
        · have hnot_prev : ¬ IsCompleteFan D V q (L (m + 1)) (L (m + 2)) := fun hfp => by
            have h1 := hfp.2.2.2.2.1
            have h2 := hf.2.2.2.1
            omega
          rw [layerFanCount_succ_of_fan D V q L (s := m + 2) (by omega) hf,
            layerFanCount_succ_of_not_fan D V q L (s := m + 1) (by omega) hnot_prev]
          have hprev := ih (m + 1) (by omega)
          omega
        · rw [layerFanCount_succ_of_not_fan D V q L (s := m + 2) (by omega) hf]
          have hprev := ih (m + 2) (by omega)
          omega

private theorem layerFanCount_le_fanCap {D : CH.Digraph} {V : Finset ℕ} {q shift bCap s : ℕ}
    {L : ℕ → Finset ℕ}
    (hshift : shift ≤ 1)
    (hno1 : shift = 1 → ¬ IsCompleteFan D V q (L 1) (L 2))
    (hdisj : ∀ i j, 1 ≤ i → i ≤ min s bCap → 1 ≤ j → j ≤ min s bCap → i ≠ j → Disjoint (L i) (L j)) :
    layerFanCount D V q L (min s bCap) ≤ fanCap D V q shift bCap L s := by
  classical
  unfold fanCap
  refine le_min ?_ ?_
  · let F := (Icc 1 (min s bCap - 1)).filter (fun i => IsCompleteFan D V q (L i) (L (i + 1)))
    have hFsub : F.image L ⊆ completeFanBasesIn D V q ((Icc 1 (min s bCap - 1)).biUnion L) := by
      intro N₀ hN₀
      obtain ⟨i, hiF, rfl⟩ := mem_image.mp hN₀
      obtain ⟨hiI, hfi⟩ := mem_filter.mp hiF
      exact mem_completeFanBasesIn.mpr ⟨subset_biUnion_of_mem L hiI, L (i + 1), hfi⟩
    have hFinj : Set.InjOn L (F : Set ℕ) := by
      intro i hi j hj heq
      by_contra hne
      obtain ⟨hiI, hfi⟩ := mem_filter.mp hi
      obtain ⟨hjI, _⟩ := mem_filter.mp hj
      have hd := hdisj i j (mem_Icc.mp hiI).1 (by have := (mem_Icc.mp hiI).2; omega)
        (mem_Icc.mp hjI).1 (by have := (mem_Icc.mp hjI).2; omega) hne
      obtain ⟨u, hu⟩ := card_pos.mp (by rw [hfi.2.2.2.1]; omega : 0 < (L i).card)
      exact disjoint_left.mp hd hu (heq ▸ hu)
    have hc := card_le_card hFsub
    rw [card_image_of_injOn hFinj] at hc
    exact hc
  · have h1 := layerFanCount_le_half_shift hshift hno1 (min s bCap)
    omega

/-- Strategy-1 (`even_std`, `a = 0`, `bCap = q / 2`) ball-walk closure via
`BallWalkAllQ.ballWalk_fan_potential_chdegAt` (closes even `q = 10` and even `36..86`!). -/
private theorem even_std_of_fanCap_floor {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq6 : 6 ≤ q) (heven : q % 2 = 0)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hbfs : ∀ v ∈ V,
      (q + 1) * (q / 2) - fanCap D V q 0 (q / 2) (bfs D V v) (q / 2) ≤ (puncture D V v (q / 2)).card)
    (hset : ∀ N₀ T₀, IsCompleteFan D V q N₀ T₀ →
      (q + 1) * (q / 2) - 1 - fanCap D V q 1 (q / 2) (setLayer D V T₀) (q / 2) ≤
        (setBall D V T₀ (q / 2 - 1)).card) :
    q * (q + 1) < V.card := by
  have hppos : ∀ v ∈ V, 0 < (puncture D V v (q / 2)).card := by
    intro v hv
    have h1 : q + 1 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v (q / 2)).card :=
      card_le_card (puncture_mono (by omega))
    omega
  have hhalf : q - q / 2 = q / 2 := by omega
  refine ballWalk_fan_potential_chdegAt (D := D) (V := V) (fanN := fanN D V q) (q := q)
    (by omega) ne free hppos ?_ ?_
  · intro v hv _
    set c := fanCap D V q 0 (q / 2) (bfs D V v) (q / 2)
    have hc_le : c ≤ (q - q / 2) / 2 := by
      have h1 : c ≤ (q / 2 - 0) / 2 := fanCap_le_half
      omega
    have hle_cf : c ≤ completeFansIn D V q (puncture D V v (q / 2)) := by
      have h1 : c ≤ completeFansIn D V q ((Icc 1 (min (q / 2) (q / 2) - 1)).biUnion (bfs D V v)) :=
        fanCap_le_completeFansIn
      have hsub : (Icc 1 (min (q / 2) (q / 2) - 1)).biUnion (bfs D V v) ⊆ puncture D V v (q / 2) :=
        puncture_mono (by omega)
      exact h1.trans (card_le_card (completeFanBasesIn_mono hsub))
    have hcap : (q + 1) * c ≤ (puncture D V v (q / 2) ∩ fanN D V q).card :=
      (Nat.mul_le_mul_left (q + 1) hle_cf).trans (fanBudget_counting (by omega) free reg)
    have hfl := hbfs v hv
    rw [hhalf]
    exact ⟨c, by omega, hcap, hfl, hfl⟩
  · intro w _ hwf
    obtain ⟨_, N₀, T₀, hfan, hwN⟩ := mem_fanN.mp hwf
    set c := fanCap D V q 1 (q / 2) (setLayer D V T₀) (q / 2)
    have hc_le : c ≤ (q - q / 2) / 2 := by
      have h1 : c ≤ (q / 2 - 1) / 2 := fanCap_le_half
      omega
    have hle_cf : c ≤ completeFansIn D V q (setBall D V T₀ (q / 2 - 1)) := by
      have h1 : c ≤ completeFansIn D V q ((Icc 1 (min (q / 2) (q / 2) - 1)).biUnion (setLayer D V T₀)) :=
        fanCap_le_completeFansIn
      have hsub : (Icc 1 (min (q / 2) (q / 2) - 1)).biUnion (setLayer D V T₀) ⊆ setBall D V T₀ (q / 2 - 1) := by
        rw [min_self, biUnion_setLayer D V T₀ (q / 2 - 1) (by omega)]
        exact setBall_mono D V T₀ (by omega)
      exact h1.trans (card_le_card (completeFanBasesIn_mono hsub))
    have hlow := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := q / 2) (by omega) (by omega)
    have hcap : q / 2 + (q + 1) * c ≤ (puncture D V w (q / 2) ∩ fanN D V q).card :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left (q + 1) hle_cf) (q / 2)).trans hlow.2.2.2
    have hcq : c ≤ q := by omega
    have hmbig : 1 + c ≤ (q + 1) * (q / 2) := by
      have hb3 : 3 ≤ q / 2 := by omega
      nlinarith only [hb3, hcq]
    have hfl := hset N₀ T₀ hfan
    have hpw : (q + 1) * (q / 2) + (q / 2 - 1) - c ≤ (puncture D V w (q / 2)).card := by
      have := hlow.2.2.1; omega
    rw [hhalf]
    exact ⟨c, by omega, hcap, hpw, hpw⟩

/-- Whenever `dcF = 0` (`fanCap(k + 1) = fanCap(k)`) and `dc2F = 0` (`fanCap(k + 2) = fanCap(k + 1)`),
`((k + 2 - shift) / 2) = ((k - shift) / 2) + 1 ≥ ck + 1` forces exact equality of `completeFansIn`
at `S(k - 1)`, `S(k)`, and `S(min (k + 2) bCap - 1)`! -/
private theorem dcF0_dc2F0_completeFansIn_eq {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift bCap k : ℕ}
    (hk1 : 1 ≤ k) (hshift : shift ≤ 1) (hkb : k + 1 ≤ bCap)
    (hdc1 : fanCap D V q shift bCap L (k + 1) = fanCap D V q shift bCap L k)
    (hdc2 : fanCap D V q shift bCap L (k + 2) = fanCap D V q shift bCap L (k + 1)) :
    let ck := fanCap D V q shift bCap L k
    completeFansIn D V q ((Icc 1 (min (k + 2) bCap - 1)).biUnion L) = ck ∧
    completeFansIn D V q ((Icc 1 k).biUnion L) = ck ∧
    completeFansIn D V q ((Icc 1 (k - 1)).biUnion L) = ck := by
  dsimp only
  set ck := fanCap D V q shift bCap L k
  have hck_half : ck ≤ (k - shift) / 2 := fanCap_le_half
  have hhalf2 : ck + 1 ≤ (k + 2 - shift) / 2 := by omega
  have hck2_eq : min (completeFansIn D V q ((Icc 1 (min (k + 2) bCap - 1)).biUnion L))
      ((k + 2 - shift) / 2) = ck := by
    have : fanCap D V q shift bCap L (k + 2) = ck := hdc2.trans hdc1
    exact this
  have hcf2 : completeFansIn D V q ((Icc 1 (min (k + 2) bCap - 1)).biUnion L) = ck := by omega
  have hsub_1 : (Icc 1 (k - 1)).biUnion L ⊆ (Icc 1 k).biUnion L := fun x hx => by
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩, hxj⟩
  have hsub_2 : (Icc 1 k).biUnion L ⊆ (Icc 1 (min (k + 2) bCap - 1)).biUnion L := fun x hx => by
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩, hxj⟩
  have hm1 : completeFansIn D V q ((Icc 1 (k - 1)).biUnion L) ≤ completeFansIn D V q ((Icc 1 k).biUnion L) :=
    card_le_card (completeFanBasesIn_mono hsub_1)
  have hm2 : completeFansIn D V q ((Icc 1 k).biUnion L) ≤
      completeFansIn D V q ((Icc 1 (min (k + 2) bCap - 1)).biUnion L) :=
    card_le_card (completeFanBasesIn_mono hsub_2)
  have hlo : ck ≤ completeFansIn D V q ((Icc 1 (k - 1)).biUnion L) := by
    have h1 : ck ≤ completeFansIn D V q ((Icc 1 (min k bCap - 1)).biUnion L) := fanCap_le_completeFansIn
    have hmin : min k bCap - 1 = k - 1 := by omega
    rwa [hmin] at h1
  exact ⟨hcf2, by omega, by omega⟩

/-- Exact `i₁`-split prefix floor for `completeFansIn(S(k - 1)) = 1`: `(q + 1) * j` up to `i₁`,
and `(q + 1) * j - 1` for `j > i₁`. -/
private def pI1 (q i₁ j : ℕ) : ℕ :=
  if j = 0 then 0 else if j ≤ i₁ then (q + 1) * j else (q + 1) * j - 1

private theorem pI1_zero (q i₁ : ℕ) : pI1 q i₁ 0 = 0 := rfl

private theorem pI1_one_ge {q i₁ : ℕ} (hi₁ : 1 ≤ i₁) : 1 ≤ pI1 q i₁ 1 := by
  unfold pI1; rw [ite_eq_right (by omega), ite_eq_left hi₁]; omega

private theorem pI1_mono {q i₁ : ℕ} (j : ℕ) (hj1 : 1 ≤ j) : pI1 q i₁ j ≤ pI1 q i₁ (j + 1) := by
  unfold pI1
  rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j + 1 ≠ 0)]
  have hmul : (q + 1) * (j + 1) = (q + 1) * j + (q + 1) := by ring
  split_ifs <;> omega

private theorem pI1_k {q i₁ k : ℕ} (hi₁_lt : i₁ < k) : pI1 q i₁ k = (q + 1) * k - 1 := by
  unfold pI1; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem pI1_diff {q i₁ j : ℕ} (hi₁ : 1 ≤ i₁) (hj1 : 1 ≤ j) :
    pI1 q i₁ j - pI1 q i₁ (j - 1) = if j = i₁ + 1 then q else q + 1 := by
  unfold pI1
  have hmul : (q + 1) * j = (q + 1) * (j - 1) + (q + 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left hi₁, Nat.sub_self, ite_eq_left rfl,
      ite_eq_right (by omega : ¬ (1 : ℕ) = i₁ + 1)]
    omega
  · rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j - 1 ≠ 0)]
    have hpos : 1 ≤ (q + 1) * (j - 1) := Nat.mul_pos (by omega) (by omega)
    split_ifs <;> omega

/-- Unified `shift = 0` / `shift = 1` contradiction helper: given `P₀` (`P₀ 0 = 0`, `1 ≤ P₀ 1`,
monotone on `1..k`), `P_sh j = if j = 0 then 0 else P₀ j - shift`, `U.card = P_sh k + x`,
`W = U.card + hW`, antitone `y`, `y 1 ≤ 2 * (W - 1)`, and a sum upper bound at `W`, contradicts
any strict certificate lower bound at `P₀ k + x + hW`! -/
private theorem shift01_sum_contra {k shift hW x extra : ℕ} {P₀ y : ℕ → ℕ}
    (hk1 : 1 ≤ k) (hshift : shift ≤ 1)
    (hP0 : P₀ 0 = 0) (hP1 : 1 ≤ P₀ 1)
    (hPmono : ∀ j, 1 ≤ j → j < k → P₀ j ≤ P₀ (j + 1))
    {W : ℕ} (hW1 : 1 ≤ W)
    (hWeq : W + shift = P₀ k + x + hW)
    (hy1 : y 1 ≤ 2 * (W - 1))
    (hupper : (∑ j ∈ Icc 1 k,
        ((if j = 0 then 0 else P₀ j - shift) - (if j - 1 = 0 then 0 else P₀ (j - 1) - shift)) * y j) +
        x * y k + extra ≤ W * (W - 1))
    (hcert : (P₀ k + x + hW) * (P₀ k + x + hW - 1) <
      (∑ j ∈ Icc 1 k, (P₀ j - P₀ (j - 1)) * y j) + x * y k + extra) :
    False := by
  rcases (by omega : shift = 0 ∨ shift = 1) with rfl | rfl
  · have hWeq0 : W = P₀ k + x + hW := by omega
    have hsum_eq : ∑ j ∈ Icc 1 k,
        ((if j = 0 then 0 else P₀ j - 0) - (if j - 1 = 0 then 0 else P₀ (j - 1) - 0)) * y j =
        ∑ j ∈ Icc 1 k, (P₀ j - P₀ (j - 1)) * y j := by
      refine sum_congr rfl fun j hj => ?_
      have hj1 := (mem_Icc.mp hj).1
      by_cases h1 : j = 1
      · subst h1; simp [hP0]
      · rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j - 1 ≠ 0),
          Nat.sub_zero, Nat.sub_zero]
    rw [hsum_eq, hWeq0] at hupper
    omega
  · have hlift := sum_layer_shift1_to_shift0 hk1 hW1 hP0 hP1 hPmono hy1 hupper
    have hW0 : W + 1 = P₀ k + x + hW := hWeq
    have hW0m : W = P₀ k + x + hW - 1 := by omega
    rw [hW0, hW0m] at hlift
    omega

/-! ### 2. Tier 1 Engine (`30 ≤ q ≤ 87, q ≠ 31`) -/

set_option maxHeartbeats 800000 in
/-- Strong-induction floor for Tier 1 (`30 ≤ q ≤ 87, q ≠ 31`) using pure `P_alt` + `layerFanCount`
+ `D(D + 1)` monotonicity reduction (`tier1_cert_sound`). -/
private theorem tier1_layer_floor {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift : ℕ}
    (hlo : 30 ≤ q) (hhi : q ≤ 87) (hne31 : q ≠ 31)
    (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ cTier1KMax q + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ cTier1KMax q + 2 → 1 ≤ j → j ≤ cTier1KMax q + 2 → i ≠ j →
      Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ cTier1KMax q + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1 : q + 1 - shift ≤ (L 1).card)
    (hL12 : 2 * (q + 1) - shift - layerFanCount D V q L 2 ≤ ((Icc 1 2).biUnion L).card) :
    let strat := cTier1Strat q
    let bCap := if strat = 0 then q / 2 + 1 else q / 2
    ∀ s, 1 ≤ s → s ≤ cTier1KMax q + 2 →
      (q + 1) * s - shift - layerFanCount D V q L (min s bCap) - cAVal q strat s ≤
        ((Icc 1 s).biUnion L).card := by
  classical
  dsimp only
  set strat := cTier1Strat q
  set kMax := cTier1KMax q
  set bCap := if strat = 0 then q / 2 + 1 else q / 2
  have hstrat_def : strat = if q % 2 = 1 then 0 else if 36 ≤ q then 1 else 2 := by
    dsimp only [strat]; unfold cTier1Strat; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
  have hkMax_def : kMax = if q % 2 = 0 ∧ 36 ≤ q then q / 2 - 2 else q / 2 - 1 := by
    dsimp only [kMax]; unfold cTier1KMax
    simp only [beq_eq_dec, ble_eq_dec, Bool.and_eq_true, decide_eq_true_eq]
  have hkMax_le : kMax ≤ q / 2 - 1 := by split_ifs at hkMax_def <;> omega
  have hbCap_ge : 2 ≤ bCap := by dsimp only [bCap]; split_ifs at hstrat_def ⊢ <;> omega
  have hkm1 : kMax + 1 ≤ bCap := by dsimp only [bCap]; split_ifs at hstrat_def hkMax_def ⊢ <;> omega
  have hkm_half : kMax + 2 ≤ q - q / 2 + 1 := by omega
  have hdeg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  have hpAlt_low : ∀ v ∈ V, ∀ s, s ≤ q - q / 2 → pAlt q s ≤ (puncture D V v s).card :=
    fun v hv s hs => pAlt_all_ge_9 (by omega) free reg s hs v hv
  intro s
  induction s using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hnk
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      rw [Icc_self, singleton_biUnion, Nat.mul_one, show min 1 bCap = 1 by omega, layerFanCount_one,
        Nat.sub_zero]
      have ha1 : cAVal q strat 1 = 0 := by
        unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      rw [ha1, Nat.sub_zero]; exact hL1
    by_cases hn_eq2 : n = 2
    · subst hn_eq2
      rw [show min 2 bCap = 2 by omega]
      have ha2 : cAVal q strat 2 = 0 := by
        unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      rw [ha2, Nat.sub_zero, Nat.mul_comm (q + 1) 2]; exact hL12
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hkkM : k ≤ kMax := by omega
      have hIH : ∀ m, 1 ≤ m → m ≤ k + 1 →
          (q + 1) * m - shift - layerFanCount D V q L (min m bCap) - cAVal q strat m ≤
            ((Icc 1 m).biUnion L).card := fun m hm1 hmk1 => ih m (by omega) hm1 (by omega)
      have hak0 : cAVal q strat k = 0 := by
        unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
        split_ifs at hstrat_def hkMax_def ⊢ <;> omega
      have hdisj_k2 : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j) :=
        fun i j hi1 hi2 hj1 hj2 hne => disj i j hi1 (by omega) hj1 (by omega) hne
      have hsub_k2 : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V := fun i hi1 hi2 => sub i hi1 (by omega)
      have hstep_k1 : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L :=
        fun i hi1 hi2 => stepL i hi1 (by omega)
      have hcard_split : ((Icc 1 (k + 2)).biUnion L).card =
          ((Icc 1 k).biUnion L).card + (L (k + 1)).card + (L (k + 2)).card := by
        have h1 : (Icc 1 (k + 2)).biUnion L = (Icc 1 (k + 1)).biUnion L ∪ L (k + 2) := by
          rw [show Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) by
            ext i; simp only [mem_Icc, mem_insert]; omega, biUnion_insert, union_comm]
        have h2 : (Icc 1 (k + 1)).biUnion L = (Icc 1 k).biUnion L ∪ L (k + 1) := by
          rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
            ext i; simp only [mem_Icc, mem_insert]; omega, biUnion_insert, union_comm]
        have hd1 : Disjoint ((Icc 1 (k + 1)).biUnion L) (L (k + 2)) := disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
          exact disjoint_left.mp (hdisj_k2 i (k + 2) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
            (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega)) hxi hx2
        have hd2 : Disjoint ((Icc 1 k).biUnion L) (L (k + 1)) := disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
          exact disjoint_left.mp (hdisj_k2 i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
            (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hx2
        rw [h1, card_union_of_disjoint hd1, h2, card_union_of_disjoint hd2]
      by_cases hfan : IsCompleteFan D V q (L (k + 1)) (L (k + 2))
      · -- Jump-over step at complete fan `(L (k + 1), L (k + 2))`!
        have hprev := hIH k hk1 (by omega)
        rw [hak0, Nat.sub_zero] at hprev
        have hfc_le : layerFanCount D V q L (min k bCap) ≤ k / 2 :=
          (layerFanCount_le_half D V q L (min k bCap)).trans (by omega)
        have hsub_le : shift + layerFanCount D V q L (min k bCap) ≤ (q + 1) * k := by
          have : k ≤ (q + 1) * k := Nat.le_mul_of_pos_left k (by omega); omega
        have hmul2 : (q + 1) * (k + 2) = (q + 1) * k + (q + 1) + (q + 1) := by ring
        rw [hcard_split, hfan.2.2.2.1, hfan.2.2.2.2.1]
        by_cases hk2b : k + 2 ≤ bCap
        · have hmin2 : min (k + 2) bCap = k + 2 := by omega
          have hmin0 : min k bCap = k := by omega
          have hfc2 : layerFanCount D V q L (k + 2) = layerFanCount D V q L (k + 1) + 1 :=
            layerFanCount_succ_of_fan D V q L (s := k + 1) (by omega) hfan
          have hfc1 : layerFanCount D V q L k ≤ layerFanCount D V q L (k + 1) :=
            layerFanCount_mono (by omega)
          rw [hmin2]; rw [hmin0] at hprev hsub_le
          omega
        · -- Only possible when `strat = 2 ∧ k = q / 2 - 1`, where `cAVal q 2 (k + 2) = 1`!
          have ha2_eq : cAVal q strat (k + 2) = 1 := by
            unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
            dsimp only [bCap] at hk2b; split_ifs at hstrat_def hkMax_def hk2b ⊢ <;> omega
          have hfc_m : layerFanCount D V q L (min k bCap) ≤ layerFanCount D V q L (min (k + 2) bCap) :=
            layerFanCount_mono (by omega)
          rw [ha2_eq]; omega
      · -- Non-fan step: assume floor fails at `k + 2`, discharge via `tier1_cert_sound`!
        by_contra hfail
        push Not at hfail
        let U := (Icc 1 k).biUnion L
        let N := L (k + 1)
        let T := L (k + 2)
        have hU_card_lt : U.card + N.card + T.card < (q + 1) * (k + 2) := by
          dsimp only [U, N, T]; rw [← hcard_split]; omega
        have hUN_small : U.card + N.card ≤ q * q := by
          have hk2_le : k + 2 ≤ q / 2 + 1 := by omega
          have h1 : (q + 1) * (k + 2) ≤ (q + 1) * (q / 2 + 1) := Nat.mul_le_mul_left (q + 1) hk2_le
          have h2 : (q + 1) * (q / 2 + 1) ≤ q * q := by
            have : 2 * (q / 2) ≤ q := by omega
            nlinarith only [hlo, this]
          omega
        have hL1ne : (L 1).Nonempty := card_pos.mp (by omega : 0 < (L 1).card)
        have hLj_ne : ∀ j ∈ Icc 1 (k + 2), (L j).Nonempty := fun j hj => by
          obtain ⟨hj1, hjk2⟩ := mem_Icc.mp hj
          refine layer_nonempty_of_small_biUnion free hsub_k2 hstep_k1 hdeg hL1ne hj1 hjk2 ?_
          have hsub_UN : (Icc 1 (j - 1)).biUnion L ⊆ U ∪ N := fun x hx => by
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
            obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
            by_cases hik : i ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hik⟩, hxi⟩)
            · have hieq : i = k + 1 := by omega
              subst hieq
              exact mem_union_right _ hxi
          have hdisj_UN : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
            exact disjoint_left.mp (hdisj_k2 i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
              (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
          have hc := card_le_card hsub_UN
          rw [card_union_of_disjoint hdisj_UN] at hc; omega
        have hN1 : 1 ≤ N.card := card_pos.mpr (hLj_ne (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
        have hT1 : 1 ≤ T.card := card_pos.mpr (hLj_ne (k + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩))
        -- Layer fan counts at `k`, `k + 1`, `k + 2`:
        set fc := fun s => layerFanCount D V q L (min s bCap)
        have hfc_k2 : fc (k + 2) = fc (k + 1) := by
          dsimp only [fc]
          by_cases hk2b : k + 2 ≤ bCap
          · rw [show min (k + 2) bCap = k + 2 by omega, show min (k + 1) bCap = k + 1 by omega]
            exact layerFanCount_succ_of_not_fan D V q L (s := k + 1) (by omega) hfan
          · rw [show min (k + 2) bCap = bCap by omega, show min (k + 1) bCap = bCap by omega]
        set dc := fc (k + 1) - fc k
        have hdc_le1 : dc ≤ 1 ∧ (dc = 1 → N.card = q) ∧ fc (k + 1) = fc k + dc := by
          dsimp only [dc, fc]
          rw [show min (k + 1) bCap = k + 1 by omega, show min k bCap = k by omega]
          by_cases hfk : IsCompleteFan D V q (L k) (L (k + 1))
          · have heq := layerFanCount_succ_of_fan D V q L (s := k) hk1 hfk
            exact ⟨by omega, fun _ => hfk.2.2.2.2.1, by omega⟩
          · have heq := layerFanCount_succ_of_not_fan D V q L (s := k) hk1 hfk
            exact ⟨by omega, fun h => by omega, by omega⟩
        set a1 := cAVal q strat (k + 1)
        set a2 := cAVal q strat (k + 2)
        have ha1_eq : a1 = if strat = 2 ∧ k = q / 2 - 1 then 1 else 0 := by
          dsimp only [a1]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
          split_ifs at hstrat_def hkMax_def ⊢ <;> omega
        have ha12 : a1 ≤ a2 := cAVal_mono q strat (k + 1)
        set lb := a2 - a1
        have hlb_eq : lb = (if strat = 0 then (if k = q / 2 - 1 then 1 else 0)
            else if strat = 1 then 0 else (if k = q / 2 - 2 then 1 else 0)) := by
          dsimp only [lb, a1, a2]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
          split_ifs at hstrat_def hkMax_def ⊢ <;> omega
        have hfc_k_le : fc k ≤ k / 2 := (layerFanCount_le_half D V q L (min k bCap)).trans (by omega)
        have hUbase_le : shift + fc k ≤ (q + 1) * k := by
          have : k ≤ (q + 1) * k := Nat.le_mul_of_pos_left k (by omega); omega
        have hIHk : (q + 1) * k - shift - fc k ≤ U.card := by
          have := hIH k hk1 (by omega); rw [hak0, Nat.sub_zero] at this; exact this
        have hIHk1 : (q + 1) * (k + 1) - shift - fc (k + 1) - a1 ≤ U.card + N.card := by
          have h := hIH (k + 1) (by omega) le_rfl
          have h2 : (Icc 1 (k + 1)).biUnion L = U ∪ N := by
            rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
              ext i; simp only [mem_Icc, mem_insert]; omega, biUnion_insert, union_comm]
          have hd : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
            exact disjoint_left.mp (hdisj_k2 i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
              (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
          rw [h2, card_union_of_disjoint hd] at h; exact h
        set x := U.card - ((q + 1) * k - shift - fc k)
        have hU_eq : U.card = (q + 1) * k - shift - fc k + x := by dsimp only [x]; omega
        have hmul1 : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
        have hmul2 : (q + 1) * (k + 2) = (q + 1) * k + (q + 1) + (q + 1) := by ring
        have hNx_ge : q + 1 - a1 ≤ N.card + x + dc := by omega
        set e := N.card + x + dc - (q + 1 - a1)
        set xPrime := x + dc
        have hNx_eq : N.card + xPrime = (if strat = 2 ∧ k = q / 2 - 1 then q else q + 1) + e := by
          dsimp only [e, xPrime]; rw [ha1_eq] at hNx_ge ⊢; split_ifs at hNx_ge ⊢ <;> omega
        have hxLo : (if N.card = q then xPrime - 1 else xPrime) ≤ x := by
          dsimp only [xPrime]
          by_cases h1 : dc = 1
          · rw [ite_eq_left (hdc_le1.2.1 h1)]; omega
          · have h0 : dc = 0 := by omega
            rw [h0, Nat.add_zero]; split_ifs <;> omega
        have hxHi : x ≤ xPrime := by dsimp only [xPrime]; omega
        have hshort : T.card + (e + lb) < q + 1 := by
          have hfail' : U.card + N.card + T.card < (q + 1) * (k + 2) - shift - fc (k + 2) - a2 := by
            dsimp only [U, N, T]; rwa [← hcard_split]
          dsimp only [e, lb]
          omega
        have he_bd : e + lb ≤ q - 1 := by omega
        have hsafe : (N.card - 1) / q ≤ e + lb ∨ (e + lb = 0 ∧ N.card = q + 1) :=
          hsafe_or_of_le_q_add_one_add_e (by omega) (by omega)
        have hNq2 : N.card ≤ q * q := by
          have : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega); omega
        -- Extract Tier 1 certificate discharge!
        have hdis := tier1_cert_sound hlo hhi hne31 hk1 hkkM hN1
          (by
            change e + (if strat = 0 then (if k = q / 2 - 1 then 1 else 0)
              else if strat = 1 then 0 else (if k = q / 2 - 2 then 1 else 0)) ≤ q - 1
            rw [← hlb_eq]; exact he_bd) hNx_eq hxLo hxHi
        change Tier1Discharged q k strat (if strat = 0 then (if k = q / 2 - 1 then 1 else 0)
          else if strat = 1 then 0 else (if k = q / 2 - 2 then 1 else 0)) e N.card x at hdis
        rw [← hlb_eq] at hdis
        -- Shared `D(D + 1)` drop sequence `drop j = if j = 0 then 0 else shift + fc j`:
        let drop : ℕ → ℕ := fun j => if j = 0 then 0 else shift + fc j
        have hdrop0 : drop 0 = 0 := rfl
        have hdropMono : ∀ j, j < k → drop j ≤ drop (j + 1) := fun j _ => by
          dsimp only [drop]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte, Nat.zero_le]
          · rw [ite_eq_right hj0, ite_eq_right (by omega)]
            exact Nat.add_le_add_left (layerFanCount_mono (by omega)) shift
        have hdropLe : ∀ j, j ≤ k → drop j ≤ (q + 1) * j := fun j _ => by
          dsimp only [drop]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte, Nat.zero_le]
          · rw [ite_eq_right hj0]
            have h1 : fc j ≤ j / 2 := (layerFanCount_le_half D V q L (min j bCap)).trans (by omega)
            have h2 : j ≤ (q + 1) * j := Nat.le_mul_of_pos_left j (by omega)
            omega
        have hdropStep : ∀ j ∈ Icc 1 k, drop j - drop (j - 1) ≤ q + 1 := fun j hj => by
          have hj1 := (mem_Icc.mp hj).1
          have hjk := (mem_Icc.mp hj).2
          have h1 : fc j ≤ j / 2 := (layerFanCount_le_half D V q L (min j bCap)).trans (by omega)
          dsimp only [drop]; rw [ite_eq_right (by omega : j ≠ 0)]; split_ifs <;> omega
        have hPpref : ∀ j, 1 ≤ j → j ≤ k → (q + 1) * j - drop j ≤ ((Icc 1 j).biUnion L).card := by
          intro j hj1 hjk
          have haj0 : cAVal q strat j = 0 := by
            unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
            split_ifs at hstrat_def hkMax_def ⊢ <;> omega
          have h := hIH j hj1 (by omega)
          rw [haj0, Nat.sub_zero] at h
          dsimp only [drop]; rw [ite_eq_right (by omega : j ≠ 0)]; dsimp only [fc]; rw [← Nat.sub_sub]; exact h
        have hPpref_mono : ∀ j, 1 ≤ j → j < k → (q + 1) * j - drop j ≤ (q + 1) * (j + 1) - drop (j + 1) := by
          intro j hj1 hjk
          have h1 := hdropLe j (by omega)
          have h2 := hdropLe (j + 1) (by omega)
          have h3 := hdropStep (j + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [Nat.add_sub_cancel] at h3
          have hmul : (q + 1) * (j + 1) = (q + 1) * j + (q + 1) := by ring
          omega
        have hdropk : drop k = shift + fc k := by dsimp only [drop]; rw [ite_eq_right (by omega)]
        have hUk_drop : U.card + drop k = (q + 1) * k + x := by omega
        have hcPReg_low : ∀ z ∈ V, ∀ s, s ≤ k + 1 → cPReg q strat q s ≤ (puncture D V z s).card :=
          fun z hz s hs => by
            rw [cPReg_cap_q_eq_pAlt (by omega)]
            exact hpAlt_low z hz s (by omega)
        rcases hdis with hlow | hcap_cert | ⟨hW, bH, ds, hhW, hvalid, hbH1, hbHq, hds, hnest_cert⟩
        · -- Disjunct 1: Low-depth kill at `dL = q / 2`!
          have hbill := billNested_zero_le_billSubdiag q (q + 1) (e + lb) N.card (q / 2)
          exact low_kill_nested (dL := q / 2) free (by omega) hk1 hsub_k2 hdisj_k2 hstep_k1 hdeg hfan
            hshort hN1 hNq2 hsafe (by omega) (by omega)
            (by change U.card + billNested q (q + 1) (e + lb) N.card 0 (q / 2) ≤ q * (q / 2); omega)
        · -- Disjunct 2: `gCapTwoCap` (`hW = 0`) + `D(D + 1)` reduction!
          let g := gCapTwoCap q k (q / 2) N.card (e + lb)
            (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
            (cPReg q strat q) (cPReg q strat q) (cRectDsT1 q)
          have hds1 := cRectDsT1_valid (q := q) (by omega)
          obtain ⟨hsum_rel, hcap_pt⟩ := closed_layer_nested_twoCap_pointwise_with_cap
            (useCap := true) (hW := 0) (b := q / 2) (loss := e + lb)
            (P0z := fun _ => cPReg q strat q) (P1z := fun _ => cPReg q strat q)
            (P2z := fun _ => cPReg q strat q) (Q0z := fun _ => cPReg q strat q)
            (Q1z := fun _ => cPReg q strat q) (ds := cRectDsT1 q)
            free (by omega) hk1 (by omega) (by omega) hsub_k2 hdisj_k2 hstep_k1 hdeg hfan
            (fun _ _ s => cPReg_mono (by omega) strat q s)
            (fun _ _ s => cPReg_mono (by omega) strat q s)
            (fun _ _ _ => le_rfl)
            (fun j hj z hz s hs => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) s (by omega))
            (fun j hj z hz => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (k - j + 1) (by have := (mem_Icc.mp hj).1; omega))
            (fun j hj z hz => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (k - j + 2) (by have := (mem_Icc.mp hj).1; omega))
            (fun j hj z hz s hs => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) s (by omega))
            (fun j hj z hz => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (k - j + 1) (by have := (mem_Icc.mp hj).1; omega))
            hshort hN1 hNq2 (Nat.zero_le _) (fun _ => rfl) (Or.inl rfl) hsafe hds1
          simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero] at hsum_rel hcap_pt
          have hsum_L : ∑ j ∈ Icc 1 k, (L j).card * g j ≤ U.card * (U.card - 1) := by
            have heq : ∑ j ∈ Icc 1 k, (L j).card * g j = ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, g j :=
              sum_congr rfl fun j _ => by rw [sum_const, smul_eq_mul]
            rw [heq]; exact hsum_rel
          have hganti : ∀ j, 1 ≤ j → j < k → g (j + 1) ≤ g j := fun j _ _ =>
            gCapTwoCap_antitone_j (cPReg_mono (by omega) strat q) (cPReg_mono (by omega) strat q)
              (cPReg_mono (by omega) strat q) (fun _ => le_rfl) (fun _ => le_rfl) (by omega) (by omega)
          have hdiff := sum_layer_diff_lower_of_prefix (P := fun j => (q + 1) * j - drop j) hk1
            (fun i j hi1 hi2 hj1 hj2 hne => hdisj_k2 i j hi1 (by omega) hj1 (by omega) hne)
            (by simp only [hdrop0, Nat.mul_zero, Nat.sub_zero]) hPpref_mono hganti hPpref
          change (∑ j ∈ Icc 1 k, (((q + 1) * j - drop j) - ((q + 1) * (j - 1) - drop (j - 1))) * g j) +
            (U.card - ((q + 1) * k - drop k)) * g k ≤ ∑ j ∈ Icc 1 k, (L j).card * g j at hdiff
          have hx_eq : U.card - ((q + 1) * k - drop k) = x := by rw [hdropk]; omega
          have hsum_drop : (∑ j ∈ Icc 1 k, (((q + 1) * j - drop j) - ((q + 1) * (j - 1) - drop (j - 1))) * g j) +
              x * g k + 0 ≤ U.card * (U.card - 1) := by
            rw [hx_eq] at hdiff; omega
          have hgcap : ∀ j ∈ Icc 1 k, g j ≤ 2 * (U.card - 1) := fun j hj => by
            obtain ⟨z, hz⟩ := hLj_ne j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
            exact hcap_pt j hj z hz
          have hU1 : 1 ≤ U.card := card_pos.mpr ⟨(hLj_ne 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).choose,
            mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩, (hLj_ne 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).choose_spec⟩⟩
          have hlift := sum_layer_drop_D_sq_reduction hU1 hdrop0 hdropMono hdropLe hdropStep hgcap hsum_drop
          rw [hUk_drop] at hlift
          change ((q + 1) * k + x) * ((q + 1) * k + x - 1) <
            (∑ j ∈ Icc 1 k, (q + 1) * g j) + x * g k at hcap_cert
          omega
        · -- Disjunct 3: `gNestedTwoCap` (`hW, bH, ds`) + `D(D + 1)` reduction!
          let g := gNestedTwoCap q (q + 1) k bH N.card hW (e + lb)
            (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
            (cPReg q strat q) (cPReg q strat q) ds
          obtain ⟨hsum_rel, hcap_pt⟩ := closed_layer_nested_twoCap_pointwise_with_cap
            (useCap := false) (hW := hW) (b := bH) (loss := e + lb)
            (P0z := fun _ => cPReg q strat q) (P1z := fun _ => cPReg q strat q)
            (P2z := fun _ => cPReg q strat q) (Q0z := fun _ => cPReg q strat q)
            (Q1z := fun _ => cPReg q strat q) (ds := ds)
            free (by omega) hk1 hbH1 hbHq hsub_k2 hdisj_k2 hstep_k1 hdeg hfan
            (fun _ _ s => cPReg_mono (by omega) strat q s)
            (fun _ _ s => cPReg_mono (by omega) strat q s)
            (fun _ _ _ => le_rfl)
            (fun j hj z hz s hs => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) s (by omega))
            (fun j hj z hz => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (k - j + 1) (by have := (mem_Icc.mp hj).1; omega))
            (fun j hj z hz => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (k - j + 2) (by have := (mem_Icc.mp hj).1; omega))
            (fun j hj z hz s hs => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) s (by omega))
            (fun j hj z hz => hcPReg_low z (hsub_k2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (k - j + 1) (by have := (mem_Icc.mp hj).1; omega))
            hshort hN1 hNq2 hhW (fun h => by cases h) hvalid hsafe hds
          simp only [Bool.false_eq_true, ↓reduceIte] at hsum_rel hcap_pt
          have hsum_L : (∑ j ∈ Icc 1 k, (L j).card * g j) + hW * sNested q (q + 1) bH N.card hW (e + lb) ds ≤
              (U.card + hW) * (U.card + hW - 1) := by
            have heq : ∑ j ∈ Icc 1 k, (L j).card * g j = ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, g j :=
              sum_congr rfl fun j _ => by rw [sum_const, smul_eq_mul]
            rw [heq]; exact hsum_rel
          have hganti : ∀ j, 1 ≤ j → j < k → g (j + 1) ≤ g j := fun j _ _ =>
            gNestedTwoCap_antitone_j (cPReg_mono (by omega) strat q) (cPReg_mono (by omega) strat q)
              (cPReg_mono (by omega) strat q) (fun _ => le_rfl) (fun _ => le_rfl) (by omega) (by omega)
          have hdiff := sum_layer_diff_lower_of_prefix (P := fun j => (q + 1) * j - drop j) hk1
            (fun i j hi1 hi2 hj1 hj2 hne => hdisj_k2 i j hi1 (by omega) hj1 (by omega) hne)
            (by simp only [hdrop0, Nat.mul_zero, Nat.sub_zero]) hPpref_mono hganti hPpref
          change (∑ j ∈ Icc 1 k, (((q + 1) * j - drop j) - ((q + 1) * (j - 1) - drop (j - 1))) * g j) +
            (U.card - ((q + 1) * k - drop k)) * g k ≤ ∑ j ∈ Icc 1 k, (L j).card * g j at hdiff
          have hx_eq : U.card - ((q + 1) * k - drop k) = x := by rw [hdropk]; omega
          have hsum_drop : (∑ j ∈ Icc 1 k, (((q + 1) * j - drop j) - ((q + 1) * (j - 1) - drop (j - 1))) * g j) +
              x * g k + hW * sNested q (q + 1) bH N.card hW (e + lb) ds ≤
              (U.card + hW) * (U.card + hW - 1) := by
            rw [hx_eq] at hdiff; omega
          have hgcap : ∀ j ∈ Icc 1 k, g j ≤ 2 * (U.card + hW - 1) := fun j hj => by
            obtain ⟨z, hz⟩ := hLj_ne j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
            exact hcap_pt j hj z hz
          have hW1 : 1 ≤ U.card + hW := by
            have : 1 ≤ U.card := card_pos.mpr ⟨(hLj_ne 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).choose,
              mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩, (hLj_ne 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).choose_spec⟩⟩
            omega
          have hlift := sum_layer_drop_D_sq_reduction hW1 hdrop0 hdropMono hdropLe hdropStep hgcap hsum_drop
          have hWdrop : U.card + hW + drop k = (q + 1) * k + x + hW := by omega
          rw [hWdrop] at hlift
          change ((q + 1) * k + x + hW) * ((q + 1) * k + x + hW - 1) <
            (∑ j ∈ Icc 1 k, (q + 1) * g j) + x * g k + hW * sNested q (q + 1) bH N.card hW (e + lb) ds at hnest_cert
          omega

/-- **Tier 1 (`30 ≤ q ≤ 87, q ≠ 31`, Out-Regular):**
Dispatches `tier1_layer_floor` to `odd_tilted_of_fanCap_floor`, `even_std_of_fanCap_floor`,
and `even_shifted_of_fanCap_floor`. -/
theorem order_gt_subdiag1_tier1 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hlo : 30 ≤ q) (hhi : q ≤ 87) (hne31 : q ≠ 31)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    q * (q + 1) < V.card := by
  classical
  set strat := cTier1Strat q
  set bCap := if strat = 0 then q / 2 + 1 else q / 2
  have hstrat_def : strat = if q % 2 = 1 then 0 else if 36 ≤ q then 1 else 2 := by
    dsimp only [strat]; unfold cTier1Strat; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
  have hkMax_def : cTier1KMax q = if q % 2 = 0 ∧ 36 ≤ q then q / 2 - 2 else q / 2 - 1 := by
    unfold cTier1KMax; simp only [beq_eq_dec, ble_eq_dec, Bool.and_eq_true, decide_eq_true_eq]
  have hkMax_le : cTier1KMax q ≤ q / 2 - 1 := by split_ifs at hkMax_def <;> omega
  have hbfs_fl : ∀ v ∈ V, ∀ s, 1 ≤ s → s ≤ cTier1KMax q + 2 →
      (q + 1) * s - fanCap D V q 0 bCap (bfs D V v) s - cAVal q strat s ≤
        (puncture D V v s).card := by
    intro v hv s hs1 hsk
    set L := bfs D V v
    have hL1 : q + 1 - 0 ≤ (L 1).card := by
      dsimp only [L]; rw [bfs_one_eq_outN free (by omega) hv, reg v hv]; omega
    have hL12 : 2 * (q + 1) - 0 - layerFanCount D V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      have h1 : (L 1).card = q + 1 := by dsimp only [L]; rw [bfs_one_eq_outN free (by omega) hv, reg v hv]
      have hcard2 : ((Icc 1 2).biUnion L).card = (L 1).card + (L 2).card := by
        change (puncture D V v 2).card = _
        rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
      rw [hcard2]
      by_cases hf : IsCompleteFan D V q (L 1) (L 2)
      · rw [layerFanCount_succ_of_fan D V q L (s := 1) le_rfl hf, layerFanCount_one, Nat.zero_add,
          hf.2.2.2.2.1]; omega
      · rw [layerFanCount_succ_of_not_fan D V q L (s := 1) le_rfl hf, layerFanCount_one]
        have hL2ge : q + 1 ≤ (L 2).card := by
          by_contra hlt
          have hcf := (bfs2_lt_implies_completeFan (by omega) free hv reg (by dsimp only [L] at hlt; omega)).1
          rw [← bfs_one_eq_outN free (by omega) hv] at hcf
          exact hf hcf
        omega
    have hfl := tier1_layer_floor hlo hhi hne31 free reg (shift := 0) (by decide)
      (fun i _ _ => bfs_sub hv i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
      (fun i hi1 _ x hx y hy => puncture_step (k := i) free hv (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
      hL1 hL12 s hs1 hsk
    have hfc_le : layerFanCount D V q L (min s bCap) ≤ fanCap D V q 0 bCap L s :=
      layerFanCount_le_fanCap (by decide) (fun h => by omega) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    change (q + 1) * s - 0 - layerFanCount D V q L (min s bCap) - cAVal q strat s ≤
      ((Icc 1 s).biUnion L).card at hfl
    change _ ≤ ((Icc 1 s).biUnion L).card
    omega
  have hset_fl : ∀ N₀ T₀, IsCompleteFan D V q N₀ T₀ → ∀ s, 1 ≤ s → s ≤ cTier1KMax q + 2 →
      (q + 1) * s - 1 - fanCap D V q 1 bCap (setLayer D V T₀) s - cAVal q strat s ≤
        (setBall D V T₀ (s - 1)).card := by
    intro N₀ T₀ hfan s hs1 hsk
    set L := setLayer D V T₀
    have hno1 : ¬ IsCompleteFan D V q (L 1) (L 2) := fun hf => by
      have := hf.2.2.2.1; rw [setLayer_base_one hfan] at this; omega
    have hL1 : q + 1 - 1 ≤ (L 1).card := by rw [setLayer_base_one hfan]; omega
    have hL12 : 2 * (q + 1) - 1 - layerFanCount D V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      rw [layerFanCount_succ_of_not_fan D V q L (s := 1) le_rfl hno1, layerFanCount_one, Nat.sub_zero]
      exact setLayer_base_two (by omega) free reg hfan
    have hfl := tier1_layer_floor hlo hhi hne31 free reg (shift := 1) le_rfl
      (fun i hi1 _ => setLayer_sub hfan.2.1 i hi1)
      (fun i j hi1 _ hj1 _ hne => setLayer_disj D V T₀ i j hi1 hj1 hne)
      (fun i hi1 _ => setLayer_step i hi1)
      hL1 hL12 s hs1 hsk
    have hfc_le : layerFanCount D V q L (min s bCap) ≤ fanCap D V q 1 bCap L s :=
      layerFanCount_le_fanCap le_rfl (fun _ => hno1)
        (fun i j hi1 _ hj1 _ hne => setLayer_disj D V T₀ i j hi1 hj1 hne)
    change (q + 1) * s - 1 - layerFanCount D V q L (min s bCap) - cAVal q strat s ≤
      ((Icc 1 s).biUnion L).card at hfl
    rw [biUnion_setLayer D V T₀ s hs1] at hfl
    omega
  by_cases hodd : q % 2 = 1
  · have hs0 : strat = 0 := by rw [hstrat_def, ite_eq_left hodd]
    have hbC : bCap = q / 2 + 1 := by dsimp only [bCap]; rw [ite_eq_left hs0]
    have hkm : cTier1KMax q = q / 2 - 1 := by rw [hkMax_def]; split_ifs <;> omega
    refine odd_tilted_of_fanCap_floor (by omega) hodd ne free reg ?_ ?_
    · intro v hv
      have h1 := hbfs_fl v hv (q / 2) (by omega) (by omega)
      have h2 := hbfs_fl v hv (q - q / 2) (by omega) (by omega)
      have ha1 : cAVal q strat (q / 2) = 0 := by
        rw [hs0]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      have ha2 : cAVal q strat (q - q / 2) = 1 := by
        rw [hs0]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      rw [hbC, ha1, Nat.sub_zero] at h1
      rw [hbC, ha2] at h2
      exact ⟨h1, h2⟩
    · intro N₀ T₀ hfan
      have h1 := hset_fl N₀ T₀ hfan (q / 2) (by omega) (by omega)
      have h2 := hset_fl N₀ T₀ hfan (q - q / 2) (by omega) (by omega)
      have ha1 : cAVal q strat (q / 2) = 0 := by
        rw [hs0]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      have ha2 : cAVal q strat (q - q / 2) = 1 := by
        rw [hs0]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      rw [hbC, ha1, Nat.sub_zero] at h1
      rw [hbC, ha2] at h2
      exact ⟨h1, h2⟩
  · have heven : q % 2 = 0 := by omega
    by_cases h36 : 36 ≤ q
    · have hs1 : strat = 1 := by rw [hstrat_def, ite_eq_right hodd, ite_eq_left h36]
      have hbC : bCap = q / 2 := by dsimp only [bCap]; rw [ite_eq_right (by omega)]
      have hkm : cTier1KMax q = q / 2 - 2 := by rw [hkMax_def]; split_ifs <;> omega
      have ha0 : cAVal q strat (q / 2) = 0 := by
        rw [hs1]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      refine even_std_of_fanCap_floor (by omega) heven ne free reg ?_ ?_
      · intro v hv
        have h := hbfs_fl v hv (q / 2) (by omega) (by omega)
        rwa [hbC, ha0, Nat.sub_zero] at h
      · intro N₀ T₀ hfan
        have h := hset_fl N₀ T₀ hfan (q / 2) (by omega) (by omega)
        rwa [hbC, ha0, Nat.sub_zero] at h
    · have hs2 : strat = 2 := by rw [hstrat_def, ite_eq_right hodd, ite_eq_right h36]
      have hbC : bCap = q / 2 := by dsimp only [bCap]; rw [ite_eq_right (by omega)]
      have hkm : cTier1KMax q = q / 2 - 1 := by rw [hkMax_def]; split_ifs <;> omega
      have ha1 : cAVal q strat (q / 2 - 1) = 0 := by
        rw [hs2]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      have ha2 : cAVal q strat (q - (q / 2 - 1)) = 1 := by
        rw [hs2]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      refine even_shifted_of_fanCap_floor (by omega) heven ne free reg ?_ ?_
      · intro v hv
        have h1 := hbfs_fl v hv (q / 2 - 1) (by omega) (by omega)
        have h2 := hbfs_fl v hv (q - (q / 2 - 1)) (by omega) (by omega)
        rw [hbC, ha1, Nat.sub_zero] at h1
        rw [hbC, ha2] at h2
        exact ⟨h1, h2⟩
      · intro N₀ T₀ hfan
        have h1 := hset_fl N₀ T₀ hfan (q / 2 - 1) (by omega) (by omega)
        have h2 := hset_fl N₀ T₀ hfan (q - (q / 2 - 1)) (by omega) (by omega)
        rw [hbC, ha1, Nat.sub_zero, show q / 2 - 1 - 1 = q / 2 - 2 by omega] at h1
        rw [hbC, ha2] at h2
        exact ⟨h1, h2⟩

/-! ### 3. Tier 2 Pointwise Bounds & Non-Special Discharge (`9 ≤ q ≤ 31, q ≠ 30`) -/

/-- Simultaneous strong-induction invariant for Tier 2 (`bfs` at `shift = 0` and `setLayer` at
`shift = 1`) up to depth `sMax`. -/
private def FloorT2 (D : CH.Digraph) (V : Finset ℕ) (q strat bCap sMax : ℕ) : Prop :=
  (∀ v ∈ V, ∀ s, 1 ≤ s → s ≤ sMax →
    (q + 1) * s - fanCap D V q 0 bCap (bfs D V v) s - cAVal q strat s ≤ (puncture D V v s).card) ∧
  (∀ N₀ T₀, IsCompleteFan D V q N₀ T₀ → ∀ s, 1 ≤ s → s ≤ sMax →
    (q + 1) * s - 1 - fanCap D V q 1 bCap (setLayer D V T₀) s - cAVal q strat s ≤
      (setBall D V T₀ (s - 1)).card)

private theorem cPReg_le_puncture_of_cap {D : CH.Digraph} {V : Finset ℕ}
    {q strat bCap k cap z s : ℕ}
    (hq9 : 9 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hk_half : k + 1 ≤ q - q / 2)
    (hfl : FloorT2 D V q strat bCap (k + 1))
    (hz : z ∈ V) (hs : s ≤ k + 1)
    (hcap : fanCap D V q 0 bCap (bfs D V z) s ≤ cap) :
    cPReg q strat cap s ≤ (puncture D V z s).card := by
  cases s with
  | zero => simp [cPReg_zero]
  | succ s' =>
    unfold cPReg cPAlt
    simp only [beq_eq_dec, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold cNatMax cNatMin
    simp only [cForceNat_eq_gsa, ble_eq_dec, decide_eq_true_eq]
    have hpalt : (q + 1) * (s' + 1) - (s' + 1) / 2 ≤ (puncture D V z (s' + 1)).card :=
      pAlt_all_ge_9 hq9 free reg (s' + 1) (by omega) z hz
    have hflz := hfl.1 z hz (s' + 1) (by omega) hs
    have hfc_half : fanCap D V q 0 bCap (bfs D V z) (s' + 1) ≤ (s' + 1) / 2 := fanCap_le_half
    split_ifs <;> omega

private theorem cPFan_le_puncture_of_cap {D : CH.Digraph} {V N₀ T₀ : Finset ℕ}
    {q strat bCap k cf w s : ℕ}
    (hq9 : 9 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hk_q : k + 1 ≤ q)
    (hfl : FloorT2 D V q strat bCap (k + 1))
    (hfan : IsCompleteFan D V q N₀ T₀) (hwN : w ∈ N₀) (hs : s ≤ k + 1)
    (hcap : fanCap D V q 1 bCap (setLayer D V T₀) s ≤ cf) :
    cPFan q strat cf s ≤ (puncture D V w s).card := by
  cases s with
  | zero => simp [cPFan_zero]
  | succ s' =>
    unfold cPFan
    simp only [beq_eq_dec, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold cNatMin
    simp only [cForceNat_eq_gsa, ble_eq_dec, decide_eq_true_eq]
    have hlow := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := s' + 1) (by omega) (by omega)
    have hfls := hfl.2 N₀ T₀ hfan (s' + 1) (by omega) hs
    have hfc_half : fanCap D V q 1 bCap (setLayer D V T₀) (s' + 1) ≤ s' / 2 := by
      simpa only [Nat.add_sub_cancel] using (fanCap_le_half (D := D) (V := V) (q := q) (shift := 1)
        (bCap := bCap) (L := setLayer D V T₀) (s := s' + 1))
    have ha := cAVal_le_one q strat (s' + 1)
    have hmul_big : 1 + s' / 2 + 1 ≤ (q + 1) * (s' + 1) := by
      have : s' + 1 ≤ (q + 1) * (s' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have : 2 * (s' + 1) ≤ (q + 1) * (s' + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h1 := hlow.2.2.1
    split_ifs <;> omega

/-- For any interior vertex `z ∈ L j` (`1 ≤ j ≤ k`) and any `s ≤ k - j`, `fanCap z s ≤ fanCap L k`. -/
private theorem fanCap_interior_le_k {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift bCap k j z s : ℕ}
    (hshift : shift ≤ 1) (hkb : k ≤ bCap)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hz : z ∈ L j) (hs : s ≤ k - j) :
    fanCap D V q 0 bCap (bfs D V z) s ≤ fanCap D V q shift bCap L k := by
  have hwalk : ∀ m u x, 1 ≤ u → u + m ≤ k + 1 →
      x ∈ (Icc 1 u).biUnion L → ∀ y, Walk D V x y m → y ∈ (Icc 1 (u + m)).biUnion L := by
    intro m
    induction m with
    | zero => intro u x _ _ hx y wk; cases wk; exact hx
    | succ m ih =>
      intro u x hu1 hum hx y wk
      cases wk with
      | step hv hxv wk' =>
        rename_i b
        have hv_in : b ∈ (Icc 1 (u + 1)).biUnion L := by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
          obtain ⟨hi1, hiu⟩ := mem_Icc.mp hi
          obtain ⟨a, ha, hva⟩ := mem_biUnion.mp (stepL i hi1 (by omega) x hxi (mem_outN.mpr ⟨hv, hxv⟩))
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
        have hres := ih (u + 1) b (by omega) (by omega) hv_in y wk'
        rwa [show u + 1 + m = u + (m + 1) by omega] at hres
  have hsub : (Icc 1 (min s bCap - 1)).biUnion (bfs D V z) ⊆ (Icc 1 (min k bCap - 1)).biUnion L := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
    obtain ⟨_, hms⟩ := mem_Icc.mp hm
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    have hx_in := hwalk m j z hj1 (by omega) hz_in x (bfs_depth m x hxm)
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx_in
    exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
  unfold fanCap
  have h1 : completeFansIn D V q ((Icc 1 (min s bCap - 1)).biUnion (bfs D V z)) ≤
      completeFansIn D V q ((Icc 1 (min k bCap - 1)).biUnion L) :=
    card_le_card (completeFanBasesIn_mono hsub)
  have h2 : (s - 0) / 2 ≤ (k - shift) / 2 := by omega
  exact min_le_min h1 h2

set_option maxHeartbeats 800000 in
/-- Discharges Disjuncts 2, 3, 4, 5 of `Tier2Discharged` (all non-special cases), assuming Case A
only when `isCaseA = true`. -/
private theorem tier2_discharge_nonSpecial {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift k dcF dc2F e x : ℕ}
    (hlo : 9 ≤ q)
    (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1)
    (hk1 : 1 ≤ k) (hkMax : k ≤ cTier2KMax q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfl : FloorT2 D V q (cTier2Strat q) (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) (k + 1))
    (hL1ne : (L 1).Nonempty)
    (hLj_ne : ∀ j ∈ Icc 1 k, (L j).Nonempty)
    (hN1 : 1 ≤ (L (k + 1)).card) (hNq2 : (L (k + 1)).card ≤ q * q)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hIH_L : ∀ j, 1 ≤ j → j ≤ k →
      (q + 1) * j - shift -
        fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L j ≤
        ((Icc 1 j).biUnion L).card)
    (hdcF : dcF ≤ 1) (hdc2F : dc2F ≤ 1)
    (hdcF0 : dcF = 0 →
      fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L (k + 1) =
      fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L k)
    (hdc2F0 : dc2F = 0 →
      fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L (k + 2) =
      fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L (k + 1))
    (hU_eq : ((Icc 1 k).biUnion L).card + shift =
      cPMin q (fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L k) k + x)
    (hshort : (L (k + 2)).card +
      (e + ((if cTier2Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
             else if cTier2Strat q = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0) -
            (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0) + dc2F)) < q + 1)
    (hsafe : ((L (k + 1)).card - 1) / q ≤
        e + ((if cTier2Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
              else if cTier2Strat q = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0) -
             (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0) + dc2F) ∨
      (e + ((if cTier2Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
             else if cTier2Strat q = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0) -
            (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0) + dc2F) = 0 ∧
       (L (k + 1)).card = q + 1))
    (hCaseA : cTier2Strat q = 2 → k = q / 2 - 1 → dcF = 0 → dc2F = 0 → q ≤ 24 →
      x = 0 → e ≤ 1 →
      completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) = completeFansIn D V q ((Icc 1 k).biUnion L))
    (hnotSpec : cIsSpecialTier2 q k
      (fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L k)
      dcF dc2F e (L (k + 1)).card = false)
    (hdis : Tier2Discharged q k
      (fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L k)
      dcF dc2F e (L (k + 1)).card x) :
    False := by
  classical
  set strat := cTier2Strat q
  set b := q / 2
  set bCap := if strat = 0 then b + 1 else b
  set ck := fanCap D V q shift bCap L k
  set a1 := if strat = 2 ∧ b ≤ k + 1 then 1 else 0
  set a2 := if strat = 0 then (if k = b - 1 then 1 else 0)
            else if strat = 2 then (if b ≤ k + 2 then 1 else 0) else 0
  set lb := (a2 - a1) + dc2F
  set loss := e + lb
  set U := (Icc 1 k).biUnion L
  set N := L (k + 1)
  have hstrat_def : strat = if q % 2 = 1 then 0 else if q = 10 then 1 else 2 := by
    dsimp only [strat]; unfold cTier2Strat; simp only [beq_eq_dec, decide_eq_true_eq]
  have hkMax_def : cTier2KMax q = if q = 10 then 3 else q / 2 - 1 := by
    unfold cTier2KMax; simp only [beq_eq_dec, decide_eq_true_eq]
  have hkMax_le : cTier2KMax q ≤ q / 2 - 1 := by split_ifs at hkMax_def <;> omega
  have hkbCap : k + 1 ≤ bCap := by dsimp only [bCap, b]; split_ifs at hstrat_def hkMax_def ⊢ <;> omega
  have hk_half : k + 1 ≤ q - q / 2 := by omega
  have hck_half : ck ≤ k / 2 := (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift)
    (bCap := bCap) (L := L) (s := k)).trans (by omega)
  have hdeg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  have hU1 : 1 ≤ U.card := by
    obtain ⟨z₁, hz₁⟩ := hL1ne
    exact card_pos.mpr ⟨z₁, mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩, hz₁⟩⟩
  have hPpref_sh : ∀ j, 1 ≤ j → j ≤ k →
      (if j = 0 then 0 else cPMin q ck j - shift) ≤ ((Icc 1 j).biUnion L).card := by
    intro j hj1 hjk
    rw [ite_eq_right (by omega : j ≠ 0), cPMin_pos q ck j hj1]
    have h1 := hIH_L j hj1 hjk
    have hfc1 : fanCap D V q shift bCap L j ≤ ck := fanCap_mono hjk
    have hfc2 : fanCap D V q shift bCap L j ≤ j / 2 :=
      (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift) (bCap := bCap) (L := L) (s := j)).trans
        (by omega)
    have hfc_min : fanCap D V q shift bCap L j ≤ min ck (j / 2) := le_min hfc1 hfc2
    omega
  have hPsh_mono : ∀ j, 1 ≤ j → j < k →
      (if j = 0 then 0 else cPMin q ck j - shift) ≤
      (if j + 1 = 0 then 0 else cPMin q ck (j + 1) - shift) := by
    intro j hj1 _
    rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j + 1 ≠ 0)]
    exact Nat.sub_le_sub_right (cPMin_mono q ck j) shift
  have hx_Ush : U.card - (if k = 0 then 0 else cPMin q ck k - shift) = x := by
    rw [ite_eq_right (by omega : k ≠ 0)]
    have := cPMin_ge_one (q := q) (ck := ck) (k := k) (by omega) hk1
    omega
  have hdisj_k : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j) :=
    fun i j hi1 hi2 hj1 hj2 hne => disj i j hi1 (by omega) hj1 (by omega) hne
  -- Pointwise regular floor helpers for `s ≤ k - j`, `s = k - j + 1`, `s = k - j + 2`:
  have hReg_cap0 : ∀ cap0', ck ≤ cap0' → ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ s, s ≤ k - j →
      cPReg q strat cap0' s ≤ (puncture D V z s).card := by
    intro cap0' hcap0' j hj z hz s hs
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV := sub j hj1 (by omega) hz
    have hfc := fanCap_interior_le_k (q := q) (bCap := bCap) hshift (by omega) stepL hj1 hjk hz hs
    exact cPReg_le_puncture_of_cap hlo free reg hk_half hfl hzV (by omega) (hfc.trans hcap0')
  have hReg_cap1 : ∀ cap1', (if dcF = 1 then q else ck) ≤ cap1' →
      ∀ j ∈ Icc 1 k, ∀ z ∈ L j, cPReg q strat cap1' (k - j + 1) ≤ (puncture D V z (k - j + 1)).card := by
    intro cap1' hcap1' j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV := sub j hj1 (by omega) hz
    refine cPReg_le_puncture_of_cap hlo free reg hk_half hfl hzV (by omega) ?_
    by_cases hdc1 : dcF = 1
    · rw [ite_eq_left hdc1] at hcap1'
      have : fanCap D V q 0 bCap (bfs D V z) (k - j + 1) ≤ (k - j + 1) / 2 := fanCap_le_half
      omega
    · have hdc0 : dcF = 0 := by omega
      rw [ite_eq_right hdc1] at hcap1'
      have hfc := fanCap_interior_le_prev (q := q) hshift hkbCap stepL hj1 hjk hz (s := k - j + 1) le_rfl
      rw [hdcF0 hdc0] at hfc
      exact (hfc.trans (min_le_left _ _)).trans hcap1'
  have hReg_boxCap2 : ∀ cap2', (if dcF = 1 ∨ dc2F = 1 ∨ (strat = 2 ∧ k = b - 1) then q else ck) ≤ cap2' →
      ∀ j ∈ Icc 1 k, ∀ z ∈ L j, cPReg q strat cap2' (k - j + 2) ≤ (puncture D V z (k - j + 2)).card := by
    intro cap2' hcap2' j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV := sub j hj1 (by omega) hz
    refine cPReg_le_puncture_of_cap hlo free reg hk_half hfl hzV (by omega) ?_
    by_cases hbig : dcF = 1 ∨ dc2F = 1 ∨ (strat = 2 ∧ k = b - 1)
    · rw [ite_eq_left hbig] at hcap2'
      have : fanCap D V q 0 bCap (bfs D V z) (k - j + 2) ≤ (k - j + 2) / 2 := fanCap_le_half
      omega
    · rw [ite_eq_right hbig] at hcap2'
      have hdc0 : dcF = 0 := by omega
      have hdc20 : dc2F = 0 := by omega
      have hk2b : k + 2 ≤ bCap := by dsimp only [bCap, b]; split_ifs at hstrat_def hkMax_def ⊢ <;> omega
      have hfc := fanCap_interior_le_curr (q := q) (bCap := bCap) stepL hj1 hjk hz (s := k - j + 2) le_rfl
      have heq_cf := (dcF0_dc2F0_completeFansIn_eq hk1 hshift hkbCap (hdcF0 hdc0) (hdc2F0 hdc20)).1
      rw [show min (k + 2) bCap - 1 = k + 1 by omega] at heq_cf
      rw [heq_cf] at hfc
      exact (hfc.trans (min_le_left _ _)).trans hcap2'
  have hck_q : ck ≤ q := by omega
  unfold Tier2Discharged at hdis
  dsimp only at hdis
  rcases hdis with hspec | hlow | hfp1 | ⟨cap0', cap1', cap2', dpCap', hc0, hc1, hc2, hdp1, hc01, hc12, _, _, hcap_cert⟩ |
      ⟨hW, bH, ds, useBoost, isCaseA, minGain, hhW, hvalid, hbH1, hbHq, hds, hbst_dc, hcaseA_cond, hmin_gain, hnest_cert⟩
  · -- 1. Special whitelist: excluded by `hnotSpec`!
    rw [hnotSpec] at hspec; cases hspec
  · -- 2. Low-depth kill at `dL = b`!
    change cPMin q ck k + x + billSubdiag q (q + 1) loss N.card b ≤ q * b at hlow
    have hbill := billNested_zero_le_billSubdiag q (q + 1) loss N.card b
    exact low_kill_nested (dL := b) free (by omega) hk1 sub disj stepL hdeg noPairFan
      hshort hN1 hNq2 hsafe (by omega) (by omega)
      (by change U.card + billNested q (q + 1) loss N.card 0 b ≤ q * b; omega)
  · -- 3. Fast Path 1: `useP0 = true`, `cap = q` (`D(D + 1)` monotonicity reduction!)
    let g := gCapTwoCap q k b N.card loss
      (cPReg q strat q) (cPReg q strat q) (cPReg q strat q)
      (cPReg q strat q) (cPReg q strat q) (cRectDsT2 q)
    have hds2 := cRectDsT2_valid (q := q) (by omega)
    have hReg_q : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ s, s ≤ k + 1 →
        cPReg q strat q s ≤ (puncture D V z s).card := fun j hj z hz s hs => by
      rw [cPReg_cap_q_eq_pAlt (by omega)]
      exact pAlt_all_ge_9 hlo free reg s (by omega) z (sub j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz)
    obtain ⟨hsum_rel, hcap_pt⟩ := closed_layer_nested_twoCap_pointwise_with_cap
      (useCap := true) (hW := 0) (b := b) (loss := loss)
      (P0z := fun _ => cPReg q strat q) (P1z := fun _ => cPReg q strat q)
      (P2z := fun _ => cPReg q strat q) (Q0z := fun _ => cPReg q strat q)
      (Q1z := fun _ => cPReg q strat q) (ds := cRectDsT2 q)
      free (by omega) hk1 (by omega) (by omega) sub disj stepL hdeg noPairFan
      (fun _ _ s => cPReg_mono (by omega) strat q s)
      (fun _ _ s => cPReg_mono (by omega) strat q s)
      (fun _ _ _ => le_rfl)
      (fun j hj z hz s hs => hReg_q j hj z hz s (by omega))
      (fun j hj z hz => hReg_q j hj z hz (k - j + 1) (by have := (mem_Icc.mp hj).1; omega))
      (fun j hj z hz => hReg_q j hj z hz (k - j + 2) (by have := (mem_Icc.mp hj).1; omega))
      (fun j hj z hz s hs => hReg_q j hj z hz s (by omega))
      (fun j hj z hz => hReg_q j hj z hz (k - j + 1) (by have := (mem_Icc.mp hj).1; omega))
      hshort hN1 hNq2 (Nat.zero_le _) (fun _ => rfl) (Or.inl rfl) hsafe hds2
    simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero] at hsum_rel hcap_pt
    have hsum_L : ∑ j ∈ Icc 1 k, (L j).card * g j ≤ U.card * (U.card - 1) := by
      have heq : ∑ j ∈ Icc 1 k, (L j).card * g j = ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, g j :=
        sum_congr rfl fun j _ => by rw [sum_const, smul_eq_mul]
      rw [heq]; exact hsum_rel
    have hganti : ∀ j, 1 ≤ j → j < k → g (j + 1) ≤ g j := fun j _ _ =>
      gCapTwoCap_antitone_j (cPReg_mono (by omega) strat q) (cPReg_mono (by omega) strat q)
        (cPReg_mono (by omega) strat q) (fun _ => le_rfl) (fun _ => le_rfl) (by omega) (by omega)
    let drop : ℕ → ℕ := fun j => if j = 0 then 0 else shift + min ck (j / 2)
    have hdrop0 : drop 0 = 0 := rfl
    have hdropMono : ∀ j, j < k → drop j ≤ drop (j + 1) := fun j _ => by
      dsimp only [drop]
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte, Nat.zero_le]
      · rw [ite_eq_right hj0, ite_eq_right (by omega)]
        exact Nat.add_le_add_left (min_le_min_left ck (by omega)) shift
    have hdropLe : ∀ j, j ≤ k → drop j ≤ (q + 1) * j := fun j _ => by
      dsimp only [drop]
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte, Nat.zero_le]
      · rw [ite_eq_right hj0]
        have : j ≤ (q + 1) * j := Nat.le_mul_of_pos_left j (by omega)
        omega
    have hdropStep : ∀ j ∈ Icc 1 k, drop j - drop (j - 1) ≤ q + 1 := fun j hj => by
      have hj1 := (mem_Icc.mp hj).1
      dsimp only [drop]; rw [ite_eq_right (by omega : j ≠ 0)]; split_ifs <;> omega
    have hPeq_drop : ∀ j, 1 ≤ j → j ≤ k →
        (if j = 0 then 0 else cPMin q ck j - shift) = (q + 1) * j - drop j := fun j hj1 _ => by
      dsimp only [drop]; rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j ≠ 0), cPMin_pos q ck j hj1, Nat.sub_sub, Nat.add_comm (min ck (j / 2)) shift]
    have hdiff := sum_layer_diff_lower_of_prefix hk1 hdisj_k rfl hPsh_mono hganti hPpref_sh
    change (∑ j ∈ Icc 1 k,
        ((if j = 0 then 0 else cPMin q ck j - shift) -
         (if j - 1 = 0 then 0 else cPMin q ck (j - 1) - shift)) * g j) +
      (U.card - (if k = 0 then 0 else cPMin q ck k - shift)) * g k ≤
      ∑ j ∈ Icc 1 k, (L j).card * g j at hdiff
    have hsum_drop : (∑ j ∈ Icc 1 k, (((q + 1) * j - drop j) - ((q + 1) * (j - 1) - drop (j - 1))) * g j) +
        x * g k + 0 ≤ U.card * (U.card - 1) := by
      have hcongr : ∑ j ∈ Icc 1 k,
          ((if j = 0 then 0 else cPMin q ck j - shift) -
           (if j - 1 = 0 then 0 else cPMin q ck (j - 1) - shift)) * g j =
          ∑ j ∈ Icc 1 k, (((q + 1) * j - drop j) - ((q + 1) * (j - 1) - drop (j - 1))) * g j := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
        rw [hPeq_drop j hj1 hjk]
        by_cases h1 : j = 1
        · subst h1; simp only [Nat.sub_self, ↓reduceIte, hdrop0, Nat.mul_zero, Nat.sub_zero]
        · rw [hPeq_drop (j - 1) (by omega) (by omega)]
      rw [hcongr, hx_Ush] at hdiff; omega
    have hgcap : ∀ j ∈ Icc 1 k, g j ≤ 2 * (U.card - 1) := fun j hj => by
      obtain ⟨z, hz⟩ := hLj_ne j hj; exact hcap_pt j hj z hz
    have hlift := sum_layer_drop_D_sq_reduction hU1 hdrop0 hdropMono hdropLe hdropStep hgcap hsum_drop
    have hUk_drop : U.card + drop k = (q + 1) * k + x := by
      dsimp only [drop]; rw [ite_eq_right (by omega : k ≠ 0)]; rw [cPMin_pos q ck k hk1] at hU_eq
      have : ck ≤ (q + 1) * k := by
        have : k ≤ (q + 1) * k := Nat.le_mul_of_pos_left k (by omega); omega
      omega
    rw [hUk_drop] at hlift
    change ((q + 1) * k + x) * ((q + 1) * k + x - 1) <
      (∑ j ∈ Icc 1 k, (q + 1) * g j) + x * g k at hfp1
    omega
  · -- 4. Precomputed `gCapTwoCap` (`hW = 0, b = q / 2, useP0 = false`)
    let g := gCapTwoCap q k b N.card loss
      (cPReg q strat cap0') (cPReg q strat cap1') (cPReg q strat cap2')
      (cPReg q strat dpCap') (cPReg q strat dpCap') (cRectDsT2 q)
    have hds2 := cRectDsT2_valid (q := q) (by omega)
    obtain ⟨hsum_rel, hcap_pt⟩ := closed_layer_nested_twoCap_pointwise_with_cap
      (useCap := true) (hW := 0) (b := b) (loss := loss)
      (P0z := fun _ => cPReg q strat cap0') (P1z := fun _ => cPReg q strat cap1')
      (P2z := fun _ => cPReg q strat cap2') (Q0z := fun _ => cPReg q strat dpCap')
      (Q1z := fun _ => cPReg q strat dpCap') (ds := cRectDsT2 q)
      free (by omega) hk1 (by omega) (by omega) sub disj stepL hdeg noPairFan
      (fun _ _ s => cPReg_mono (by omega) strat dpCap' s)
      (fun _ _ s => cPReg_mono (by omega) strat dpCap' s)
      (fun _ _ _ => le_rfl)
      (hReg_cap0 cap0' hc0) (hReg_cap1 cap1' hc1) (hReg_boxCap2 cap2' hc2)
      (hReg_cap0 dpCap' (by split_ifs at hdp1 <;> omega))
      (hReg_cap1 dpCap' hdp1)
      hshort hN1 hNq2 (Nat.zero_le _) (fun _ => rfl) (Or.inl rfl) hsafe hds2
    simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero] at hsum_rel hcap_pt
    have hsum_L : ∑ j ∈ Icc 1 k, (L j).card * g j ≤ U.card * (U.card - 1) := by
      have heq : ∑ j ∈ Icc 1 k, (L j).card * g j = ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, g j :=
        sum_congr rfl fun j _ => by rw [sum_const, smul_eq_mul]
      rw [heq]; exact hsum_rel
    have hganti : ∀ j, 1 ≤ j → j < k → g (j + 1) ≤ g j := fun j _ _ =>
      gCapTwoCap_antitone_j (cPReg_mono (by omega) strat cap0') (cPReg_mono (by omega) strat cap1')
        (cPReg_mono (by omega) strat cap2') (cPReg_anti_cap hc01) (cPReg_anti_cap hc12) (by omega) (by omega)
    have hdiff := sum_layer_diff_lower_of_prefix hk1 hdisj_k rfl hPsh_mono hganti hPpref_sh
    change (∑ j ∈ Icc 1 k,
        ((if j = 0 then 0 else cPMin q ck j - shift) -
         (if j - 1 = 0 then 0 else cPMin q ck (j - 1) - shift)) * g j) +
      (U.card - (if k = 0 then 0 else cPMin q ck k - shift)) * g k ≤
      ∑ j ∈ Icc 1 k, (L j).card * g j at hdiff
    rw [hx_Ush] at hdiff
    obtain ⟨z₁, hz₁⟩ := hL1ne
    have hg1 : g 1 ≤ 2 * (U.card - 1) := hcap_pt 1 (mem_Icc.mpr ⟨le_rfl, hk1⟩) z₁ hz₁
    change (cPMin q ck k + x) * (cPMin q ck k + x - 1) <
      (∑ j ∈ Icc 1 k, cDPMin q ck j * g j) + x * g k at hcap_cert
    exact shift01_sum_contra (P₀ := cPMin q ck) (y := g) (hW := 0) (x := x) (extra := 0)
      hk1 hshift (cPMin_zero q ck) (cPMin_ge_one (by omega) le_rfl)
      (fun j _ _ => cPMin_mono q ck j) hU1 (by omega) hg1
      (by omega) (by simpa only [Nat.add_zero, cDPMin] using hcap_cert)
  · -- 5. Exact pointwise `gNestedTwoCap` (optional sound `min_j` `P_boost` + optional `isCaseA`)!
    set cap1 := if dcF = 1 then q else ck
    set boxCap2 := if dcF = 1 ∨ dc2F = 1 ∨ (strat = 2 ∧ k = b - 1) then q else ck
    set cap2Use := if isCaseA then ck else boxCap2
    set dropB := if dcF = 0 ∧ dc2F = 0 then
        if strat = 2 ∧ k = b - 1 then (if 2 * ck < b then 1 else 0) else 1
      else 0
    set cf0 := ck - dropB
    set cf1 := if cap1 = q then q else cap1 - dropB
    set cf2 := if cap2Use = q then q else cap2Use - dropB
    have hReg_cap2Use : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
        cPReg q strat cap2Use (k - j + 2) ≤ (puncture D V z (k - j + 2)).card := by
      intro j hj z hz
      by_cases hca : isCaseA = true
      · obtain ⟨⟨hs2, hkb1, hdc0, hdc20, hq24⟩, hx0, he1⟩ := hcaseA_cond hca
        have hcap2_eq : cap2Use = ck := by dsimp only [cap2Use]; rw [ite_eq_left hca]
        rw [hcap2_eq]
        obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
        have hzV := sub j hj1 (by omega) hz
        refine cPReg_le_puncture_of_cap hlo free reg hk_half hfl hzV (by omega) ?_
        have hfc := fanCap_interior_le_curr (q := q) (bCap := bCap) stepL hj1 hjk hz (s := k - j + 2) le_rfl
        have hcfA := hCaseA hs2 hkb1 hdc0 hdc20 hq24 hx0 he1
        have hcf_k := (dcF0_dc2F0_completeFansIn_eq hk1 hshift hkbCap (hdcF0 hdc0) (hdc2F0 hdc20)).2.1
        rw [hcfA, hcf_k] at hfc
        exact hfc.trans (min_le_left _ _)
      · have hcap2_eq : cap2Use = boxCap2 := by dsimp only [cap2Use]; rw [ite_eq_right hca]
        rw [hcap2_eq]
        exact hReg_boxCap2 boxCap2 le_rfl j hj z hz
    have hcap0_le1 : ck ≤ cap1 := by dsimp only [cap1]; split_ifs <;> omega
    have hcap1_le2 : cap1 ≤ cap2Use := by
      by_cases hca : isCaseA = true
      · obtain ⟨⟨_, _, hdc0, _, _⟩, _, _⟩ := hcaseA_cond hca
        dsimp only [cap1, cap2Use]; rw [ite_eq_left hca, ite_eq_right (by omega : dcF ≠ 1)]
      · dsimp only [cap1, cap2Use, boxCap2]; rw [ite_eq_right hca]; split_ifs <;> omega
    let gR := gNestedTwoCap q (q + 1) k bH N.card hW loss
      (cPReg q strat ck) (cPReg q strat cap1) (cPReg q strat cap2Use)
      (cPReg q strat ck) (cPReg q strat cap1) ds
    have hgR_anti : ∀ j, 1 ≤ j → j < k → gR (j + 1) ≤ gR j := fun j _ _ =>
      gNestedTwoCap_antitone_j (cPReg_mono (by omega) strat ck) (cPReg_mono (by omega) strat cap1)
        (cPReg_mono (by omega) strat cap2Use) (cPReg_anti_cap hcap0_le1) (cPReg_anti_cap hcap1_le2)
        (by omega) (by omega)
    -- Pointwise cap `gR 1 ≤ 2 * (U.card + hW - 1)` from uniform regular call:
    obtain ⟨hsum_reg, hcap_reg⟩ := closed_layer_nested_twoCap_pointwise_with_cap
      (useCap := false) (hW := hW) (b := bH) (loss := loss)
      (P0z := fun _ => cPReg q strat ck) (P1z := fun _ => cPReg q strat cap1)
      (P2z := fun _ => cPReg q strat cap2Use) (Q0z := fun _ => cPReg q strat ck)
      (Q1z := fun _ => cPReg q strat cap1) (ds := ds)
      free (by omega) hk1 hbH1 hbHq sub disj stepL hdeg noPairFan
      (fun _ _ s => cPReg_mono (by omega) strat ck s)
      (fun _ _ s => cPReg_mono (by omega) strat cap1 s)
      (fun _ _ s => cPReg_anti_cap hcap0_le1 s)
      (hReg_cap0 ck le_rfl) (hReg_cap1 cap1 le_rfl) hReg_cap2Use
      (hReg_cap0 ck le_rfl) (hReg_cap1 cap1 le_rfl)
      hshort hN1 hNq2 hhW (fun h => by cases h) hvalid hsafe hds
    simp only [Bool.false_eq_true, ↓reduceIte] at hsum_reg hcap_reg
    change (∑ j ∈ Icc 1 k, ∑ _z ∈ L j, gR j) + hW * sNested q (q + 1) bH N.card hW loss ds ≤
      (U.card + hW) * (U.card + hW - 1) at hsum_reg
    change ∀ j ∈ Icc 1 k, ∀ _z ∈ L j, gR j ≤ 2 * (U.card + hW - 1) at hcap_reg
    obtain ⟨z₁, hz₁⟩ := hL1ne
    have hgR1 : gR 1 ≤ 2 * (U.card + hW - 1) := hcap_reg 1 (mem_Icc.mpr ⟨le_rfl, hk1⟩) z₁ hz₁
    have hW1 : 1 ≤ U.card + hW := by omega
    change (cPMin q ck k + x + hW) * (cPMin q ck k + x + hW - 1) <
      (∑ j ∈ Icc 1 k, cDPMin q ck j * gR j) +
      (if useBoost = true ∧ 0 < ck ∧ 2 ≤ k then ck * (q + 1) * minGain else 0) +
      x * gR k + hW * sNested q (q + 1) bH N.card hW loss ds at hnest_cert
    by_cases hbst : useBoost = true ∧ 0 < ck ∧ 2 ≤ k ∧ 0 < minGain
    · -- Boosted branch (`useBoost = true`, `dcF = dc2F = 0`, `0 < ck`, `2 ≤ k`, `0 < minGain`)!
      obtain ⟨hub, hck_pos, hk2, hmg_pos⟩ := hbst
      obtain ⟨hdc0, hdc20⟩ := hbst_dc hub
      have hcap1_eq : cap1 = ck := by dsimp only [cap1]; rw [ite_eq_right (by omega : dcF ≠ 1)]
      have hcf_all := dcF0_dc2F0_completeFansIn_eq hk1 hshift hkbCap (hdcF0 hdc0) (hdc2F0 hdc20)
      let B := (completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L)).biUnion id
      have hBsub : B ⊆ (Icc 1 (k - 1)).biUnion L := fun z hz =>
        (mem_inter.mp (completeFanBasesIn_biUnion_sub hz)).1
      have hBcard : ck * (q + 1) ≤ B.card := by
        dsimp only [B]
        rw [completeFanBasesIn_biUnion_card (by omega) free reg, hcf_all.2.2, Nat.mul_comm]
      let gF := gNestedTwoCap q (q + 1) k bH N.card hW loss
        (cPFan q strat cf0) (cPFan q strat cf1) (cPFan q strat cf2)
        (cPFan q strat cf0) (cPFan q strat cf1) ds
      let P0z : ℕ → ℕ → ℕ := fun z => if z ∈ B then cPFan q strat cf0 else cPReg q strat ck
      let P1z : ℕ → ℕ → ℕ := fun z => if z ∈ B then cPFan q strat cf1 else cPReg q strat cap1
      let P2z : ℕ → ℕ → ℕ := fun z => if z ∈ B then cPFan q strat cf2 else cPReg q strat cap2Use
      have hcf0_eq_cf1 : cf0 = cf1 := by
        dsimp only [cf0, cf1]; rw [hcap1_eq, ite_eq_right (by omega : ck ≠ q)]
      have hfan_cap_prev : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, z ∈ B → ∀ s, s ≤ k - j + 1 →
          cPFan q strat cf0 s ≤ (puncture D V z s).card := by
        intro j hj z hz hzB s hs
        obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
        obtain ⟨N₀, hN₀mem, hzN₀⟩ := mem_biUnion.mp hzB
        obtain ⟨hN₀sub, T₀, hfan₀⟩ := mem_completeFanBasesIn.mp hN₀mem
        have hN₀U : N₀ ⊆ U := hN₀sub.trans fun y hy => by
          obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hya⟩
        have hfc := fanCap_fanVertex_interior_le_prev (bCap := bCap) free stepL hfan₀ hN₀U
          hj1 hjk hz hzN₀ hs (by omega)
        rw [hcf_all.2.1] at hfc
        have hdrop_le1 : dropB ≤ 1 := by dsimp only [dropB]; split_ifs <;> omega
        exact cPFan_le_puncture_of_cap hlo free reg (by omega) hfl hfan₀ hzN₀ (by omega)
          ((hfc.trans (min_le_left _ _)).trans (by dsimp only [cf0]; omega))
      have hfan_cap2 : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, z ∈ B →
          cPFan q strat cf2 (k - j + 2) ≤ (puncture D V z (k - j + 2)).card := by
        intro j hj z hz hzB
        obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
        obtain ⟨N₀, hN₀mem, hzN₀⟩ := mem_biUnion.mp hzB
        obtain ⟨hN₀sub, T₀, hfan₀⟩ := mem_completeFanBasesIn.mp hN₀mem
        refine cPFan_le_puncture_of_cap hlo free reg (by omega) hfl hfan₀ hzN₀ (by omega) ?_
        by_cases hcq : cap2Use = q
        · dsimp only [cf2]; rw [ite_eq_left hcq]
          have : fanCap D V q 1 bCap (setLayer D V T₀) (k - j + 2) ≤ (k - j + 2 - 1) / 2 := fanCap_le_half
          omega
        · have hN₀UN : N₀ ⊆ (Icc 1 (k + 1)).biUnion L := hN₀sub.trans fun y hy => by
            obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
            exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hya⟩
          have hfc := fanCap_fanVertex_interior_le_curr (bCap := bCap) free stepL hfan₀ hN₀UN
            hj1 hjk hz hzN₀ le_rfl (by omega)
          have hcf_k1 : completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) = ck := by
            by_cases hca : isCaseA = true
            · obtain ⟨⟨hs2, hkb1, _, _, hq24⟩, hx0, he1⟩ := hcaseA_cond hca
              rw [hCaseA hs2 hkb1 hdc0 hdc20 hq24 hx0 he1, hcf_all.2.1]
            · have hnotTop : ¬ (strat = 2 ∧ k = b - 1) := by
                intro htop; dsimp only [cap2Use, boxCap2] at hcq
                rw [ite_eq_right hca, ite_eq_left (Or.inr (Or.inr htop))] at hcq
                exact hcq rfl
              have hk2b : k + 2 ≤ bCap := by dsimp only [bCap, b]; split_ifs at hstrat_def hkMax_def ⊢ <;> omega
              have h1 := hcf_all.1
              rwa [show min (k + 2) bCap - 1 = k + 1 by omega] at h1
          have hcap2_ck : cap2Use = ck := by
            dsimp only [cap2Use, boxCap2] at hcq ⊢
            split_ifs at hcq ⊢ <;> first | rfl | exact (hcq rfl).elim
          have hdrop_le1 : dropB ≤ 1 := by dsimp only [dropB]; split_ifs <;> omega
          rw [hcf_k1] at hfc
          dsimp only [cf2]; rw [ite_eq_right hcq, hcap2_ck]
          exact (hfc.trans (min_le_left _ _)).trans (by omega)
      obtain ⟨hsum_bst, _⟩ := closed_layer_nested_twoCap_pointwise_with_cap
        (useCap := false) (hW := hW) (b := bH) (loss := loss)
        (P0z := P0z) (P1z := P1z) (P2z := P2z) (Q0z := P0z) (Q1z := P1z) (ds := ds)
        free (by omega) hk1 hbH1 hbHq sub disj stepL hdeg noPairFan
        (fun z _ s => by dsimp only [P0z]; split_ifs <;> [exact cPFan_mono (by omega) strat cf0 s; exact cPReg_mono (by omega) strat ck s])
        (fun z _ s => by dsimp only [P1z]; split_ifs <;> [exact cPFan_mono (by omega) strat cf1 s; exact cPReg_mono (by omega) strat cap1 s])
        (fun z _ s => by dsimp only [P0z, P1z]; split_ifs <;> [exact hcf0_eq_cf1 ▸ le_rfl; exact cPReg_anti_cap hcap0_le1 s])
        (fun j hj z hz s hs => by dsimp only [P0z]; split_ifs with hzB; { exact hfan_cap_prev j hj z hz hzB s (by omega) }; { exact hReg_cap0 ck le_rfl j hj z hz s hs })
        (fun j hj z hz => by dsimp only [P1z]; split_ifs with hzB; { rw [← hcf0_eq_cf1]; exact hfan_cap_prev j hj z hz hzB (k - j + 1) le_rfl }; { exact hReg_cap1 cap1 le_rfl j hj z hz })
        (fun j hj z hz => by dsimp only [P2z]; split_ifs with hzB; { exact hfan_cap2 j hj z hz hzB }; { exact hReg_cap2Use j hj z hz })
        (fun j hj z hz s hs => by dsimp only [P0z]; split_ifs with hzB; { exact hfan_cap_prev j hj z hz hzB s (by omega) }; { exact hReg_cap0 ck le_rfl j hj z hz s hs })
        (fun j hj z hz => by dsimp only [P1z]; split_ifs with hzB; { rw [← hcf0_eq_cf1]; exact hfan_cap_prev j hj z hz hzB (k - j + 1) le_rfl }; { exact hReg_cap1 cap1 le_rfl j hj z hz })
        hshort hN1 hNq2 hhW (fun h => by cases h) hvalid hsafe hds
      simp only [Bool.false_eq_true, ↓reduceIte] at hsum_bst
      change (∑ j ∈ Icc 1 k, ∑ z ∈ L j,
          gNestedTwoCap q (q + 1) k bH N.card hW loss (P0z z) (P1z z) (P2z z) (P0z z) (P1z z) ds j) +
        hW * sNested q (q + 1) bH N.card hW loss ds ≤ (U.card + hW) * (U.card + hW - 1) at hsum_bst
      have hboost_sum := sum_layer_boost_subset_min_gain (L := L) (B := B) (k := k)
        (m := ck * (q + 1)) (minGain := minGain)
        (f := fun j z => gNestedTwoCap q (q + 1) k bH N.card hW loss (P0z z) (P1z z) (P2z z) (P0z z) (P1z z) ds j)
        (g0 := gR) (gb := gF) hk1 hdisj_k hBsub hBcard
        (fun j hj z hz => by
          by_cases hzB : z ∈ B
          · have hjk_lt : j < k := by
              obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp (hBsub hzB)
              have hij : i = j := by
                by_contra hne
                exact disjoint_left.mp (hdisj_k i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
                  (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz
              have := (mem_Icc.mp hi).2; omega
            have hmg := hmin_gain hub hck_pos hk2 j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩)
            change minGain ≤ gF j - gR j at hmg
            dsimp only [P0z, P1z, P2z]
            simp only [hzB, ↓reduceIte]
            change gR j ≤ gF j
            omega
          · dsimp only [P0z, P1z, P2z]; simp only [hzB, ↓reduceIte]; exact le_rfl)
        (fun j _ z _ hzB => by dsimp only [P0z, P1z, P2z]; simp only [hzB, ↓reduceIte]; exact le_rfl)
        (fun j hj => hmin_gain hub hck_pos hk2 j hj)
      have hdiff := sum_layer_diff_lower_of_prefix hk1 hdisj_k rfl hPsh_mono hgR_anti hPpref_sh
      change (∑ j ∈ Icc 1 k,
          ((if j = 0 then 0 else cPMin q ck j - shift) -
           (if j - 1 = 0 then 0 else cPMin q ck (j - 1) - shift)) * gR j) +
        (U.card - (if k = 0 then 0 else cPMin q ck k - shift)) * gR k ≤
        ∑ j ∈ Icc 1 k, (L j).card * gR j at hdiff
      rw [hx_Ush] at hdiff
      rw [ite_eq_left ⟨hub, hck_pos, hk2⟩] at hnest_cert
      simp only [cDPMin] at hnest_cert
      exact shift01_sum_contra (P₀ := cPMin q ck) (y := gR) (hW := hW) (x := x)
        (extra := ck * (q + 1) * minGain + hW * sNested q (q + 1) bH N.card hW loss ds)
        hk1 hshift (cPMin_zero q ck) (cPMin_ge_one (by omega) le_rfl)
        (fun j _ _ => cPMin_mono q ck j) hW1 (by omega) hgR1
        (by omega) (by omega)
    · -- Unboosted branch (`¬ (useBoost = true ∧ 0 < ck ∧ 2 ≤ k)` OR `minGain = 0`)!
      have hboost_zero : (if useBoost = true ∧ 0 < ck ∧ 2 ≤ k then ck * (q + 1) * minGain else 0) = 0 := by
        split_ifs with hcond
        · have hm0 : minGain = 0 := by
            by_contra hpos
            exact hbst ⟨hcond.1, hcond.2.1, hcond.2.2, by omega⟩
          rw [hm0, Nat.mul_zero]
        · rfl
      have hsum_L : (∑ j ∈ Icc 1 k, (L j).card * gR j) + hW * sNested q (q + 1) bH N.card hW loss ds ≤
          (U.card + hW) * (U.card + hW - 1) := by
        have heq : ∑ j ∈ Icc 1 k, (L j).card * gR j = ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, gR j :=
          sum_congr rfl fun j _ => by rw [sum_const, smul_eq_mul]
        rw [heq]; exact hsum_reg
      have hdiff := sum_layer_diff_lower_of_prefix hk1 hdisj_k rfl hPsh_mono hgR_anti hPpref_sh
      change (∑ j ∈ Icc 1 k,
          ((if j = 0 then 0 else cPMin q ck j - shift) -
           (if j - 1 = 0 then 0 else cPMin q ck (j - 1) - shift)) * gR j) +
        (U.card - (if k = 0 then 0 else cPMin q ck k - shift)) * gR k ≤
        ∑ j ∈ Icc 1 k, (L j).card * gR j at hdiff
      rw [hx_Ush] at hdiff
      rw [hboost_zero, Nat.add_zero] at hnest_cert
      simp only [cDPMin] at hnest_cert
      exact shift01_sum_contra (P₀ := cPMin q ck) (y := gR) (hW := hW) (x := x)
        (extra := hW * sNested q (q + 1) bH N.card hW loss ds)
        hk1 hshift (cPMin_zero q ck) (cPMin_ge_one (by omega) le_rfl)
        (fun j _ _ => cPMin_mono q ck j) hW1 (by omega) hgR1
        (by omega) (by omega)

/-! ### 4. All 13 Standalone Tier 2 Special Leaves (`dual_3line`, `i1_std`, `w6d_std`, `w6d_q16_i1`) -/

/-- Discharges any of the 4 LP-dual 3-line standalone leaves (`q ∈ {16, 18, 20, 21}`). -/
private theorem close_dual3Line_leaf {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift k strat bCap ck e nCard hW b beta : ℕ} {ds : List ℕ}
    (hq9 : 9 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1) (hk2 : 2 ≤ k) (hk_half : k + 1 ≤ q - q / 2)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfl : FloorT2 D V q strat bCap (k + 1))
    (hL1ne : (L 1).Nonempty)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hIH_L : ∀ j, 1 ≤ j → j ≤ k → (q + 1) * j - shift - fanCap D V q shift bCap L j ≤ ((Icc 1 j).biUnion L).card)
    (hck_eq : fanCap D V q shift bCap L k = ck)
    (hcf_k1 : completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) = ck)
    (hcf_km1 : completeFansIn D V q ((Icc 1 (k - 1)).biUnion L) = ck)
    (hU_eq : ((Icc 1 k).biUnion L).card + shift = cPMin q ck k)
    (hN_eq : (L (k + 1)).card = nCard) (hN1 : 1 ≤ nCard)
    (hshort : (L (k + 2)).card + e < q + 1)
    (hsafe : (nCard - 1) / q ≤ e ∨ (e = 0 ∧ nCard = q + 1))
    (hbeta : beta ≤ 2 * (q + 1))
    (hcert : cCheckDual3Line q k strat ck e nCard hW b ds beta = true) :
    False := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hsnd := cCheckDual3Line_sound (by omega) hk1 hbeta hcert
  dsimp only at hsnd
  obtain ⟨hhW, hnCard, hb1, hbq, _, _, hds_all, hy_anti, hy_R, hy_F, hlt_cert⟩ := hsnd
  let U := (Icc 1 k).biUnion L
  change U.card + shift = cPMin q ck k at hU_eq
  let B := (completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L)).biUnion id
  let Pz : ℕ → ℕ → ℕ := fun z => if z ∈ B then cPFan q strat (ck - 1) else cPReg q strat ck
  have hdisj_k : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j) :=
    fun i j hi1 hi2 hj1 hj2 hne => disj i j hi1 (by omega) hj1 (by omega) hne
  have hPz_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ s, s ≤ k - j + 2 → Pz z s ≤ (puncture D V z s).card := by
    intro j hj z hz s hs
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    dsimp only [Pz]
    split_ifs with hzB
    · obtain ⟨N₀, hN₀mem, hzN₀⟩ := mem_biUnion.mp hzB
      obtain ⟨hN₀sub, T₀, hfan₀⟩ := mem_completeFanBasesIn.mp hN₀mem
      have hN₀UN : N₀ ⊆ (Icc 1 (k + 1)).biUnion L := hN₀sub.trans fun y hy => by
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hya⟩
      have hfc := fanCap_fanVertex_interior_le_curr (bCap := bCap) free stepL hfan₀ hN₀UN
        hj1 hjk hz hzN₀ hs (by omega)
      rw [hcf_k1] at hfc
      exact cPFan_le_puncture_of_cap hq9 free reg (by omega) hfl hfan₀ hzN₀ (by omega)
        (hfc.trans (min_le_left _ _))
    · have hzV := sub j hj1 (by omega) hz
      have hfc := fanCap_interior_le_curr (q := q) (bCap := bCap) stepL hj1 hjk hz hs
      rw [hcf_k1] at hfc
      exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl hzV (by omega) (hfc.trans (min_le_left _ _))
  have hdeg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  have hNq2 : (L (k + 1)).card ≤ q * q := by
    have : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega); omega
  obtain ⟨hsum_rel, hcap_pt⟩ := closed_layer_nested_twoCap_pointwise_with_cap
    (useCap := false) (hW := hW) (b := b) (loss := e)
    (P0z := Pz) (P1z := Pz) (P2z := Pz) (Q0z := Pz) (Q1z := Pz) (ds := ds)
    free (by omega) hk1 hb1 hbq sub disj stepL hdeg noPairFan
    (fun z _ s => by dsimp only [Pz]; split_ifs <;> [exact cPFan_mono (by omega) strat (ck - 1) s; exact cPReg_mono (by omega) strat ck s])
    (fun z _ s => by dsimp only [Pz]; split_ifs <;> [exact cPFan_mono (by omega) strat (ck - 1) s; exact cPReg_mono (by omega) strat ck s])
    (fun _ _ _ => le_rfl)
    (fun j hj z hz s hs => hPz_low j hj z hz s (by omega))
    (fun j hj z hz => hPz_low j hj z hz (k - j + 1) (by omega))
    (fun j hj z hz => hPz_low j hj z hz (k - j + 2) le_rfl)
    (fun j hj z hz s hs => hPz_low j hj z hz s (by omega))
    (fun j hj z hz => hPz_low j hj z hz (k - j + 1) (by omega))
    hshort (by omega) hNq2 (by omega) (fun h => by cases h) (Or.inr (Or.inl (by omega)))
    (by rw [hN_eq]; exact hsafe) (fun d hd => ⟨(hds_all d hd).1, (hds_all d hd).2.1⟩)
  simp only [Bool.false_eq_true, ↓reduceIte, gNestedTwoCap_same, hN_eq] at hsum_rel hcap_pt
  change (∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNested q (q + 1) k b nCard hW e (Pz z) ds j) +
    hW * sNested q (q + 1) b nCard hW e ds ≤ (U.card + hW) * (U.card + hW - 1) at hsum_rel
  change ∀ j ∈ Icc 1 k, ∀ z ∈ L j, gNested q (q + 1) k b nCard hW e (Pz z) ds j ≤
    2 * (U.card + hW - 1) at hcap_pt
  let gR := gNested q (q + 1) k b nCard hW e (cPReg q strat ck) ds
  let gF := gNested q (q + 1) k b nCard hW e (cPFan q strat (ck - 1)) ds
  let y := dualY k beta gR gF
  have hPpref_sh : ∀ j, 1 ≤ j → j ≤ k →
      (if j = 0 then 0 else cPMin q ck j - shift) ≤ ((Icc 1 j).biUnion L).card := by
    intro j hj1 hjk
    rw [ite_eq_right (by omega : j ≠ 0), cPMin_pos q ck j hj1]
    have h1 := hIH_L j hj1 hjk
    have hfc1 : fanCap D V q shift bCap L j ≤ ck := hck_eq ▸ fanCap_mono hjk
    have hfc2 : fanCap D V q shift bCap L j ≤ j / 2 :=
      (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift) (bCap := bCap) (L := L) (s := j)).trans
        (by omega)
    have : fanCap D V q shift bCap L j ≤ min ck (j / 2) := le_min hfc1 hfc2
    omega
  have hPsh_mono : ∀ j, 1 ≤ j → j < k →
      (if j = 0 then 0 else cPMin q ck j - shift) ≤
      (if j + 1 = 0 then 0 else cPMin q ck (j + 1) - shift) := fun j hj1 _ => by
    rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j + 1 ≠ 0)]
    exact Nat.sub_le_sub_right (cPMin_mono q ck j) shift
  have hdual := sum_layer_dual_3line_fans (D := D) (V := V) (L := L) (q := q) (k := k)
    (c_k := ck) (β := beta) (P_min := fun j => if j = 0 then 0 else cPMin q ck j - shift)
    (y := y) (reachW := fun z => ∑ j ∈ Icc 1 k, if z ∈ L j then gNested q (q + 1) k b nCard hW e (Pz z) ds j else 0)
    (by omega) hk1 free reg hdisj_k rfl hPsh_mono hPpref_sh
    (fun j hj1 hjk => hy_anti j (j + 1) hj1 (by omega) (by omega)) (by omega)
    (fun j hj z hz => by
      have huniq : (∑ i ∈ Icc 1 k, if z ∈ L i then gNested q (q + 1) k b nCard hW e (Pz z) ds i else 0) =
          gNested q (q + 1) k b nCard hW e (Pz z) ds j := by
        rw [sum_eq_single j]
        · rw [ite_eq_left hz]
        · intro i hi hne
          rw [ite_eq_right fun hzi => disjoint_left.mp
            (hdisj_k i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz]
        · intro hnot; exact absurd hj hnot
      rw [huniq]
      dsimp only [Pz]; split_ifs with hzB
      · have hjk_lt : j < k := by
          obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp ((mem_inter.mp (completeFanBasesIn_biUnion_sub hzB)).1)
          have hij : i = j := by
            by_contra hne
            exact disjoint_left.mp (hdisj_k i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
              (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz
          have := (mem_Icc.mp hi).2; omega
        exact (Nat.le_add_right (y j) beta).trans (hy_F j (mem_Icc.mp hj).1 hjk_lt)
      · exact hy_R j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
    (fun j hj z hz hzB => by
      have hjk_Icc : j ∈ Icc 1 k := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩
      have huniq : (∑ i ∈ Icc 1 k, if z ∈ L i then gNested q (q + 1) k b nCard hW e (Pz z) ds i else 0) =
          gNested q (q + 1) k b nCard hW e (Pz z) ds j := by
        rw [sum_eq_single j]
        · rw [ite_eq_left hz]
        · intro i hi hne
          rw [ite_eq_right fun hzi => disjoint_left.mp
            (hdisj_k i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hjk_Icc).1 (mem_Icc.mp hjk_Icc).2 hne) hzi hz]
        · intro hnot; exact absurd hjk_Icc hnot
      rw [huniq]
      dsimp only [Pz]; rw [ite_eq_left hzB]
      exact hy_F j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega))
  have hsum_reach_eq : ∑ j ∈ Icc 1 k, ∑ z ∈ L j,
      (∑ i ∈ Icc 1 k, if z ∈ L i then gNested q (q + 1) k b nCard hW e (Pz z) ds i else 0) =
      ∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNested q (q + 1) k b nCard hW e (Pz z) ds j := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun z hz => ?_
    rw [sum_eq_single j]
    · rw [ite_eq_left hz]
    · intro i hi hne
      rw [ite_eq_right fun hzi => disjoint_left.mp
        (hdisj_k i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz]
    · intro hnot; exact absurd hj hnot
  rw [hsum_reach_eq] at hdual
  change (∑ j ∈ Icc 1 k,
      ((if j = 0 then 0 else cPMin q ck j - shift) -
       (if j - 1 = 0 then 0 else cPMin q ck (j - 1) - shift)) * y j) +
    (U.card - (if k = 0 then 0 else cPMin q ck k - shift)) * y k + ck * (q + 1) * beta ≤
    ∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNested q (q + 1) k b nCard hW e (Pz z) ds j at hdual
  obtain ⟨z₁, hz₁⟩ := hL1ne
  have hy1 : y 1 ≤ 2 * (U.card + hW - 1) := by
    have hc := hcap_pt 1 (mem_Icc.mpr ⟨le_rfl, hk1⟩) z₁ hz₁
    dsimp only [Pz] at hc
    by_cases hzB : z₁ ∈ B
    · rw [ite_eq_left hzB] at hc
      exact ((Nat.le_add_right (y 1) beta).trans (hy_F 1 le_rfl (by omega))).trans hc
    · rw [ite_eq_right hzB] at hc
      exact (hy_R 1 le_rfl hk1).trans hc
  have hW1 : 1 ≤ U.card + hW := by
    have : 1 ≤ U.card := card_pos.mpr ⟨z₁, mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩, hz₁⟩⟩
    omega
  have hx0_sub : U.card - (if k = 0 then 0 else cPMin q ck k - shift) = 0 := by
    rw [ite_eq_right (by omega : k ≠ 0)]
    have := cPMin_ge_one (q := q) (ck := ck) (k := k) (by omega) hk1; omega
  rw [hx0_sub, Nat.zero_mul, Nat.add_zero] at hdual
  change (cPMin q ck k + hW) * (cPMin q ck k + hW - 1) <
    (∑ j ∈ Icc 1 k, cDPMin q ck j * y j) + ck * (q + 1) * beta +
    hW * sNested q (q + 1) b nCard hW e ds at hlt_cert
  simp only [cDPMin] at hlt_cert
  exact shift01_sum_contra (P₀ := cPMin q ck) (y := y) (hW := hW) (x := 0)
    (extra := ck * (q + 1) * beta + hW * sNested q (q + 1) b nCard hW e ds)
    hk1 hshift (cPMin_zero q ck) (cPMin_ge_one (by omega) le_rfl)
    (fun j _ _ => cPMin_mono q ck j) hW1 (by omega) hy1
    (by simp only [Nat.zero_mul, Nat.add_zero]; omega)
    (by simp only [Nat.zero_mul, Nat.add_zero]; omega)

set_option maxHeartbeats 800000 in
/-- Discharges any of the 3 `i₁`-split standard standalone leaves (`q ∈ {14, 16, 19}`). -/
private theorem close_i1Std_leaf {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift k strat bCap e nCard : ℕ}
    (hq9 : 9 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1) (hk2 : 2 ≤ k) (hk_half : k + 1 ≤ q - q / 2)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfl : FloorT2 D V q strat bCap (k + 1))
    (hL1ne : (L 1).Nonempty)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hIH_L : ∀ j, 1 ≤ j → j ≤ k → (q + 1) * j - shift - fanCap D V q shift bCap L j ≤ ((Icc 1 j).biUnion L).card)
    (hcf_k1 : completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) = 1)
    (hcf_km1 : completeFansIn D V q ((Icc 1 (k - 1)).biUnion L) = 1)
    (hU_eq : ((Icc 1 k).biUnion L).card + shift = (q + 1) * k - 1)
    (hN_eq : (L (k + 1)).card = nCard) (hN1 : 1 ≤ nCard)
    (hshort : (L (k + 2)).card + e < q + 1)
    (hsafe : (nCard - 1) / q ≤ e ∨ (e = 0 ∧ nCard = q + 1))
    (hcerts : ∀ i₁, 1 ≤ i₁ → i₁ < k → I1StdDischarged q k strat e nCard i₁) :
    False := by
  classical
  have hk1 : 1 ≤ k := by omega
  obtain ⟨N₁, T₁, A₀_full, i₁, hfan₁, _, hi₁_1, hi₁_le, hcf_prev, hN₁_ge, hT₁_sub,
    hT₁_subA, hA₀_layers, hA₀_card, hdisj_A₀_N₁, _, hcf_zero⟩ :=
    i1_split_structure (by omega) free reg stepL hcf_km1
  have hi₁_lt : i₁ < k := by omega
  obtain ⟨hW, b, ds, mFan, mA0, hhW, hnCard, hb1, hbq, _, _, _, hds_all, hmFan_le, hmA0_le, hlt_cert⟩ :=
    hcerts i₁ hi₁_1 hi₁_lt
  let U := (Icc 1 k).biUnion L
  change U.card + shift = (q + 1) * k - 1 at hU_eq
  let a0Max := if i₁ + 2 < k then i₁ + 2 else if i₁ + 1 < k then i₁ + 1 else 0
  let a0Size := if i₁ + 2 < k then 2 * q + 1 else if i₁ + 1 < k then q else 0
  let A₀ : Finset ℕ := if i₁ + 2 < k then A₀_full else if i₁ + 1 < k then T₁ else ∅
  have hA₀_sub_Afull : A₀ ⊆ A₀_full := by
    dsimp only [A₀]; split_ifs
    · exact Subset.rfl
    · exact hT₁_subA
    · exact empty_subset _
  have hA₀_sub_layers : A₀ ⊆ (Icc 1 a0Max).biUnion L := by
    dsimp only [A₀, a0Max]; split_ifs
    · exact hA₀_layers
    · exact hT₁_sub
    · exact empty_subset _
  have hA₀_card_eq : A₀.card = a0Size := by
    dsimp only [A₀, a0Size]; split_ifs
    · exact hA₀_card
    · exact hfan₁.2.2.2.2.1
    · rfl
  have hN₁_sub_S : N₁ ⊆ (Icc 1 (k + 1)).biUnion L := hN₁_ge.trans fun x hx => by
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega,
      by have := (mem_Icc.mp hj).2; omega⟩, hxj⟩
  let B_eff : Finset ℕ := if 0 < mFan then N₁ else ∅
  let A_eff : Finset ℕ := if 0 < mA0 then A₀ else ∅
  let Pz : ℕ → ℕ → ℕ := fun z =>
    if z ∈ B_eff then cPFan q strat 0
    else if z ∈ A_eff then cPReg q strat 0
    else cPReg q strat 1
  have hdisj_k : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j) :=
    fun i j hi1 hi2 hj1 hj2 hne => disj i j hi1 (by omega) hj1 (by omega) hne
  have hPz_low : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ s, s ≤ k - j + 2 → Pz z s ≤ (puncture D V z s).card := by
    intro j hj z hz s hs
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    dsimp only [Pz]
    split_ifs with hzB hzA
    · have hzN₁ : z ∈ N₁ := by dsimp only [B_eff] at hzB; split_ifs at hzB; exact hzB; exact absurd hzB (notMem_empty z)
      have hfc := fanCap_fanVertex_interior_le_curr (bCap := bCap) free stepL hfan₁ hN₁_sub_S
        hj1 hjk hz hzN₁ hs (by omega)
      rw [hcf_k1, Nat.sub_self] at hfc
      exact cPFan_le_puncture_of_cap hq9 free reg (by omega) hfl hfan₁ hzN₁ (by omega)
        (hfc.trans (min_le_left _ _))
    · have hzAf : z ∈ A₀_full := hA₀_sub_Afull (by
        dsimp only [A_eff] at hzA; split_ifs at hzA; exact hzA; exact absurd hzA (notMem_empty z))
      have hzV := sub j hj1 (by omega) hz
      refine cPReg_le_puncture_of_cap hq9 free reg hk_half hfl hzV (by omega) ?_
      have hfc0 : fanCap D V q 0 bCap (bfs D V z) s = 0 := by
        have hsub_punc : (Icc 1 (min s bCap - 1)).biUnion (bfs D V z) ⊆ (Icc 1 (k + 1)).biUnion L := by
          intro x hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hwalk : ∀ l u y w, 1 ≤ u → u + l ≤ k + 1 →
              y ∈ (Icc 1 u).biUnion L → Walk D V y w l → w ∈ (Icc 1 (u + l)).biUnion L := by
            intro l
            induction l with
            | zero => intro u y w _ _ hy wk; cases wk; exact hy
            | succ l ih =>
              intro u y w hu1 hul hy wk
              cases wk with
              | step hv hyv wk' =>
                rename_i v
                have hv_in : v ∈ (Icc 1 (u + 1)).biUnion L := by
                  obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
                  obtain ⟨a', ha', hva'⟩ := mem_biUnion.mp (stepL a (mem_Icc.mp ha).1
                    (by have := (mem_Icc.mp ha).2; omega) y hya (mem_outN.mpr ⟨hv, hyv⟩))
                  exact mem_biUnion.mpr ⟨a', mem_Icc.mpr ⟨(mem_Icc.mp ha').1, by have := (mem_Icc.mp ha).2; have := (mem_Icc.mp ha').2; omega⟩, hva'⟩
                have hres := ih (u + 1) v w (by omega) (by omega) hv_in wk'
                rwa [show u + 1 + l = u + (l + 1) by omega] at hres
          have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
          have hxw := hwalk m j z x hj1 (by omega) hz_in (bfs_depth m x hxm)
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hxw
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
        have hcz := hcf_zero ((Icc 1 (k + 1)).biUnion L) hN₁_sub_S hcf_k1 z hzAf (min s bCap - 1) (by omega) hsub_punc
        unfold puncture at hcz
        unfold fanCap; rw [hcz, Nat.zero_min]
      omega
    · have hzV := sub j hj1 (by omega) hz
      have hfc := fanCap_interior_le_curr (q := q) (bCap := bCap) stepL hj1 hjk hz hs
      rw [hcf_k1] at hfc
      exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl hzV (by omega) (hfc.trans (min_le_left _ _))
  have hdeg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  have hNq2 : (L (k + 1)).card ≤ q * q := by
    have : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega); omega
  obtain ⟨hsum_rel, _⟩ := closed_layer_nested_twoCap_pointwise_with_cap
    (useCap := false) (hW := hW) (b := b) (loss := e)
    (P0z := Pz) (P1z := Pz) (P2z := Pz) (Q0z := Pz) (Q1z := Pz) (ds := ds)
    free (by omega) hk1 hb1 hbq sub disj stepL hdeg noPairFan
    (fun z _ s => by dsimp only [Pz]; split_ifs <;> [exact cPFan_mono (by omega) strat 0 s; exact cPReg_mono (by omega) strat 0 s; exact cPReg_mono (by omega) strat 1 s])
    (fun z _ s => by dsimp only [Pz]; split_ifs <;> [exact cPFan_mono (by omega) strat 0 s; exact cPReg_mono (by omega) strat 0 s; exact cPReg_mono (by omega) strat 1 s])
    (fun _ _ _ => le_rfl)
    (fun j hj z hz s hs => hPz_low j hj z hz s (by omega))
    (fun j hj z hz => hPz_low j hj z hz (k - j + 1) (by omega))
    (fun j hj z hz => hPz_low j hj z hz (k - j + 2) le_rfl)
    (fun j hj z hz s hs => hPz_low j hj z hz s (by omega))
    (fun j hj z hz => hPz_low j hj z hz (k - j + 1) (by omega))
    hshort (by omega) hNq2 (by omega) (fun h => by cases h) (Or.inr (Or.inl (by omega)))
    (by rw [hN_eq]; exact hsafe) (fun d hd => ⟨(hds_all d hd).1, (hds_all d hd).2.1⟩)
  simp only [Bool.false_eq_true, ↓reduceIte, gNestedTwoCap_same, hN_eq] at hsum_rel
  change (∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNested q (q + 1) k b nCard hW e (Pz z) ds j) +
    hW * sNested q (q + 1) b nCard hW e ds ≤ (U.card + hW) * (U.card + hW - 1) at hsum_rel
  -- Uniform regular call for `g1 1 ≤ 2 * (U.card + hW - 1)`:
  obtain ⟨_, hcap_reg⟩ := closed_layer_nested_twoCap_pointwise_with_cap
    (useCap := false) (hW := hW) (b := b) (loss := e)
    (P0z := fun _ => cPReg q strat 1) (P1z := fun _ => cPReg q strat 1)
    (P2z := fun _ => cPReg q strat 1) (Q0z := fun _ => cPReg q strat 1)
    (Q1z := fun _ => cPReg q strat 1) (ds := ds)
    free (by omega) hk1 hb1 hbq sub disj stepL hdeg noPairFan
    (fun _ _ s => cPReg_mono (by omega) strat 1 s)
    (fun _ _ s => cPReg_mono (by omega) strat 1 s)
    (fun _ _ _ => le_rfl)
    (fun j hj z hz s hs => by
      have hfc := fanCap_interior_le_curr (q := q) (bCap := bCap) stepL (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hz (s := s) (by omega)
      rw [hcf_k1] at hfc
      exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl (sub j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (by have := (mem_Icc.mp hj).1; omega) (hfc.trans (min_le_left _ _)))
    (fun j hj z hz => by
      have hfc := fanCap_interior_le_curr (q := q) (bCap := bCap) stepL (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hz (s := k - j + 1) (by omega)
      rw [hcf_k1] at hfc
      exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl (sub j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (by have := (mem_Icc.mp hj).1; omega) (hfc.trans (min_le_left _ _)))
    (fun j hj z hz => by
      have hfc := fanCap_interior_le_curr (q := q) (bCap := bCap) stepL (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hz le_rfl
      rw [hcf_k1] at hfc
      exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl (sub j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (by have := (mem_Icc.mp hj).1; omega) (hfc.trans (min_le_left _ _)))
    (fun j hj z hz s hs => by
      have hfc := fanCap_interior_le_curr (q := q) (bCap := bCap) stepL (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hz (s := s) (by omega)
      rw [hcf_k1] at hfc
      exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl (sub j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (by have := (mem_Icc.mp hj).1; omega) (hfc.trans (min_le_left _ _)))
    (fun j hj z hz => by
      have hfc := fanCap_interior_le_curr (q := q) (bCap := bCap) stepL (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hz (s := k - j + 1) (by omega)
      rw [hcf_k1] at hfc
      exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl (sub j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hz) (by have := (mem_Icc.mp hj).1; omega) (hfc.trans (min_le_left _ _)))
    hshort (by omega) hNq2 (by omega) (fun h => by cases h) (Or.inr (Or.inl (by omega)))
    (by rw [hN_eq]; exact hsafe) (fun d hd => ⟨(hds_all d hd).1, (hds_all d hd).2.1⟩)
  simp only [Bool.false_eq_true, ↓reduceIte, gNestedTwoCap_same, hN_eq] at hcap_reg
  let g1 := gNested q (q + 1) k b nCard hW e (cPReg q strat 1) ds
  let gF := gNested q (q + 1) k b nCard hW e (cPFan q strat 0) ds
  let g0 := gNested q (q + 1) k b nCard hW e (cPReg q strat 0) ds
  change ∀ j ∈ Icc 1 k, ∀ _z ∈ L j, g1 j ≤ 2 * (U.card + hW - 1) at hcap_reg
  have hdisj_BA : Disjoint B_eff A_eff := by
    dsimp only [B_eff, A_eff]; split_ifs
    · exact hdisj_A₀_N₁.symm.mono Subset.rfl hA₀_sub_Afull
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
  have hsplit_sum := sum_layer_i1_split_lower (L := L) (B_fan := B_eff) (A₀ := A_eff)
    (k := k) (i₁ := i₁) (a0Max := a0Max)
    (m1 := if 0 < mFan then q + 1 else 0) (m2 := if 0 < mA0 then a0Size else 0)
    (mFan := mFan) (mA0 := mA0)
    (f := fun j z => gNested q (q + 1) k b nCard hW e (Pz z) ds j)
    (gBase := g1) (gFan := gF) (gA0 := g0)
    hi₁_1 (by dsimp only [a0Max]; split_ifs <;> omega) hdisj_k
    (by dsimp only [B_eff]; split_ifs <;> [exact hN₁_ge; exact empty_subset _])
    (by dsimp only [A_eff]; split_ifs <;> [exact hA₀_sub_layers; exact empty_subset _])
    hdisj_BA
    (by dsimp only [B_eff]; split_ifs <;> [rw [hfan₁.2.2.2.1]; simp only [card_empty, le_rfl]])
    (by dsimp only [A_eff]; split_ifs <;> [rw [hA₀_card_eq]; simp only [card_empty, le_rfl]])
    (fun j hj z hz => by
      dsimp only [Pz]; split_ifs with hzB hzA
      · have hmf_pos : 0 < mFan := by by_contra h0; dsimp only [B_eff] at hzB; rw [ite_eq_right h0] at hzB; exact absurd hzB (notMem_empty z)
        have hzN₁ : z ∈ N₁ := by dsimp only [B_eff] at hzB; rw [ite_eq_left hmf_pos] at hzB; exact hzB
        obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp (hN₁_ge hzN₁)
        have hij : i = j := by
          by_contra hne
          exact disjoint_left.mp (hdisj_k i j (by have := (mem_Icc.mp hi).1; omega)
            (by have := (mem_Icc.mp hi).2; omega) (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz
        have hle := hmFan_le j (by have := (mem_Icc.mp hi).1; omega) (by have := (mem_Icc.mp hi).2; omega)
        change mFan ≤ gF j - g1 j at hle
        change g1 j ≤ gF j; omega
      · have hma_pos : 0 < mA0 := by by_contra h0; dsimp only [A_eff] at hzA; rw [ite_eq_right h0] at hzA; exact absurd hzA (notMem_empty z)
        have hzA₀ : z ∈ A₀ := by dsimp only [A_eff] at hzA; rw [ite_eq_left hma_pos] at hzA; exact hzA
        obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp (hA₀_sub_layers hzA₀)
        have hij : i = j := by
          by_contra hne
          exact disjoint_left.mp (hdisj_k i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; dsimp only [a0Max] at *; split_ifs at * <;> omega)
            (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz
        have hle := hmA0_le j (by have := (mem_Icc.mp hi).1; omega) (by have := (mem_Icc.mp hi).2; omega)
          (by have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2; omega)
        change mA0 ≤ g0 j - g1 j at hle
        change g1 j ≤ g0 j; omega
      · exact le_rfl)
    (fun j _ z _ hzB => by dsimp only [Pz]; rw [ite_eq_left hzB])
    (fun j _ z _ hzA => by
      have hnotB : z ∉ B_eff := disjoint_right.mp hdisj_BA hzA
      dsimp only [Pz]; rw [ite_eq_right hnotB, ite_eq_left hzA])
    (fun j hj => hmFan_le j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega))
    (fun j hj => hmA0_le j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 (by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega))
  have hm1_eq : (if 0 < mFan then q + 1 else 0) * mFan = (q + 1) * mFan := by
    by_cases hm : 0 < mFan
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm, show mFan = 0 by omega, Nat.mul_zero, Nat.mul_zero]
  have hm2_eq : (if 0 < mA0 then a0Size else 0) * mA0 = a0Size * mA0 := by
    by_cases hm : 0 < mA0
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm, show mA0 = 0 by omega, Nat.mul_zero, Nat.mul_zero]
  rw [hm1_eq, hm2_eq] at hsplit_sum
  have hPpref_i1 : ∀ j, 1 ≤ j → j ≤ k →
      (if j = 0 then 0 else pI1 q i₁ j - shift) ≤ ((Icc 1 j).biUnion L).card := by
    intro j hj1 hjk
    rw [ite_eq_right (by omega : j ≠ 0)]
    have h1 := hIH_L j hj1 hjk
    unfold pI1; rw [ite_eq_right (by omega : j ≠ 0)]
    by_cases hji : j ≤ i₁
    · rw [ite_eq_left hji]
      have hfc0 : fanCap D V q shift bCap L j = 0 := by
        have hsub : (Icc 1 (min j bCap - 1)).biUnion L ⊆ (Icc 1 (i₁ - 1)).biUnion L := fun x hx => by
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
        have hle := card_le_card (completeFanBasesIn_mono (D := D) (V := V) (q := q) hsub)
        have hfc := fanCap_le_completeFansIn (D := D) (V := V) (q := q) (shift := shift) (bCap := bCap) (L := L) (s := j)
        change fanCap D V q shift bCap L j ≤ completeFansIn D V q ((Icc 1 (min j bCap - 1)).biUnion L) at hfc
        change completeFansIn D V q ((Icc 1 (min j bCap - 1)).biUnion L) ≤ completeFansIn D V q ((Icc 1 (i₁ - 1)).biUnion L) at hle
        omega
      rw [hfc0, Nat.sub_zero] at h1; exact h1
    · rw [ite_eq_right hji]
      have hfc1 : fanCap D V q shift bCap L j ≤ 1 := by
        have hsub : (Icc 1 (min j bCap - 1)).biUnion L ⊆ (Icc 1 (k - 1)).biUnion L := fun x hx => by
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
        have hle := card_le_card (completeFanBasesIn_mono (D := D) (V := V) (q := q) hsub)
        have hfc := fanCap_le_completeFansIn (D := D) (V := V) (q := q) (shift := shift) (bCap := bCap) (L := L) (s := j)
        change fanCap D V q shift bCap L j ≤ completeFansIn D V q ((Icc 1 (min j bCap - 1)).biUnion L) at hfc
        change completeFansIn D V q ((Icc 1 (min j bCap - 1)).biUnion L) ≤ completeFansIn D V q ((Icc 1 (k - 1)).biUnion L) at hle
        omega
      omega
  have hPi1_sh_mono : ∀ j, 1 ≤ j → j < k →
      (if j = 0 then 0 else pI1 q i₁ j - shift) ≤ (if j + 1 = 0 then 0 else pI1 q i₁ (j + 1) - shift) :=
    fun j hj1 _ => by
      rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j + 1 ≠ 0)]
      exact Nat.sub_le_sub_right (pI1_mono j hj1) shift
  have hg1_anti : ∀ j, 1 ≤ j → j < k → g1 (j + 1) ≤ g1 j := fun j _ _ =>
    gNested_antitone_j (cPReg_mono (by omega) strat 1) (by omega) (by omega)
  have hdiff := sum_layer_diff_lower_of_prefix hk1 hdisj_k rfl hPi1_sh_mono hg1_anti hPpref_i1
  change (∑ j ∈ Icc 1 k,
      ((if j = 0 then 0 else pI1 q i₁ j - shift) -
       (if j - 1 = 0 then 0 else pI1 q i₁ (j - 1) - shift)) * g1 j) +
    (U.card - (if k = 0 then 0 else pI1 q i₁ k - shift)) * g1 k ≤
    ∑ j ∈ Icc 1 k, (L j).card * g1 j at hdiff
  have hx0_sub : U.card - (if k = 0 then 0 else pI1 q i₁ k - shift) = 0 := by
    rw [ite_eq_right (by omega : k ≠ 0), pI1_k hi₁_lt]; omega
  rw [hx0_sub, Nat.zero_mul, Nat.add_zero] at hdiff
  obtain ⟨z₁, hz₁⟩ := hL1ne
  have hg1_1 : g1 1 ≤ 2 * (U.card + hW - 1) := hcap_reg 1 (mem_Icc.mpr ⟨le_rfl, hk1⟩) z₁ hz₁
  have hW1 : 1 ≤ U.card + hW := by
    have : 1 ≤ U.card := card_pos.mpr ⟨z₁, mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩, hz₁⟩⟩
    omega
  have hcert_eq : ∑ j ∈ Icc 1 k, (pI1 q i₁ j - pI1 q i₁ (j - 1)) * g1 j =
      ∑ j ∈ Icc 1 k, (if j = i₁ + 1 then q else q + 1) * g1 j :=
    sum_congr rfl fun j hj => by rw [pI1_diff hi₁_1 (mem_Icc.mp hj).1]
  have hpI1k : pI1 q i₁ k = (q + 1) * k - 1 := pI1_k hi₁_lt
  change ((q + 1) * k - 1 + hW) * ((q + 1) * k - 1 + hW - 1) <
    (∑ j ∈ Icc 1 k, (if j = i₁ + 1 then q else q + 1) * g1 j) +
    (q + 1) * mFan + a0Size * mA0 + hW * sNested q (q + 1) b nCard hW e ds at hlt_cert
  exact shift01_sum_contra (P₀ := pI1 q i₁) (y := g1) (hW := hW) (x := 0)
    (extra := (q + 1) * mFan + a0Size * mA0 + hW * sNested q (q + 1) b nCard hW e ds)
    hk1 hshift (pI1_zero q i₁) (pI1_one_ge hi₁_1) (fun j hj1 _ => pI1_mono j hj1)
    hW1 (by omega) hg1_1 (by omega)
    (by rw [hcert_eq, hpI1k, Nat.add_zero, Nat.zero_mul, Nat.add_zero]; omega)

/-- Computable numerical guards (`gSink(1) ≤ 2*(W₁-1)`, `gNoSink(1) ≤ 2*(W₁-1)`, and `gR ≤ gF`,
`gR ≤ g0`) for all 6 concrete W6D leaves (`q ∈ {12, 14, 16, 18}`), verified by kernel `decide +kernel`. -/
private theorem w6d_sink_caps_ok :
    (gSink 12 13 5 6 13 2 1 (cPReg 12 2 0) [3] 1 ≤ 2 * (cPMin 12 0 5 - 1 + 2 - 1)) ∧
    (gSink 12 13 5 6 13 3 1 (cPReg 12 2 1) [2, 3] 1 ≤ 2 * (cPMin 12 1 5 - 1 + 3 - 1)) ∧
    (gSink 14 15 6 7 15 2 1 (cPReg 14 2 0) [4] 1 ≤ 2 * (cPMin 14 0 6 - 1 + 2 - 1)) ∧
    (gSink 14 15 6 7 15 4 1 (cPReg 14 2 1) [2, 4] 1 ≤ 2 * (cPMin 14 1 6 - 1 + 4 - 1)) ∧
    (gSink 18 19 8 9 19 4 1 (cPReg 18 2 1) [3, 5] 1 ≤ 2 * (cPMin 18 1 8 - 1 + 4 - 1)) ∧
    (gSink 16 17 7 8 17 4 1 (cPReg 16 2 1) [3, 4] 1 ≤ 2 * (cPMin 16 1 7 - 1 + 4 - 1)) := by
  decide +kernel

private theorem w6d_noSink_caps_ok :
    (gNoSink 12 5 5 3 1 (cPReg 12 2 0) [3, 4] 1 ≤ 2 * (cPMin 12 0 5 - 1 + 3 - 1)) ∧
    (gNoSink 12 5 6 3 1 (cPReg 12 2 0) [3] 1 ≤ 2 * (cPMin 12 0 5 - 1 + 3 - 1)) ∧
    (gNoSink 12 5 5 4 1 (cPReg 12 2 1) [2, 4] 1 ≤ 2 * (cPMin 12 1 5 - 1 + 4 - 1) ∧
      allIccLe (gNoSink 12 5 5 4 1 (cPReg 12 2 1) [2, 4]) (gNoSink 12 5 5 4 1 (cPFan 12 2 0) [2, 4]) 4 1 = true) ∧
    (gNoSink 12 5 6 3 1 (cPReg 12 2 1) [2, 3] 1 ≤ 2 * (cPMin 12 1 5 - 1 + 3 - 1) ∧
      allIccLe (gNoSink 12 5 6 3 1 (cPReg 12 2 1) [2, 3]) (gNoSink 12 5 6 3 1 (cPFan 12 2 0) [2, 3]) 4 1 = true) ∧
    (gNoSink 14 6 7 3 1 (cPReg 14 2 0) [3, 4] 1 ≤ 2 * (cPMin 14 0 6 - 1 + 3 - 1)) ∧
    (gNoSink 14 6 7 3 1 (cPReg 14 2 0) [4] 1 ≤ 2 * (cPMin 14 0 6 - 1 + 3 - 1)) ∧
    (gNoSink 14 6 7 4 1 (cPReg 14 2 1) [3, 4] 1 ≤ 2 * (cPMin 14 1 6 - 1 + 4 - 1) ∧
      allIccLe (gNoSink 14 6 7 4 1 (cPReg 14 2 1) [3, 4]) (gNoSink 14 6 7 4 1 (cPFan 14 2 0) [3, 4]) 5 1 = true) ∧
    (gNoSink 14 6 7 4 1 (cPReg 14 2 1) [2, 4] 1 ≤ 2 * (cPMin 14 1 6 - 1 + 4 - 1) ∧
      allIccLe (gNoSink 14 6 7 4 1 (cPReg 14 2 1) [2, 4]) (gNoSink 14 6 7 4 1 (cPFan 14 2 0) [2, 4]) 5 1 = true) ∧
    (gNoSink 18 8 9 5 1 (cPReg 18 2 1) [4, 5] 1 ≤ 2 * (cPMin 18 1 8 - 1 + 5 - 1) ∧
      allIccLe (gNoSink 18 8 9 5 1 (cPReg 18 2 1) [4, 5]) (gNoSink 18 8 9 5 1 (cPFan 18 2 0) [4, 5]) 7 1 = true) ∧
    (gNoSink 18 8 9 4 1 (cPReg 18 2 1) [3, 4, 5] 1 ≤ 2 * (cPMin 18 1 8 - 1 + 4 - 1) ∧
      allIccLe (gNoSink 18 8 9 4 1 (cPReg 18 2 1) [3, 4, 5]) (gNoSink 18 8 9 4 1 (cPFan 18 2 0) [3, 4, 5]) 7 1 = true) ∧
    (gNoSink 18 8 9 5 1 (cPReg 18 2 1) [3, 5] 1 ≤ 2 * (cPMin 18 1 8 - 1 + 5 - 1) ∧
      allIccLe (gNoSink 18 8 9 5 1 (cPReg 18 2 1) [3, 5]) (gNoSink 18 8 9 5 1 (cPFan 18 2 0) [3, 5]) 7 1 = true) := by
  decide +kernel

private theorem w6d_q16_caps_ok :
    (gNoSink 16 7 8 4 1 (cPReg 16 2 1) [3, 4] 1 ≤ 2 * (cPMin 16 1 7 - 1 + 4 - 1) ∧
      allIccLe (gNoSink 16 7 8 4 1 (cPReg 16 2 1) [3, 4]) (gNoSink 16 7 8 4 1 (cPFan 16 2 0) [3, 4]) 6 1 = true ∧
      allIccLe (gNoSink 16 7 8 4 1 (cPReg 16 2 1) [3, 4]) (gNoSink 16 7 8 4 1 (cPReg 16 2 0) [3, 4]) 6 1 = true) ∧
    (gNoSink 16 7 8 4 1 (cPReg 16 2 1) [2, 4] 1 ≤ 2 * (cPMin 16 1 7 - 1 + 4 - 1) ∧
      allIccLe (gNoSink 16 7 8 4 1 (cPReg 16 2 1) [2, 4]) (gNoSink 16 7 8 4 1 (cPFan 16 2 0) [2, 4]) 6 1 = true ∧
      allIccLe (gNoSink 16 7 8 4 1 (cPReg 16 2 1) [2, 4]) (gNoSink 16 7 8 4 1 (cPReg 16 2 0) [2, 4]) 6 1 = true) ∧
    (gNoSink 16 7 8 3 1 (cPReg 16 2 1) [2, 4] 1 ≤ 2 * (cPMin 16 1 7 - 1 + 3 - 1) ∧
      allIccLe (gNoSink 16 7 8 3 1 (cPReg 16 2 1) [2, 4]) (gNoSink 16 7 8 3 1 (cPFan 16 2 0) [2, 4]) 6 1 = true ∧
      allIccLe (gNoSink 16 7 8 3 1 (cPReg 16 2 1) [2, 4]) (gNoSink 16 7 8 3 1 (cPReg 16 2 0) [2, 4]) 6 1 = true) ∧
    (gNoSink 16 7 6 1 1 (cPReg 16 2 1) [3, 5] 1 ≤ 2 * (cPMin 16 1 7 - 1 + 1 - 1) ∧
      allIccLe (gNoSink 16 7 6 1 1 (cPReg 16 2 1) [3, 5]) (gNoSink 16 7 6 1 1 (cPFan 16 2 0) [3, 5]) 6 1 = true ∧
      allIccLe (gNoSink 16 7 6 1 1 (cPReg 16 2 1) [3, 5]) (gNoSink 16 7 6 1 1 (cPReg 16 2 0) [3, 5]) 6 1 = true) ∧
    (gNoSink 16 7 7 1 1 (cPReg 16 2 1) [3, 5] 1 ≤ 2 * (cPMin 16 1 7 - 1 + 1 - 1) ∧
      allIccLe (gNoSink 16 7 7 1 1 (cPReg 16 2 1) [3, 5]) (gNoSink 16 7 7 1 1 (cPFan 16 2 0) [3, 5]) 6 1 = true ∧
      allIccLe (gNoSink 16 7 7 1 1 (cPReg 16 2 1) [3, 5]) (gNoSink 16 7 7 1 1 (cPReg 16 2 0) [3, 5]) 6 1 = true) := by
  decide +kernel

/-- Discharges the Sink-in-`N` (`peel = 0`) subbranch of any Weapon 6D leaf (`q ∈ {12, 14, 16, 18}`). -/
private theorem close_w6d_sink_branch {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift k ck hWs bs : ℕ} {dss : List ℕ}
    (hq9 : 9 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1) (hk2 : 2 ≤ k) (hk_eq : k = q / 2 - 1)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfl : FloorT2 D V q 2 (q / 2) (k + 1))
    (hL1ne : (L 1).Nonempty)
    (hIH_L : ∀ j, 1 ≤ j → j ≤ k → (q + 1) * j - shift - fanCap D V q shift (q / 2) L j ≤ ((Icc 1 j).biUnion L).card)
    (hck_eq : fanCap D V q shift (q / 2) L k = ck)
    (hcf_k1 : completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) = ck)
    (hcf_km1 : completeFansIn D V q ((Icc 1 (k - 1)).biUnion L) = ck)
    (hU_eq : ((Icc 1 k).biUnion L).card + shift = cPMin q ck k)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hshort : (L (k + 2)).card + 1 < q + 1)
    (hsink : ∃ w0 ∈ L (k + 1), (outN D (L (k + 1)) w0).card = 0)
    (hcert : cCheckW6DSink q k ck 1 hWs bs dss = true)
    (hcap1 : gSink q (q + 1) k bs (q + 1) hWs 1 (cPReg q 2 ck) dss 1 ≤ 2 * (cPMin q ck k - 1 + hWs - 1)) :
    False := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk_half : k + 1 ≤ q - q / 2 := by omega
  obtain ⟨hhWs, hbs1, hbsq, _, hdss, minGain, hmg_le, hlt_cert⟩ := cCheckW6DSink_sound hk1 hcert
  let U := (Icc 1 k).biUnion L
  change U.card + shift = cPMin q ck k at hU_eq
  let B := (completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L)).biUnion id
  have hdisj_k : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j) :=
    fun i j hi1 hi2 hj1 hj2 hne => disj i j hi1 (by omega) hj1 (by omega) hne
  let layerOf : ℕ → ℕ := fun z =>
    if h : ∃ j ∈ Icc 1 k, z ∈ L j then Classical.choose h else k
  have hlayerOf : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, layerOf z = j := by
    intro j hj z hz
    have hex : ∃ i ∈ Icc 1 k, z ∈ L i := ⟨j, hj, hz⟩
    dsimp only [layerOf]; rw [dite_eq_left hex]
    obtain ⟨hi, hzi⟩ := Classical.choose_spec hex
    by_contra hne
    exact disjoint_left.mp (hdisj_k _ j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz
  let useB : Bool := decide (0 < ck ∧ 2 ≤ k ∧ 0 < minGain)
  let Pz : ℕ → ℕ → ℕ := fun z =>
    truncP (if useB = true ∧ z ∈ B then cPFan q 2 (ck - 1) else cPReg q 2 ck) (pAlt q) (k - layerOf z + 2)
  have hpAlt_mono : ∀ s, pAlt q s ≤ pAlt q (s + 1) := fun s => by
    unfold pAlt
    have : (q + 1) * (s + 1) = (q + 1) * s + (q + 1) := by ring
    omega
  have hPz_mono : ∀ z ∈ U, ∀ s, Pz z s ≤ Pz z (s + 1) := fun z _ s =>
    truncP_mono _ (by split_ifs <;> [exact cPFan_mono (by omega) 2 (ck - 1); exact cPReg_mono (by omega) 2 ck]) hpAlt_mono s
  have hPz_low : ∀ z ∈ U, ∀ s, s ≤ k + 1 → Pz z s ≤ (puncture D V z s).card := by
    intro z hzU s hsk
    obtain ⟨j, hj, hz⟩ := mem_biUnion.mp hzU
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hlj := hlayerOf j hj z hz
    dsimp only [Pz]; rw [hlj]
    refine truncP_le_puncture (k := k) ?_ (fun t ht => pAlt_all_ge_9 hq9 free reg t (by omega) z (sub j hj1 (by omega) hz)) s hsk
    intro t ht _
    split_ifs with hcond
    · obtain ⟨_, hzB⟩ := hcond
      obtain ⟨N₀, hN₀mem, hzN₀⟩ := mem_biUnion.mp hzB
      obtain ⟨hN₀sub, T₀, hfan₀⟩ := mem_completeFanBasesIn.mp hN₀mem
      have hN₀UN : N₀ ⊆ (Icc 1 (k + 1)).biUnion L := hN₀sub.trans fun y hy => by
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hya⟩
      have hfc := fanCap_fanVertex_interior_le_curr (bCap := q / 2) free stepL hfan₀ hN₀UN
        hj1 hjk hz hzN₀ ht (by omega)
      rw [hcf_k1] at hfc
      exact cPFan_le_puncture_of_cap hq9 free reg (by omega) hfl hfan₀ hzN₀ (by omega) (hfc.trans (min_le_left _ _))
    · have hfc := fanCap_interior_le_curr (q := q) (bCap := q / 2) stepL hj1 hjk hz ht
      rw [hcf_k1] at hfc
      exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl (sub j hj1 (by omega) hz) (by omega)
        (hfc.trans (min_le_left _ _))
  have hdeg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  have hsum_rel := closed_layer_sink_peel0_pointwise free (by omega) hk1 hbs1 hbsq sub disj stepL hdeg
    hPz_mono hPz_low hshort hNq1 hhWs hsink hdss
  change (∑ j ∈ Icc 1 k, ∑ z ∈ L j, gSink q (q + 1) k bs (q + 1) hWs 1 (Pz z) dss j) +
    hWs * sSink q (q + 1) bs (q + 1) hWs 1 dss ≤ (U.card + hWs) * (U.card + hWs - 1) at hsum_rel
  let gR := gSink q (q + 1) k bs (q + 1) hWs 1 (cPReg q 2 ck) dss
  let gF := gSink q (q + 1) k bs (q + 1) hWs 1 (cPFan q 2 (ck - 1)) dss
  have hPpref_sh : ∀ j, 1 ≤ j → j ≤ k →
      (if j = 0 then 0 else cPMin q ck j - shift) ≤ ((Icc 1 j).biUnion L).card := by
    intro j hj1 hjk
    rw [ite_eq_right (by omega : j ≠ 0), cPMin_pos q ck j hj1]
    have h1 := hIH_L j hj1 hjk
    have hfc1 : fanCap D V q shift (q / 2) L j ≤ ck := hck_eq ▸ fanCap_mono hjk
    have hfc2 : fanCap D V q shift (q / 2) L j ≤ j / 2 :=
      (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift) (bCap := q / 2) (L := L) (s := j)).trans
        (by omega)
    have : fanCap D V q shift (q / 2) L j ≤ min ck (j / 2) := le_min hfc1 hfc2
    omega
  have hPsh_mono : ∀ j, 1 ≤ j → j < k →
      (if j = 0 then 0 else cPMin q ck j - shift) ≤ (if j + 1 = 0 then 0 else cPMin q ck (j + 1) - shift) :=
    fun j hj1 _ => by
      rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j + 1 ≠ 0)]
      exact Nat.sub_le_sub_right (cPMin_mono q ck j) shift
  have hgR_anti : ∀ j, 1 ≤ j → j < k → gR (j + 1) ≤ gR j := fun j _ _ =>
    gSink_antitone_j (cPReg_mono (by omega) 2 ck) (by omega) (by omega)
  have hdiff := sum_layer_diff_lower_of_prefix hk1 hdisj_k rfl hPsh_mono hgR_anti hPpref_sh
  change (∑ j ∈ Icc 1 k,
      ((if j = 0 then 0 else cPMin q ck j - shift) -
       (if j - 1 = 0 then 0 else cPMin q ck (j - 1) - shift)) * gR j) +
    (U.card - (if k = 0 then 0 else cPMin q ck k - shift)) * gR k ≤
    ∑ j ∈ Icc 1 k, (L j).card * gR j at hdiff
  have hx0_sub : U.card - (if k = 0 then 0 else cPMin q ck k - shift) = 0 := by
    rw [ite_eq_right (by omega : k ≠ 0)]
    have := cPMin_ge_one (q := q) (ck := ck) (k := k) (by omega) hk1; omega
  rw [hx0_sub, Nat.zero_mul, Nat.add_zero] at hdiff
  obtain ⟨z₁, hz₁⟩ := hL1ne
  have hW1 : 1 ≤ U.card + hWs := by
    have : 1 ≤ U.card := card_pos.mpr ⟨z₁, mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩, hz₁⟩⟩
    omega
  have hgR1 : gR 1 ≤ 2 * (U.card + hWs - 1) := hcap1.trans (by omega)
  have hBsub : B ⊆ (Icc 1 (k - 1)).biUnion L := fun z hz => (mem_inter.mp (completeFanBasesIn_biUnion_sub hz)).1
  have hBcard : ck * (q + 1) ≤ B.card := by
    dsimp only [B]; rw [completeFanBasesIn_biUnion_card (by omega) free reg, hcf_km1, Nat.mul_comm]
  have hsum_lower : (∑ j ∈ Icc 1 k, (L j).card * gR j) +
      (if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * minGain else 0) ≤
      ∑ j ∈ Icc 1 k, ∑ z ∈ L j, gSink q (q + 1) k bs (q + 1) hWs 1 (Pz z) dss j := by
    by_cases hcond : 0 < ck ∧ 2 ≤ k ∧ 0 < minGain
    · have huB : useB = true := decide_eq_true hcond
      rw [ite_eq_left ⟨hcond.1, hcond.2.1⟩]
      exact sum_layer_boost_subset_min_gain hk1 hdisj_k hBsub hBcard
        (fun j hj z hz => by
          have hlj := hlayerOf j hj z hz
          have hcong : gSink q (q + 1) k bs (q + 1) hWs 1 (Pz z) dss j =
              gSink q (q + 1) k bs (q + 1) hWs 1 (if useB = true ∧ z ∈ B then cPFan q 2 (ck - 1) else cPReg q 2 ck) dss j :=
            gSink_congr fun s hs => by dsimp only [Pz]; rw [hlj]; exact truncP_eq_of_le _ _ hs
          rw [hcong, huB]
          by_cases hzB : z ∈ B
          · rw [ite_eq_left ⟨rfl, hzB⟩]
            obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp (hBsub hzB)
            have hij : i = j := by
              by_contra hne
              exact disjoint_left.mp (hdisj_k i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
                (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz
            have hmg := hmg_le ⟨hcond.1, hcond.2.1⟩ j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hi).2; omega)
            change minGain ≤ gF j - gR j at hmg
            change gR j ≤ gF j; omega
          · rw [ite_eq_right fun h => hzB h.2])
        (fun j hj z hz hzB => by
          have hlj := hlayerOf j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz
          have hcong : gSink q (q + 1) k bs (q + 1) hWs 1 (Pz z) dss j =
              gSink q (q + 1) k bs (q + 1) hWs 1 (if useB = true ∧ z ∈ B then cPFan q 2 (ck - 1) else cPReg q 2 ck) dss j :=
            gSink_congr fun s hs => by dsimp only [Pz]; rw [hlj]; exact truncP_eq_of_le _ _ hs
          rw [hcong, huB, ite_eq_left ⟨rfl, hzB⟩])
        (fun j hj => hmg_le ⟨hcond.1, hcond.2.1⟩ j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega))
    · have huB : useB = false := decide_eq_false hcond
      have hzero : (if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * minGain else 0) = 0 := by
        split_ifs with h1
        · have : minGain = 0 := by
            by_contra hpos; exact hcond ⟨h1.1, h1.2, by omega⟩
          rw [this, Nat.mul_zero]
        · rfl
      rw [hzero, Nat.add_zero]
      refine sum_le_sum fun j hj => ?_
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun z hz => ?_
      have hlj := hlayerOf j hj z hz
      have hcong : gSink q (q + 1) k bs (q + 1) hWs 1 (Pz z) dss j = gR j :=
        gSink_congr fun s hs => by
          dsimp only [Pz]; rw [hlj, huB, ite_eq_right fun h => Bool.false_ne_true h.1]
          exact truncP_eq_of_le _ _ hs
      rw [hcong]
  change (cPMin q ck k + hWs) * (cPMin q ck k + hWs - 1) <
    (∑ j ∈ Icc 1 k, cDPMin q ck j * gR j) +
    (if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * minGain else 0) +
    hWs * sSink q (q + 1) bs (q + 1) hWs 1 dss at hlt_cert
  simp only [cDPMin] at hlt_cert
  exact shift01_sum_contra (P₀ := cPMin q ck) (y := gR) (hW := hWs) (x := 0)
    (extra := (if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * minGain else 0) + hWs * sSink q (q + 1) bs (q + 1) hWs 1 dss)
    hk1 hshift (cPMin_zero q ck) (cPMin_ge_one (by omega) le_rfl)
    (fun j _ _ => cPMin_mono q ck j) hW1 (by omega) hgR1
    (by simp only [Nat.zero_mul, Nat.add_zero]; omega)
    (by simp only [Nat.zero_mul, Nat.add_zero]; omega)

set_option maxHeartbeats 800000 in
/-- Discharges any of the 5 standard (`i1 = 0`) Weapon 6D leaves (`q = 12 ck=0,1; q = 14 ck=0,1; q = 18 ck=1`). -/
private theorem close_w6d_std_leaf {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift k ck hWs bs hW1 b1 hW2 b2 hW3 b3 hW4 b4 hW5 b5 hW6 b6 hW7 b7 : ℕ}
    {dss ds1 ds2 ds3 ds4 ds5 ds6 ds7 : List ℕ}
    (hq9 : 9 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1) (hk2 : 2 ≤ k) (hk_eq : k = q / 2 - 1)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfl : FloorT2 D V q 2 (q / 2) (k + 1))
    (hL1ne : (L 1).Nonempty)
    (hIH_L : ∀ j, 1 ≤ j → j ≤ k → (q + 1) * j - shift - fanCap D V q shift (q / 2) L j ≤ ((Icc 1 j).biUnion L).card)
    (hck_eq : fanCap D V q shift (q / 2) L k = ck)
    (hcf_k1 : completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) = ck)
    (hcf_km1 : completeFansIn D V q ((Icc 1 (k - 1)).biUnion L) = ck)
    (hU_eq : ((Icc 1 k).biUnion L).card + shift = cPMin q ck k)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hshort : (L (k + 2)).card + 1 < q + 1)
    (hcertS : cCheckW6DSink q k ck 1 hWs bs dss = true)
    (hcapS : gSink q (q + 1) k bs (q + 1) hWs 1 (cPReg q 2 ck) dss 1 ≤ 2 * (cPMin q ck k - 1 + hWs - 1))
    (hcert1 : cCheckW6DBranch q k ck 1 hW1 b1 ds1 0 0 = true)
    (hcert2 : cCheckW6DBranch q k ck 1 hW2 b2 ds2 1 0 = true)
    (hcert3 : cCheckW6DBranch q k ck 1 hW3 b3 ds3 2 0 = true)
    (hcert4 : cCheckW6DBranch q k ck 1 hW4 b4 ds4 3 0 = true)
    (hcert5 : cCheckW6DBranch q k ck 1 hW5 b5 ds5 4 0 = true)
    (hcert6 : cCheckW6DBranch q k ck 1 hW6 b6 ds6 5 0 = true)
    (hcert7 : cCheckW6DBranch q k ck 1 hW7 b7 ds7 6 0 = true)
    (hcap1 : gNoSink q k b1 hW1 1 (cPReg q 2 ck) ds1 1 ≤ 2 * (cPMin q ck k - 1 + hW1 - 1) ∧
      (0 < ck → ∀ j ∈ Icc 1 (k - 1), gNoSink q k b1 hW1 1 (cPReg q 2 ck) ds1 j ≤ gNoSink q k b1 hW1 1 (cPFan q 2 (ck - 1)) ds1 j))
    (hcap2 : gNoSink q k b2 hW2 1 (cPReg q 2 ck) ds2 1 ≤ 2 * (cPMin q ck k - 1 + hW2 - 1) ∧
      (0 < ck → ∀ j ∈ Icc 1 (k - 1), gNoSink q k b2 hW2 1 (cPReg q 2 ck) ds2 j ≤ gNoSink q k b2 hW2 1 (cPFan q 2 (ck - 1)) ds2 j))
    (hcap3 : gNoSink q k b3 hW3 1 (cPReg q 2 ck) ds3 1 ≤ 2 * (cPMin q ck k - 1 + hW3 - 1) ∧
      (0 < ck → ∀ j ∈ Icc 1 (k - 1), gNoSink q k b3 hW3 1 (cPReg q 2 ck) ds3 j ≤ gNoSink q k b3 hW3 1 (cPFan q 2 (ck - 1)) ds3 j))
    (hcap4 : gNoSink q k b4 hW4 1 (cPReg q 2 ck) ds4 1 ≤ 2 * (cPMin q ck k - 1 + hW4 - 1) ∧
      (0 < ck → ∀ j ∈ Icc 1 (k - 1), gNoSink q k b4 hW4 1 (cPReg q 2 ck) ds4 j ≤ gNoSink q k b4 hW4 1 (cPFan q 2 (ck - 1)) ds4 j))
    (hcap5 : gNoSink q k b5 hW5 1 (cPReg q 2 ck) ds5 1 ≤ 2 * (cPMin q ck k - 1 + hW5 - 1) ∧
      (0 < ck → ∀ j ∈ Icc 1 (k - 1), gNoSink q k b5 hW5 1 (cPReg q 2 ck) ds5 j ≤ gNoSink q k b5 hW5 1 (cPFan q 2 (ck - 1)) ds5 j))
    (hcap6 : gNoSink q k b6 hW6 1 (cPReg q 2 ck) ds6 1 ≤ 2 * (cPMin q ck k - 1 + hW6 - 1) ∧
      (0 < ck → ∀ j ∈ Icc 1 (k - 1), gNoSink q k b6 hW6 1 (cPReg q 2 ck) ds6 j ≤ gNoSink q k b6 hW6 1 (cPFan q 2 (ck - 1)) ds6 j))
    (hcap7 : gNoSink q k b7 hW7 1 (cPReg q 2 ck) ds7 1 ≤ 2 * (cPMin q ck k - 1 + hW7 - 1) ∧
      (0 < ck → ∀ j ∈ Icc 1 (k - 1), gNoSink q k b7 hW7 1 (cPReg q 2 ck) ds7 j ≤ gNoSink q k b7 hW7 1 (cPFan q 2 (ck - 1)) ds7 j)) :
    False := by
  classical
  by_cases hsink : ∃ w0 ∈ L (k + 1), (outN D (L (k + 1)) w0).card = 0
  · exact close_w6d_sink_branch hq9 heven free reg hshift hk2 hk_eq sub disj stepL hfl hL1ne hIH_L
      hck_eq hcf_k1 hcf_km1 hU_eq hNq1 hshort hsink hcertS hcapS
  · clear hcertS hcapS
    revert hcert1 hcert2 hcert3 hcert4 hcert5 hcert6 hcert7 hcap1 hcap2 hcap3 hcap4 hcap5 hcap6 hcap7
    have hmin1 : ∀ x ∈ L (k + 1), 1 ≤ (outN D (L (k + 1)) x).card := fun x hx => by
      by_contra hlt
      exact hsink ⟨x, hx, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hk_half : k + 1 ≤ q - q / 2 := by omega
    have hdeg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
    let U := (Icc 1 k).biUnion L
    change U.card + shift = cPMin q ck k at hU_eq
    let B := (completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L)).biUnion id
    have hdisj_k : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j) :=
      fun i j hi1 hi2 hj1 hj2 hne => disj i j hi1 (by omega) hj1 (by omega) hne
    let layerOf : ℕ → ℕ := fun z =>
      if h : ∃ j ∈ Icc 1 k, z ∈ L j then Classical.choose h else k
    have hlayerOf : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, layerOf z = j := by
      intro j hj z hz
      have hex : ∃ i ∈ Icc 1 k, z ∈ L i := ⟨j, hj, hz⟩
      dsimp only [layerOf]; rw [dite_eq_left hex]
      obtain ⟨hi, hzi⟩ := Classical.choose_spec hex
      by_contra hne
      exact disjoint_left.mp (hdisj_k _ j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz
    have hpAlt_mono : ∀ s, pAlt q s ≤ pAlt q (s + 1) := fun s => by
      unfold pAlt
      have : (q + 1) * (s + 1) = (q + 1) * s + (q + 1) := by ring
      omega
    let P0 : ℕ → ℕ := truncP (cPReg q 2 ck) (pAlt q) 2
    have hP0_eq2 : ∀ s ≤ 2, P0 s = cPReg q 2 ck s := fun s hs => truncP_eq_of_le _ _ hs
    have hP0_mono : ∀ s, P0 s ≤ P0 (s + 1) := truncP_mono 2 (cPReg_mono (by omega) 2 ck) hpAlt_mono
    have hP0_low : ∀ u ∈ U, ∀ s, s ≤ k + 1 → P0 s ≤ (puncture D V u s).card := by
      intro u huU s hsk
      obtain ⟨j, hj, hu⟩ := mem_biUnion.mp huU
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have huV := sub j hj1 (by omega) hu
      refine truncP_le_puncture (k := k) ?_ (fun t ht => pAlt_all_ge_9 hq9 free reg t (by omega) u huV) s hsk
      intro t ht2 _
      have hfc := fanCap_interior_le_curr (q := q) (bCap := q / 2) stepL hj1 hjk hu (s := t) (by omega)
      rw [hcf_k1] at hfc
      exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl huV (by omega) (hfc.trans (min_le_left _ _))
    let Pz : ℕ → ℕ → ℕ := fun z =>
      if layerOf z = k then P0
      else truncP (if 0 < ck ∧ z ∈ B then cPFan q 2 (ck - 1) else cPReg q 2 ck) (pAlt q) (k - layerOf z + 2)
    have hPz_mono : ∀ z ∈ U, ∀ s, Pz z s ≤ Pz z (s + 1) := fun z _ s => by
      dsimp only [Pz]
      by_cases hlk : layerOf z = k
      · rw [ite_eq_left hlk]; exact hP0_mono s
      · rw [ite_eq_right hlk]
        exact truncP_mono _ (fun t => by split_ifs <;> [exact cPFan_mono (by omega) 2 (ck - 1) t; exact cPReg_mono (by omega) 2 ck t]) hpAlt_mono s
    have hPz_low : ∀ z ∈ U, ∀ s, s ≤ k + 1 → Pz z s ≤ (puncture D V z s).card := by
      intro z hzU s hsk
      obtain ⟨j, hj, hz⟩ := mem_biUnion.mp hzU
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hlj := hlayerOf j hj z hz
      dsimp only [Pz]; rw [hlj]
      by_cases hjk_eq : j = k
      · rw [ite_eq_left hjk_eq]; exact hP0_low z hzU s hsk
      · rw [ite_eq_right hjk_eq]
        refine truncP_le_puncture (k := k) ?_ (fun t ht => pAlt_all_ge_9 hq9 free reg t (by omega) z (sub j hj1 (by omega) hz)) s hsk
        intro t ht _
        split_ifs with hcond
        · obtain ⟨_, hzB⟩ := hcond
          obtain ⟨N₀, hN₀mem, hzN₀⟩ := mem_biUnion.mp hzB
          obtain ⟨hN₀sub, T₀, hfan₀⟩ := mem_completeFanBasesIn.mp hN₀mem
          have hN₀UN : N₀ ⊆ (Icc 1 (k + 1)).biUnion L := hN₀sub.trans fun y hy => by
            obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
            exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hya⟩
          have hfc := fanCap_fanVertex_interior_le_curr (bCap := q / 2) free stepL hfan₀ hN₀UN
            hj1 hjk hz hzN₀ ht (by omega)
          rw [hcf_k1] at hfc
          exact cPFan_le_puncture_of_cap hq9 free reg (by omega) hfl hfan₀ hzN₀ (by omega)
            (hfc.trans (min_le_left _ _))
        · have hfc := fanCap_interior_le_curr (q := q) (bCap := q / 2) stepL hj1 hjk hz ht
          rw [hcf_k1] at hfc
          exact cPReg_le_puncture_of_cap hq9 free reg hk_half hfl (sub j hj1 (by omega) hz) (by omega)
            (hfc.trans (min_le_left _ _))
    have hPz_Lk : ∀ u ∈ L k, Pz u = P0 := fun u hu => by
      dsimp only [Pz]; rw [hlayerOf k (mem_Icc.mpr ⟨hk1, le_rfl⟩) u hu, ite_eq_left rfl]
    have hPpref_sh : ∀ j, 1 ≤ j → j ≤ k →
        (if j = 0 then 0 else cPMin q ck j - shift) ≤ ((Icc 1 j).biUnion L).card := by
      intro j hj1 hjk
      rw [ite_eq_right (by omega : j ≠ 0), cPMin_pos q ck j hj1]
      have h1 := hIH_L j hj1 hjk
      have hfc1 : fanCap D V q shift (q / 2) L j ≤ ck := hck_eq ▸ fanCap_mono hjk
      have hfc2 : fanCap D V q shift (q / 2) L j ≤ j / 2 :=
        (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift) (bCap := q / 2) (L := L) (s := j)).trans
          (by omega)
      have : fanCap D V q shift (q / 2) L j ≤ min ck (j / 2) := le_min hfc1 hfc2
      omega
    have hPsh_mono : ∀ j, 1 ≤ j → j < k →
        (if j = 0 then 0 else cPMin q ck j - shift) ≤ (if j + 1 = 0 then 0 else cPMin q ck (j + 1) - shift) :=
      fun j hj1 _ => by
        rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j + 1 ≠ 0)]
        exact Nat.sub_le_sub_right (cPMin_mono q ck j) shift
    have hx0_sub : U.card - (if k = 0 then 0 else cPMin q ck k - shift) = 0 := by
      rw [ite_eq_right (by omega : k ≠ 0)]
      have := cPMin_ge_one (q := q) (ck := ck) (k := k) (by omega) hk1; omega
    have hBsub : B ⊆ (Icc 1 (k - 1)).biUnion L := fun z hz => (mem_inter.mp (completeFanBasesIn_biUnion_sub hz)).1
    have hBcard : ck * (q + 1) ≤ B.card := by
      dsimp only [B]; rw [completeFanBasesIn_biUnion_card (by omega) free reg, hcf_km1, Nat.mul_comm]
    obtain ⟨z₁, hz₁⟩ := hL1ne
    -- Shared helper closing any single branch `brIdx ∈ 0..6`:
    have hclose_br : ∀ (hW b mg : ℕ) (ds : List ℕ) (extra : ℕ),
        (0 < ck ∧ 2 ≤ k → ∀ j, 1 ≤ j → j < k →
          mg ≤ gNoSink q k b hW 1 (cPFan q 2 (ck - 1)) ds j - gNoSink q k b hW 1 (cPReg q 2 ck) ds j) →
        gNoSink q k b hW 1 (cPReg q 2 ck) ds 1 ≤ 2 * (cPMin q ck k - 1 + hW - 1) →
        (0 < ck → ∀ j ∈ Icc 1 (k - 1),
          gNoSink q k b hW 1 (cPReg q 2 ck) ds j ≤ gNoSink q k b hW 1 (cPFan q 2 (ck - 1)) ds j) →
        (∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b hW 1 (Pz z) ds j) + extra ≤
          (((Icc 1 k).biUnion L).card + hW) * (((Icc 1 k).biUnion L).card + hW - 1) →
        (cPMin q ck k + hW) * (cPMin q ck k + hW - 1) <
          ((∑ j ∈ Icc 1 k, cDPMin q ck j * gNoSink q k b hW 1 (cPReg q 2 ck) ds j) +
           (if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * mg else 0)) + extra →
        False := by
      intro hW b mg ds extra hmg hcap hge hup hlt
      change (∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b hW 1 (Pz z) ds j) + extra ≤
        (U.card + hW) * (U.card + hW - 1) at hup
      let gR := gNoSink q k b hW 1 (cPReg q 2 ck) ds
      let gF := gNoSink q k b hW 1 (cPFan q 2 (ck - 1)) ds
      have hUsum_lo : (∑ j ∈ Icc 1 k, (L j).card * gR j) +
          (if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * mg else 0) ≤
          ∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b hW 1 (Pz z) ds j := by
        by_cases hck_pos : 0 < ck
        · rw [ite_eq_left ⟨hck_pos, hk2⟩]
          exact sum_layer_boost_subset_min_gain hk1 hdisj_k hBsub hBcard
            (fun j hj z hz => by
              have hlj := hlayerOf j hj z hz
              by_cases hjk : j = k
              · have hcong : gNoSink q k b hW 1 (Pz z) ds j = gR j :=
                  gNoSink_congr fun s hs => by
                    dsimp only [Pz]; rw [hlj, ite_eq_left hjk]; exact hP0_eq2 s (by omega)
                rw [hcong]
              · have hcong : gNoSink q k b hW 1 (Pz z) ds j =
                    gNoSink q k b hW 1 (if 0 < ck ∧ z ∈ B then cPFan q 2 (ck - 1) else cPReg q 2 ck) ds j :=
                  gNoSink_congr fun s hs => by
                    dsimp only [Pz]; rw [hlj, ite_eq_right hjk]; exact truncP_eq_of_le _ _ hs
                rw [hcong]
                split_ifs
                · exact hge hck_pos j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
                · exact le_rfl)
            (fun j hj z hz hzB => by
              have hlj := hlayerOf j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz
              have hne : j ≠ k := by have := (mem_Icc.mp hj).2; omega
              have hcong : gNoSink q k b hW 1 (Pz z) ds j = gF j :=
                gNoSink_congr fun s hs => by
                  dsimp only [Pz]; rw [hlj, ite_eq_right hne, ite_eq_left ⟨hck_pos, hzB⟩]
                  exact truncP_eq_of_le _ _ hs
              rw [hcong])
            (fun j hj => hmg ⟨hck_pos, hk2⟩ j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega))
        · rw [ite_eq_right fun h => hck_pos h.1, Nat.add_zero]
          refine sum_le_sum fun j hj => ?_
          rw [← smul_eq_mul, ← sum_const]
          refine sum_le_sum fun z hz => ?_
          have hlj := hlayerOf j hj z hz
          have hcong : gNoSink q k b hW 1 (Pz z) ds j = gR j :=
            gNoSink_congr fun s hs => by
              dsimp only [Pz]; rw [hlj]
              by_cases hjk : j = k
              · rw [ite_eq_left hjk]; exact hP0_eq2 s (by omega)
              · rw [ite_eq_right hjk, ite_eq_right fun h => hck_pos h.1]; exact truncP_eq_of_le _ _ hs
          rw [hcong]
      have hgR_anti : ∀ j, 1 ≤ j → j < k → gR (j + 1) ≤ gR j := fun j _ _ =>
        gNoSink_antitone_j (cPReg_mono (by omega) 2 ck) (by omega) (by omega)
      have hdiff := sum_layer_diff_lower_of_prefix hk1 hdisj_k rfl hPsh_mono hgR_anti hPpref_sh
      change (∑ j ∈ Icc 1 k,
          ((if j = 0 then 0 else cPMin q ck j - shift) -
           (if j - 1 = 0 then 0 else cPMin q ck (j - 1) - shift)) * gR j) +
        (U.card - (if k = 0 then 0 else cPMin q ck k - shift)) * gR k ≤
        ∑ j ∈ Icc 1 k, (L j).card * gR j at hdiff
      rw [hx0_sub, Nat.zero_mul, Nat.add_zero] at hdiff
      have hW1 : 1 ≤ U.card + hW := by
        have : 1 ≤ U.card := card_pos.mpr ⟨z₁, mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩, hz₁⟩⟩
        omega
      have hg1 : gR 1 ≤ 2 * (U.card + hW - 1) := hcap.trans (by omega)
      change (cPMin q ck k + hW) * (cPMin q ck k + hW - 1) <
        ((∑ j ∈ Icc 1 k, cDPMin q ck j * gR j) +
         (if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * mg else 0)) + extra at hlt
      simp only [cDPMin] at hlt
      exact shift01_sum_contra (P₀ := cPMin q ck) (y := gR) (hW := hW) (x := 0)
        (extra := (if 0 < ck ∧ 2 ≤ k then ck * (q + 1) * mg else 0) + extra)
        hk1 hshift (cPMin_zero q ck) (cPMin_ge_one (by omega) le_rfl)
        (fun j _ _ => cPMin_mono q ck j) hW1 (by omega) hg1
        (by simp only [Nat.zero_mul, Nat.add_zero]; omega)
        (by simp only [Nat.zero_mul, Nat.add_zero]; omega)
    intro hcert1 hcert2 hcert3 hcert4 hcert5 hcert6 hcert7 hcap1 hcap2 hcap3 hcap4 hcap5 hcap6 hcap7
    obtain ⟨hcfg1, _, mg1, hmg1, hlt1⟩ := cCheckW6DBranch_sound hk1 hcert1
    obtain ⟨hcfg2, _, mg2, hmg2, hlt2⟩ := cCheckW6DBranch_sound hk1 hcert2
    obtain ⟨hcfg3, _, mg3, hmg3, hlt3⟩ := cCheckW6DBranch_sound hk1 hcert3
    obtain ⟨hcfg4, _, mg4, hmg4, hlt4⟩ := cCheckW6DBranch_sound hk1 hcert4
    obtain ⟨hcfg5, _, mg5, hmg5, hlt5⟩ := cCheckW6DBranch_sound hk1 hcert5
    obtain ⟨hcfg6, _, mg6, hmg6, hlt6⟩ := cCheckW6DBranch_sound hk1 hcert6
    obtain ⟨hcfg7, _, mg7, hmg7, hlt7⟩ := cCheckW6DBranch_sound hk1 hcert7
    clear hcert1 hcert2 hcert3 hcert4 hcert5 hcert6 hcert7
    have h7 := closed_layer_noSink_weapon6D_sum free (by omega) hk2 sub disj stepL hdeg
      hP0_mono hP0_low (fun u hu => hP0_low u hu 2 (by omega)) hPz_mono hPz_low hPz_Lk
      hshort le_rfl hNq1 hmin1 hcfg1 hcfg2 hcfg3 hcfg4 hcfg5 hcfg6 hcfg7
    dsimp only at h7
    rcases h7 with hb1 | hb2 | hb3 | hb4 | hb5 | hb6 | hb7
    · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt1
      exact hclose_br hW1 b1 mg1 ds1 (w6dBranchVal q k b1 hW1 1 0 P0 ds1 0) hmg1 hcap1.1 hcap1.2
        (by clear * - hb1; unfold w6dBranchVal; simp only [↓reduceIte]; omega) hlt1
    · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt2
      exact hclose_br hW2 b2 mg2 ds2 (w6dBranchVal q k b2 hW2 1 1 P0 ds2 0) hmg2 hcap2.1 hcap2.2
        (by clear * - hb2; unfold w6dBranchVal; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; omega) hlt2
    · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt3
      exact hclose_br hW3 b3 mg3 ds3 (w6dBranchVal q k b3 hW3 1 2 P0 ds3 0) hmg3 hcap3.1 hcap3.2
        (by clear * - hb3; unfold w6dBranchVal; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; omega) hlt3
    · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt4
      exact hclose_br hW4 b4 mg4 ds4 (w6dBranchVal q k b4 hW4 1 3 P0 ds4 0) hmg4 hcap4.1 hcap4.2
        (by clear * - hb4; unfold w6dBranchVal; simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; omega) hlt4
    · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt5
      exact hclose_br hW5 b5 mg5 ds5 (w6dBranchVal q k b5 hW5 1 4 P0 ds5 0) hmg5 hcap5.1 hcap5.2
        (by clear * - hb5; unfold w6dBranchVal; simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]; omega) hlt5
    · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt6
      exact hclose_br hW6 b6 mg6 ds6 (w6dBranchVal q k b6 hW6 1 5 P0 ds6 0) hmg6 hcap6.1 hcap6.2
        (by clear * - hb6; unfold w6dBranchVal; simp only [show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]; omega) hlt6
    · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt7
      exact hclose_br hW7 b7 mg7 ds7 (w6dBranchVal q k b7 hW7 1 6 P0 ds7 0) hmg7 hcap7.1 hcap7.2
        (by clear * - hb7; unfold w6dBranchVal; simp only [show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, ↓reduceIte]; omega) hlt7

set_option maxHeartbeats 800000 in
/-- Discharges the `q = 16, k = 7, ck = 1, e = 1, N = 17` `i₁`-split + Weapon 6D leaf! -/
private theorem close_w6d_q16_i1_leaf {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {shift : ℕ}
    (free : QFree D V 16)
    (reg : ∀ v ∈ V, (outN D V v).card = 17)
    (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ 9 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ 9 → 1 ≤ j → j ≤ 9 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ 8 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfl : FloorT2 D V 16 2 8 8)
    (hL1ne : (L 1).Nonempty)
    (hIH_L : ∀ j, 1 ≤ j → j ≤ 7 → 17 * j - shift - fanCap D V 16 shift 8 L j ≤ ((Icc 1 j).biUnion L).card)
    (hck_eq : fanCap D V 16 shift 8 L 7 = 1)
    (hcf_k1 : completeFansIn D V 16 ((Icc 1 8).biUnion L) = 1)
    (hcf_km1 : completeFansIn D V 16 ((Icc 1 6).biUnion L) = 1)
    (hU_eq : ((Icc 1 7).biUnion L).card + shift = cPMin 16 1 7)
    (hNq1 : (L 8).card = 17)
    (hshort : (L 9).card + 1 < 17) :
    False := by
  classical
  by_cases hsink : ∃ w0 ∈ L 8, (outN D (L 8) w0).card = 0
  · exact close_w6d_sink_branch (q := 16) (k := 7) (ck := 1) (hWs := 4) (bs := 8) (dss := [3, 4])
      (by omega) rfl free reg hshift (by omega) rfl sub disj stepL hfl hL1ne hIH_L
      hck_eq hcf_k1 hcf_km1 hU_eq hNq1 hshort hsink cert_i1_w6d_q16_i1.1 w6d_sink_caps_ok.2.2.2.2.2
  · have hmin1 : ∀ x ∈ L 8, 1 ≤ (outN D (L 8) x).card := fun x hx => by
      by_contra hlt; exact hsink ⟨x, hx, by omega⟩
    obtain ⟨N₁, T₁, A₀_full, i₁, hfan₁, _, hi₁_1, hi₁_le, hcf_prev, hN₁_ge, hT₁_sub,
      hT₁_subA, hA₀_layers, hA₀_card, hdisj_A₀_N₁, _, hcf_zero⟩ :=
      i1_split_structure (by omega) free reg stepL hcf_km1
    let U := (Icc 1 7).biUnion L
    change U.card + shift = cPMin 16 1 7 at hU_eq
    let a0Max := if i₁ + 2 < 7 then i₁ + 2 else if i₁ + 1 < 7 then i₁ + 1 else 0
    let a0Size := if i₁ + 2 < 7 then 33 else if i₁ + 1 < 7 then 16 else 0
    let A₀ : Finset ℕ := if i₁ + 2 < 7 then A₀_full else if i₁ + 1 < 7 then T₁ else ∅
    have hA₀_sub_Afull : A₀ ⊆ A₀_full := by
      dsimp only [A₀]; split_ifs
      · exact Subset.rfl
      · exact hT₁_subA
      · exact empty_subset _
    have hA₀_sub_layers : A₀ ⊆ (Icc 1 a0Max).biUnion L := by
      dsimp only [A₀, a0Max]; split_ifs
      · exact hA₀_layers
      · exact hT₁_sub
      · exact empty_subset _
    have hA₀_card_eq : A₀.card = a0Size := by
      dsimp only [A₀, a0Size]; split_ifs
      · exact hA₀_card
      · exact hfan₁.2.2.2.2.1
      · rfl
    have hN₁_sub_S : N₁ ⊆ (Icc 1 8).biUnion L := hN₁_ge.trans fun x hx => by
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega,
        by have := (mem_Icc.mp hj).2; omega⟩, hxj⟩
    have hdisj_k : ∀ i j, 1 ≤ i → i ≤ 7 → 1 ≤ j → j ≤ 7 → i ≠ j → Disjoint (L i) (L j) :=
      fun i j hi1 hi2 hj1 hj2 hne => disj i j hi1 (by omega) hj1 (by omega) hne
    let layerOf : ℕ → ℕ := fun z =>
      if h : ∃ j ∈ Icc 1 7, z ∈ L j then Classical.choose h else 7
    have hlayerOf : ∀ j ∈ Icc 1 7, ∀ z ∈ L j, layerOf z = j := by
      intro j hj z hz
      have hex : ∃ i ∈ Icc 1 7, z ∈ L i := ⟨j, hj, hz⟩
      dsimp only [layerOf]; rw [dite_eq_left hex]
      obtain ⟨hi, hzi⟩ := Classical.choose_spec hex
      by_contra hne
      exact disjoint_left.mp (hdisj_k _ j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne) hzi hz
    have hpAlt_mono : ∀ s, pAlt 16 s ≤ pAlt 16 (s + 1) := fun s => by
      unfold pAlt; omega
    let P0 : ℕ → ℕ := pAlt 16
    have hP0_eq2 : ∀ s ≤ 2, P0 s = cPReg 16 2 1 s := fun s hs => (cPReg_eq_pAlt_le_two_of_ck1 (by omega) hs).symm
    have hP0_low : ∀ u ∈ U, ∀ s, s ≤ 8 → P0 s ≤ (puncture D V u s).card := fun u huU s hs => by
      obtain ⟨j, hj, hu⟩ := mem_biUnion.mp huU
      exact pAlt_all_ge_9 (by omega) free reg s (by omega) u (sub j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hu)
    let Pz : ℕ → ℕ → ℕ := fun z =>
      if layerOf z = 7 then P0
      else truncP (if z ∈ N₁ then cPFan 16 2 0 else if z ∈ A₀ then cPReg 16 2 0 else cPReg 16 2 1)
        (pAlt 16) (7 - layerOf z + 2)
    have hPz_mono : ∀ z ∈ U, ∀ s, Pz z s ≤ Pz z (s + 1) := fun z _ s => by
      dsimp only [Pz]
      by_cases h7 : layerOf z = 7
      · rw [ite_eq_left h7]; exact hpAlt_mono s
      · rw [ite_eq_right h7]
        exact truncP_mono _ (fun t => by split_ifs <;> [exact cPFan_mono (by omega) 2 0 t; exact cPReg_mono (by omega) 2 0 t; exact cPReg_mono (by omega) 2 1 t]) hpAlt_mono s
    have hPz_low : ∀ z ∈ U, ∀ s, s ≤ 8 → Pz z s ≤ (puncture D V z s).card := by
      intro z hzU s hsk
      obtain ⟨j, hj, hz⟩ := mem_biUnion.mp hzU
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hlj := hlayerOf j hj z hz
      dsimp only [Pz]; rw [hlj]
      by_cases h7 : j = 7
      · rw [ite_eq_left h7]; exact hP0_low z hzU s hsk
      · rw [ite_eq_right h7]
        refine truncP_le_puncture (k := 7) ?_ (fun t ht => pAlt_all_ge_9 (by omega) free reg t (by omega) z (sub j hj1 (by omega) hz)) s hsk
        intro t ht _
        split_ifs with hzN hzA
        · have hfc := fanCap_fanVertex_interior_le_curr (bCap := 8) free stepL hfan₁ hN₁_sub_S
            hj1 hjk hz hzN ht (by omega)
          rw [hcf_k1, Nat.sub_self] at hfc
          exact cPFan_le_puncture_of_cap (by omega) free reg (by omega) hfl hfan₁ hzN (by omega)
            (hfc.trans (min_le_left _ _))
        · have hzAf := hA₀_sub_Afull hzA
          have hzV := sub j hj1 (by omega) hz
          refine cPReg_le_puncture_of_cap (by omega) free reg (by omega) hfl hzV (by omega) ?_
          have hsub_punc : (Icc 1 (min t 8 - 1)).biUnion (bfs D V z) ⊆ (Icc 1 8).biUnion L := by
            intro x hx
            obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
            obtain ⟨_, hms⟩ := mem_Icc.mp hm
            have hwalk : ∀ l u y w, 1 ≤ u → u + l ≤ 8 →
                y ∈ (Icc 1 u).biUnion L → Walk D V y w l → w ∈ (Icc 1 (u + l)).biUnion L := by
              intro l
              induction l with
              | zero => intro u y w _ _ hy wk; cases wk; exact hy
              | succ l ih =>
                intro u y w hu1 hul hy wk
                cases wk with
                | step hv hyv wk' =>
                  rename_i v
                  have hv_in : v ∈ (Icc 1 (u + 1)).biUnion L := by
                    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
                    obtain ⟨a', ha', hva'⟩ := mem_biUnion.mp (stepL a (mem_Icc.mp ha).1
                      (by have := (mem_Icc.mp ha).2; omega) y hya (mem_outN.mpr ⟨hv, hyv⟩))
                    exact mem_biUnion.mpr ⟨a', mem_Icc.mpr ⟨(mem_Icc.mp ha').1, by have := (mem_Icc.mp ha).2; have := (mem_Icc.mp ha').2; omega⟩, hva'⟩
                  have hres := ih (u + 1) v w (by omega) (by omega) hv_in wk'
                  rwa [show u + 1 + l = u + (l + 1) by omega] at hres
            have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
            have hxw := hwalk m j z x hj1 (by omega) hz_in (bfs_depth m x hxm)
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hxw
            exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
          have hcz := hcf_zero ((Icc 1 8).biUnion L) hN₁_sub_S hcf_k1 z hzAf (min t 8 - 1) (by omega) hsub_punc
          unfold puncture at hcz
          unfold fanCap; rw [hcz, Nat.zero_min]
        · have hfc := fanCap_interior_le_curr (q := 16) (bCap := 8) stepL hj1 hjk hz ht
          rw [hcf_k1] at hfc
          exact cPReg_le_puncture_of_cap (by omega) free reg (by omega) hfl (sub j hj1 (by omega) hz) (by omega)
            (hfc.trans (min_le_left _ _))
    have hPz_Lk : ∀ u ∈ L 7, Pz u = P0 := fun u hu => by
      dsimp only [Pz]; rw [hlayerOf 7 (mem_Icc.mpr ⟨by omega, le_rfl⟩) u hu, ite_eq_left rfl]
    have hdeg : ∀ v ∈ V, 17 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
    have hPpref_i1 : ∀ j, 1 ≤ j → j ≤ 7 →
        (if j = 0 then 0 else pI1 16 i₁ j - shift) ≤ ((Icc 1 j).biUnion L).card := by
      intro j hj1 hjk
      rw [ite_eq_right (by omega : j ≠ 0)]
      have h1 := hIH_L j hj1 hjk
      unfold pI1; rw [ite_eq_right (by omega : j ≠ 0)]
      by_cases hji : j ≤ i₁
      · rw [ite_eq_left hji]
        have hfc0 : fanCap D V 16 shift 8 L j = 0 := by
          have hsub : (Icc 1 (min j 8 - 1)).biUnion L ⊆ (Icc 1 (i₁ - 1)).biUnion L := fun x hx => by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
            exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
          have hle := card_le_card (completeFanBasesIn_mono (D := D) (V := V) (q := 16) hsub)
          have hfc := fanCap_le_completeFansIn (D := D) (V := V) (q := 16) (shift := shift) (bCap := 8) (L := L) (s := j)
          change fanCap D V 16 shift 8 L j ≤ completeFansIn D V 16 ((Icc 1 (min j 8 - 1)).biUnion L) at hfc
          change completeFansIn D V 16 ((Icc 1 (min j 8 - 1)).biUnion L) ≤ completeFansIn D V 16 ((Icc 1 (i₁ - 1)).biUnion L) at hle
          omega
        rw [hfc0, Nat.sub_zero] at h1; exact h1
      · rw [ite_eq_right hji]
        have hfc1 : fanCap D V 16 shift 8 L j ≤ 1 := hck_eq ▸ fanCap_mono hjk
        omega
    have hPi1_sh_mono : ∀ j, 1 ≤ j → j < 7 →
        (if j = 0 then 0 else pI1 16 i₁ j - shift) ≤ (if j + 1 = 0 then 0 else pI1 16 i₁ (j + 1) - shift) :=
      fun j hj1 _ => by
        rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j + 1 ≠ 0)]
        exact Nat.sub_le_sub_right (pI1_mono j hj1) shift
    have hpI1_7 : pI1 16 i₁ 7 = cPMin 16 1 7 := by rw [pI1_k (by omega), cPMin_pos 16 1 7 (by omega)]; decide
    have hx0_sub : U.card - (if (7 : ℕ) = 0 then 0 else pI1 16 i₁ 7 - shift) = 0 := by
      rw [ite_eq_right (by decide : (7 : ℕ) ≠ 0), hpI1_7]; omega
    obtain ⟨z₁, hz₁⟩ := hL1ne
    -- Shared 7-branch dispatcher for a fixed `(hW1..7, b1..7, ds1..7)` bundle at `i₁`:
    have hrun7 : ∀ (hW1 b1 hW2 b2 hW3 b3 hW4 b4 hW5 b5 hW6 b6 hW7 b7 : ℕ)
        (ds1 ds2 ds3 ds4 ds5 ds6 ds7 : List ℕ),
        cCheckW6DBranch 16 7 1 1 hW1 b1 ds1 0 i₁ = true →
        cCheckW6DBranch 16 7 1 1 hW2 b2 ds2 1 i₁ = true →
        cCheckW6DBranch 16 7 1 1 hW3 b3 ds3 2 i₁ = true →
        cCheckW6DBranch 16 7 1 1 hW4 b4 ds4 3 i₁ = true →
        cCheckW6DBranch 16 7 1 1 hW5 b5 ds5 4 i₁ = true →
        cCheckW6DBranch 16 7 1 1 hW6 b6 ds6 5 i₁ = true →
        cCheckW6DBranch 16 7 1 1 hW7 b7 ds7 6 i₁ = true →
        (gNoSink 16 7 b1 hW1 1 (cPReg 16 2 1) ds1 1 ≤ 2 * (cPMin 16 1 7 - 1 + hW1 - 1) ∧
          allIccLe (gNoSink 16 7 b1 hW1 1 (cPReg 16 2 1) ds1) (gNoSink 16 7 b1 hW1 1 (cPFan 16 2 0) ds1) 6 1 = true ∧
          allIccLe (gNoSink 16 7 b1 hW1 1 (cPReg 16 2 1) ds1) (gNoSink 16 7 b1 hW1 1 (cPReg 16 2 0) ds1) 6 1 = true) →
        (gNoSink 16 7 b2 hW2 1 (cPReg 16 2 1) ds2 1 ≤ 2 * (cPMin 16 1 7 - 1 + hW2 - 1) ∧
          allIccLe (gNoSink 16 7 b2 hW2 1 (cPReg 16 2 1) ds2) (gNoSink 16 7 b2 hW2 1 (cPFan 16 2 0) ds2) 6 1 = true ∧
          allIccLe (gNoSink 16 7 b2 hW2 1 (cPReg 16 2 1) ds2) (gNoSink 16 7 b2 hW2 1 (cPReg 16 2 0) ds2) 6 1 = true) →
        (gNoSink 16 7 b3 hW3 1 (cPReg 16 2 1) ds3 1 ≤ 2 * (cPMin 16 1 7 - 1 + hW3 - 1) ∧
          allIccLe (gNoSink 16 7 b3 hW3 1 (cPReg 16 2 1) ds3) (gNoSink 16 7 b3 hW3 1 (cPFan 16 2 0) ds3) 6 1 = true ∧
          allIccLe (gNoSink 16 7 b3 hW3 1 (cPReg 16 2 1) ds3) (gNoSink 16 7 b3 hW3 1 (cPReg 16 2 0) ds3) 6 1 = true) →
        (gNoSink 16 7 b4 hW4 1 (cPReg 16 2 1) ds4 1 ≤ 2 * (cPMin 16 1 7 - 1 + hW4 - 1) ∧
          allIccLe (gNoSink 16 7 b4 hW4 1 (cPReg 16 2 1) ds4) (gNoSink 16 7 b4 hW4 1 (cPFan 16 2 0) ds4) 6 1 = true ∧
          allIccLe (gNoSink 16 7 b4 hW4 1 (cPReg 16 2 1) ds4) (gNoSink 16 7 b4 hW4 1 (cPReg 16 2 0) ds4) 6 1 = true) →
        (gNoSink 16 7 b5 hW5 1 (cPReg 16 2 1) ds5 1 ≤ 2 * (cPMin 16 1 7 - 1 + hW5 - 1) ∧
          allIccLe (gNoSink 16 7 b5 hW5 1 (cPReg 16 2 1) ds5) (gNoSink 16 7 b5 hW5 1 (cPFan 16 2 0) ds5) 6 1 = true ∧
          allIccLe (gNoSink 16 7 b5 hW5 1 (cPReg 16 2 1) ds5) (gNoSink 16 7 b5 hW5 1 (cPReg 16 2 0) ds5) 6 1 = true) →
        (gNoSink 16 7 b6 hW6 1 (cPReg 16 2 1) ds6 1 ≤ 2 * (cPMin 16 1 7 - 1 + hW6 - 1) ∧
          allIccLe (gNoSink 16 7 b6 hW6 1 (cPReg 16 2 1) ds6) (gNoSink 16 7 b6 hW6 1 (cPFan 16 2 0) ds6) 6 1 = true ∧
          allIccLe (gNoSink 16 7 b6 hW6 1 (cPReg 16 2 1) ds6) (gNoSink 16 7 b6 hW6 1 (cPReg 16 2 0) ds6) 6 1 = true) →
        (gNoSink 16 7 b7 hW7 1 (cPReg 16 2 1) ds7 1 ≤ 2 * (cPMin 16 1 7 - 1 + hW7 - 1) ∧
          allIccLe (gNoSink 16 7 b7 hW7 1 (cPReg 16 2 1) ds7) (gNoSink 16 7 b7 hW7 1 (cPFan 16 2 0) ds7) 6 1 = true ∧
          allIccLe (gNoSink 16 7 b7 hW7 1 (cPReg 16 2 1) ds7) (gNoSink 16 7 b7 hW7 1 (cPReg 16 2 0) ds7) 6 1 = true) →
        False := by
      intro hW1 b1 hW2 b2 hW3 b3 hW4 b4 hW5 b5 hW6 b6 hW7 b7 ds1 ds2 ds3 ds4 ds5 ds6 ds7
        hc1 hc2 hc3 hc4 hc5 hc6 hc7 hp1 hp2 hp3 hp4 hp5 hp6 hp7
      obtain ⟨_, _, hcfg1, mf1, ma1, hmf1, hma1, hlt1⟩ := cCheckW6DBranch_i1_sound (by omega) (by omega) hc1
      obtain ⟨_, _, hcfg2, mf2, ma2, hmf2, hma2, hlt2⟩ := cCheckW6DBranch_i1_sound (by omega) (by omega) hc2
      obtain ⟨_, _, hcfg3, mf3, ma3, hmf3, hma3, hlt3⟩ := cCheckW6DBranch_i1_sound (by omega) (by omega) hc3
      obtain ⟨_, _, hcfg4, mf4, ma4, hmf4, hma4, hlt4⟩ := cCheckW6DBranch_i1_sound (by omega) (by omega) hc4
      obtain ⟨_, _, hcfg5, mf5, ma5, hmf5, hma5, hlt5⟩ := cCheckW6DBranch_i1_sound (by omega) (by omega) hc5
      obtain ⟨_, _, hcfg6, mf6, ma6, hmf6, hma6, hlt6⟩ := cCheckW6DBranch_i1_sound (by omega) (by omega) hc6
      obtain ⟨_, _, hcfg7, mf7, ma7, hmf7, hma7, hlt7⟩ := cCheckW6DBranch_i1_sound (by omega) (by omega) hc7
      clear hc1 hc2 hc3 hc4 hc5 hc6 hc7
      have h7 := closed_layer_noSink_weapon6D_sum free (by omega) (by omega) sub disj stepL hdeg
        hpAlt_mono hP0_low (fun u hu => hP0_low u hu 2 (by omega)) hPz_mono hPz_low hPz_Lk
        hshort le_rfl hNq1 hmin1 hcfg1 hcfg2 hcfg3 hcfg4 hcfg5 hcfg6 hcfg7
      dsimp only at h7
      have hclose_br : ∀ (hW b mf ma : ℕ) (ds : List ℕ) (extra : ℕ),
          (∀ j, i₁ ≤ j → j < 7 → mf ≤ gNoSink 16 7 b hW 1 (cPFan 16 2 0) ds j - gNoSink 16 7 b hW 1 (cPReg 16 2 1) ds j) →
          (∀ j, 1 ≤ j → j ≤ a0Max → 1 ≤ a0Max → ma ≤ gNoSink 16 7 b hW 1 (cPReg 16 2 0) ds j - gNoSink 16 7 b hW 1 (cPReg 16 2 1) ds j) →
          (gNoSink 16 7 b hW 1 (cPReg 16 2 1) ds 1 ≤ 2 * (cPMin 16 1 7 - 1 + hW - 1) ∧
            allIccLe (gNoSink 16 7 b hW 1 (cPReg 16 2 1) ds) (gNoSink 16 7 b hW 1 (cPFan 16 2 0) ds) 6 1 = true ∧
            allIccLe (gNoSink 16 7 b hW 1 (cPReg 16 2 1) ds) (gNoSink 16 7 b hW 1 (cPReg 16 2 0) ds) 6 1 = true) →
          (∑ j ∈ Icc 1 7, ∑ z ∈ L j, gNoSink 16 7 b hW 1 (Pz z) ds j) + extra ≤
            (((Icc 1 7).biUnion L).card + hW) * (((Icc 1 7).biUnion L).card + hW - 1) →
          (cPMin 16 1 7 + hW) * (cPMin 16 1 7 + hW - 1) <
            ((∑ j ∈ Icc 1 7, (if j = i₁ + 1 then 16 else 17) * gNoSink 16 7 b hW 1 (cPReg 16 2 1) ds j) +
              17 * mf + a0Size * ma) + extra →
          False := by
        intro hW b mf ma ds extra hmf hma hp hup hlt
        change (∑ j ∈ Icc 1 7, ∑ z ∈ L j, gNoSink 16 7 b hW 1 (Pz z) ds j) + extra ≤
          (U.card + hW) * (U.card + hW - 1) at hup
        let g1 := gNoSink 16 7 b hW 1 (cPReg 16 2 1) ds
        let gF := gNoSink 16 7 b hW 1 (cPFan 16 2 0) ds
        let g0 := gNoSink 16 7 b hW 1 (cPReg 16 2 0) ds
        have hsp := sum_layer_i1_split_lower (L := L) (B_fan := N₁) (A₀ := A₀)
          (k := 7) (i₁ := i₁) (a0Max := a0Max) (m1 := 17) (m2 := a0Size) (mFan := mf) (mA0 := ma)
          (f := fun j z => gNoSink 16 7 b hW 1 (Pz z) ds j) (gBase := g1) (gFan := gF) (gA0 := g0)
          hi₁_1 (by dsimp only [a0Max]; split_ifs <;> omega) hdisj_k hN₁_ge hA₀_sub_layers
          (hdisj_A₀_N₁.symm.mono Subset.rfl hA₀_sub_Afull)
          (by rw [hfan₁.2.2.2.1]) (by rw [hA₀_card_eq])
          (fun j hj z hz => by
            have hlj := hlayerOf j hj z hz
            by_cases hjk : j = 7
            · have hcong : gNoSink 16 7 b hW 1 (Pz z) ds j = g1 j :=
                gNoSink_congr fun s hs => by
                  dsimp only [Pz]; rw [hlj, ite_eq_left hjk]; exact hP0_eq2 s (by omega)
              rw [hcong]
            · have hcong : gNoSink 16 7 b hW 1 (Pz z) ds j =
                  gNoSink 16 7 b hW 1 (if z ∈ N₁ then cPFan 16 2 0 else if z ∈ A₀ then cPReg 16 2 0 else cPReg 16 2 1) ds j :=
                gNoSink_congr fun s hs => by
                  dsimp only [Pz]; rw [hlj, ite_eq_right hjk]; exact truncP_eq_of_le _ _ hs
              rw [hcong]
              split_ifs
              · exact allIccLe_sound hp.2.1 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
              · exact allIccLe_sound hp.2.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
              · exact le_rfl)
          (fun j hj z hz hzN => by
            have hlj := hlayerOf j (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, by have := (mem_Icc.mp hj).2; omega⟩) z hz
            have hne : j ≠ 7 := by have := (mem_Icc.mp hj).2; omega
            have hcong : gNoSink 16 7 b hW 1 (Pz z) ds j = gF j :=
              gNoSink_congr fun s hs => by
                dsimp only [Pz]; rw [hlj, ite_eq_right hne, ite_eq_left hzN]; exact truncP_eq_of_le _ _ hs
            rw [hcong])
          (fun j hj z hz hzA => by
            have hlj := hlayerOf j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; dsimp only [a0Max] at *; split_ifs at * <;> omega⟩) z hz
            have hne : j ≠ 7 := by have := (mem_Icc.mp hj).2; dsimp only [a0Max] at *; split_ifs at * <;> omega
            have hnotN : z ∉ N₁ := disjoint_left.mp (hdisj_A₀_N₁.mono hA₀_sub_Afull Subset.rfl) hzA
            have hcong : gNoSink 16 7 b hW 1 (Pz z) ds j = g0 j :=
              gNoSink_congr fun s hs => by
                dsimp only [Pz]; rw [hlj, ite_eq_right hne, ite_eq_right hnotN, ite_eq_left hzA]
                exact truncP_eq_of_le _ _ hs
            rw [hcong])
          (fun j hj => hmf j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega))
          (fun j hj => hma j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 (by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega))
        have hg1_anti : ∀ j, 1 ≤ j → j < 7 → g1 (j + 1) ≤ g1 j := fun j _ _ =>
          gNoSink_antitone_j (cPReg_mono (by omega) 2 1) (by omega) (by omega)
        have hdiff := sum_layer_diff_lower_of_prefix (by omega) hdisj_k rfl hPi1_sh_mono hg1_anti hPpref_i1
        change (∑ j ∈ Icc 1 7,
            ((if j = 0 then 0 else pI1 16 i₁ j - shift) -
             (if j - 1 = 0 then 0 else pI1 16 i₁ (j - 1) - shift)) * g1 j) +
          (U.card - (if (7 : ℕ) = 0 then 0 else pI1 16 i₁ 7 - shift)) * g1 7 ≤
          ∑ j ∈ Icc 1 7, (L j).card * g1 j at hdiff
        rw [hx0_sub, Nat.zero_mul, Nat.add_zero] at hdiff
        have hW1 : 1 ≤ U.card + hW := by
          have : 1 ≤ U.card := card_pos.mpr ⟨z₁, mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, hz₁⟩⟩
          omega
        have hg1_cap : g1 1 ≤ 2 * (U.card + hW - 1) := hp.1.trans (by omega)
        have hcert_eq : ∑ j ∈ Icc 1 7, (pI1 16 i₁ j - pI1 16 i₁ (j - 1)) * g1 j =
            ∑ j ∈ Icc 1 7, (if j = i₁ + 1 then 16 else 17) * g1 j :=
          sum_congr rfl fun j hj => by rw [pI1_diff hi₁_1 (mem_Icc.mp hj).1]
        change (cPMin 16 1 7 + hW) * (cPMin 16 1 7 + hW - 1) <
          ((∑ j ∈ Icc 1 7, (if j = i₁ + 1 then 16 else 17) * g1 j) +
            17 * mf + a0Size * ma) + extra at hlt
        exact shift01_sum_contra (k := 7) (P₀ := pI1 16 i₁) (y := g1) (hW := hW) (x := 0)
          (extra := 17 * mf + a0Size * ma + extra) (by omega) hshift (pI1_zero 16 i₁)
          (pI1_one_ge hi₁_1) (fun j hj1 _ => pI1_mono j hj1)
          hW1 (by omega) hg1_cap (by simp only [Nat.zero_mul, Nat.add_zero]; omega)
          (by rw [hcert_eq, hpI1_7, Nat.add_zero, Nat.zero_mul, Nat.add_zero]; omega)
      rcases h7 with hb1 | hb2 | hb3 | hb4 | hb5 | hb6 | hb7
      · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt1
        exact hclose_br hW1 b1 mf1 ma1 ds1 (w6dBranchVal 16 7 b1 hW1 1 0 P0 ds1 0) hmf1 hma1 hp1
          (by dsimp only [P0]; clear * - hb1; unfold w6dBranchVal; simp only [↓reduceIte]; omega) hlt1
      · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt2
        exact hclose_br hW2 b2 mf2 ma2 ds2 (w6dBranchVal 16 7 b2 hW2 1 1 P0 ds2 0) hmf2 hma2 hp2
          (by dsimp only [P0]; clear * - hb2; unfold w6dBranchVal; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; omega) hlt2
      · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt3
        exact hclose_br hW3 b3 mf3 ma3 ds3 (w6dBranchVal 16 7 b3 hW3 1 2 P0 ds3 0) hmf3 hma3 hp3
          (by dsimp only [P0]; clear * - hb3; unfold w6dBranchVal; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; omega) hlt3
      · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt4
        exact hclose_br hW4 b4 mf4 ma4 ds4 (w6dBranchVal 16 7 b4 hW4 1 3 P0 ds4 0) hmf4 hma4 hp4
          (by dsimp only [P0]; clear * - hb4; unfold w6dBranchVal; simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; omega) hlt4
      · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt5
        exact hclose_br hW5 b5 mf5 ma5 ds5 (w6dBranchVal 16 7 b5 hW5 1 4 P0 ds5 0) hmf5 hma5 hp5
          (by dsimp only [P0]; clear * - hb5; unfold w6dBranchVal; simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]; omega) hlt5
      · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt6
        exact hclose_br hW6 b6 mf6 ma6 ds6 (w6dBranchVal 16 7 b6 hW6 1 5 P0 ds6 0) hmf6 hma6 hp6
          (by dsimp only [P0]; clear * - hb6; unfold w6dBranchVal; simp only [show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]; omega) hlt6
      · rw [← w6dBranchVal_congr hP0_eq2, w6dBranchVal_eq_add] at hlt7
        exact hclose_br hW7 b7 mf7 ma7 ds7 (w6dBranchVal 16 7 b7 hW7 1 6 P0 ds7 0) hmf7 hma7 hp7
          (by dsimp only [P0]; clear * - hb7; unfold w6dBranchVal; simp only [show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, ↓reduceIte]; omega) hlt7
    rcases (by omega : i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 ∨ i₁ = 4 ∨ i₁ = 5 ∨ i₁ = 6) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrun7 4 8 4 8 4 8 4 8 4 8 4 8 4 8 [3, 4] [3, 4] [3, 4] [3, 4] [3, 4] [3, 4] [3, 4]
        cert_i1_w6d_q16_i1.2.1 cert_i1_w6d_q16_i1.2.2.1 cert_i1_w6d_q16_i1.2.2.2.1
        cert_i1_w6d_q16_i1.2.2.2.2.1 cert_i1_w6d_q16_i1.2.2.2.2.2.1 cert_i1_w6d_q16_i1.2.2.2.2.2.2.1
        cert_i1_w6d_q16_i1.2.2.2.2.2.2.2
        w6d_q16_caps_ok.1 w6d_q16_caps_ok.1 w6d_q16_caps_ok.1 w6d_q16_caps_ok.1
        w6d_q16_caps_ok.1 w6d_q16_caps_ok.1 w6d_q16_caps_ok.1
    · exact hrun7 4 8 4 8 4 8 4 8 4 8 4 8 4 8 [3, 4] [2, 4] [3, 4] [2, 4] [3, 4] [3, 4] [2, 4]
        cert_i1_w6d_q16_i2.1 cert_i1_w6d_q16_i2.2.1 cert_i1_w6d_q16_i2.2.2.1
        cert_i1_w6d_q16_i2.2.2.2.1 cert_i1_w6d_q16_i2.2.2.2.2.1 cert_i1_w6d_q16_i2.2.2.2.2.2.1
        cert_i1_w6d_q16_i2.2.2.2.2.2.2
        w6d_q16_caps_ok.1 w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.1 w6d_q16_caps_ok.2.1
        w6d_q16_caps_ok.1 w6d_q16_caps_ok.1 w6d_q16_caps_ok.2.1
    · exact hrun7 4 8 4 8 4 8 4 8 4 8 4 8 4 8 [2, 4] [2, 4] [2, 4] [2, 4] [2, 4] [2, 4] [2, 4]
        cert_i1_w6d_q16_i3.1 cert_i1_w6d_q16_i3.2.1 cert_i1_w6d_q16_i3.2.2.1
        cert_i1_w6d_q16_i3.2.2.2.1 cert_i1_w6d_q16_i3.2.2.2.2.1 cert_i1_w6d_q16_i3.2.2.2.2.2.1
        cert_i1_w6d_q16_i3.2.2.2.2.2.2
        w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.1
        w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.1
    · exact hrun7 4 8 3 8 4 8 3 8 4 8 4 8 4 8 [2, 4] [2, 4] [2, 4] [2, 4] [2, 4] [2, 4] [2, 4]
        cert_i1_w6d_q16_i4.1 cert_i1_w6d_q16_i4.2.1 cert_i1_w6d_q16_i4.2.2.1
        cert_i1_w6d_q16_i4.2.2.2.1 cert_i1_w6d_q16_i4.2.2.2.2.1 cert_i1_w6d_q16_i4.2.2.2.2.2.1
        cert_i1_w6d_q16_i4.2.2.2.2.2.2
        w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.2.1 w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.2.1
        w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.1
    · exact hrun7 4 8 3 8 4 8 3 8 4 8 4 8 4 8 [2, 4] [2, 4] [2, 4] [2, 4] [2, 4] [2, 4] [2, 4]
        cert_i1_w6d_q16_i5.1 cert_i1_w6d_q16_i5.2.1 cert_i1_w6d_q16_i5.2.2.1
        cert_i1_w6d_q16_i5.2.2.2.1 cert_i1_w6d_q16_i5.2.2.2.2.1 cert_i1_w6d_q16_i5.2.2.2.2.2.1
        cert_i1_w6d_q16_i5.2.2.2.2.2.2
        w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.2.1 w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.2.1
        w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.1 w6d_q16_caps_ok.2.1
    · exact hrun7 1 6 1 6 1 7 1 7 1 7 1 6 1 6 [3, 5] [3, 5] [3, 5] [3, 5] [3, 5] [3, 5] [3, 5]
        cert_i1_w6d_q16_i6.1 cert_i1_w6d_q16_i6.2.1 cert_i1_w6d_q16_i6.2.2.1
        cert_i1_w6d_q16_i6.2.2.2.1 cert_i1_w6d_q16_i6.2.2.2.2.1 cert_i1_w6d_q16_i6.2.2.2.2.2.1
        cert_i1_w6d_q16_i6.2.2.2.2.2.2
        w6d_q16_caps_ok.2.2.2.1 w6d_q16_caps_ok.2.2.2.1 w6d_q16_caps_ok.2.2.2.2
        w6d_q16_caps_ok.2.2.2.2 w6d_q16_caps_ok.2.2.2.2 w6d_q16_caps_ok.2.2.2.1 w6d_q16_caps_ok.2.2.2.1

set_option maxHeartbeats 800000 in
/-- Dispatches all 13 standalone special Tier 2 leaves (`cIsSpecialTier2 = true`). -/
private theorem tier2_discharge_specials {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift k dcF dc2F e x : ℕ}
    (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfl : FloorT2 D V q (cTier2Strat q) (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) (k + 1))
    (hL1ne : (L 1).Nonempty)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hIH_L : ∀ j, 1 ≤ j → j ≤ k →
      (q + 1) * j - shift -
        fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L j ≤
        ((Icc 1 j).biUnion L).card)
    (hdcF0 : dcF = 0 →
      fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L (k + 1) =
      fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L k)
    (hdc2F0 : dc2F = 0 →
      fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L (k + 2) =
      fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L (k + 1))
    (hU_eq : ((Icc 1 k).biUnion L).card + shift =
      cPMin q (fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L k) k + x)
    (hNx_eq : (L (k + 1)).card + x =
      (q + 1 - (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0) - dcF) + e)
    (hshort : (L (k + 2)).card +
      (e + ((if cTier2Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
             else if cTier2Strat q = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0) -
            (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0) + dc2F)) < q + 1)
    (hCaseA : cTier2Strat q = 2 → k = q / 2 - 1 → dcF = 0 → dc2F = 0 → q ≤ 24 →
      x = 0 → e ≤ 1 →
      completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) = completeFansIn D V q ((Icc 1 k).biUnion L))
    (hspec : cIsSpecialTier2 q k
      (fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L k)
      dcF dc2F e (L (k + 1)).card = true) :
    False := by
  unfold cIsSpecialTier2 at hspec
  simp only [beq_eq_dec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hspec
  obtain ⟨⟨hdc0, hdc20⟩, hcases⟩ := hspec
  -- Unpack each of the 13 exact concrete tuples:
  rcases hcases with (((((((((((⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩ | ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) |
    ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) |
    ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) |
    ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) |
    ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, rfl⟩, hck⟩, rfl⟩, hN⟩
  · -- 1. (12, 5, ck=0, e=1, N=13): W6D
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 13 + x = 13 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 le_rfl
    rw [hdc20] at hshort; change (L 7).card + 1 < 13 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    exact close_w6d_std_leaf (by decide) rfl free reg hshift (by decide) rfl sub disj stepL
      hfl hL1ne hIH_L hck (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN hshort
      cert_w6d_q12_ck0.1 w6d_sink_caps_ok.1
      cert_w6d_q12_ck0.2.1 cert_w6d_q12_ck0.2.2.1 cert_w6d_q12_ck0.2.2.2.1
      cert_w6d_q12_ck0.2.2.2.2.1 cert_w6d_q12_ck0.2.2.2.2.2.1 cert_w6d_q12_ck0.2.2.2.2.2.2.1
      cert_w6d_q12_ck0.2.2.2.2.2.2.2
      ⟨w6d_noSink_caps_ok.1, fun h => by omega⟩ ⟨w6d_noSink_caps_ok.2.1, fun h => by omega⟩
      ⟨w6d_noSink_caps_ok.1, fun h => by omega⟩ ⟨w6d_noSink_caps_ok.2.1, fun h => by omega⟩
      ⟨w6d_noSink_caps_ok.1, fun h => by omega⟩ ⟨w6d_noSink_caps_ok.2.1, fun h => by omega⟩
      ⟨w6d_noSink_caps_ok.2.1, fun h => by omega⟩
  · -- 2. (12, 5, ck=1, e=1, N=13): W6D
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 13 + x = 13 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 le_rfl
    rw [hdc20] at hshort; change (L 7).card + 1 < 13 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    exact close_w6d_std_leaf (by decide) rfl free reg hshift (by decide) rfl sub disj stepL
      hfl hL1ne hIH_L hck (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN hshort
      cert_w6d_q12_ck1.1 w6d_sink_caps_ok.2.1
      cert_w6d_q12_ck1.2.1 cert_w6d_q12_ck1.2.2.1 cert_w6d_q12_ck1.2.2.2.1
      cert_w6d_q12_ck1.2.2.2.2.1 cert_w6d_q12_ck1.2.2.2.2.2.1 cert_w6d_q12_ck1.2.2.2.2.2.2.1
      cert_w6d_q12_ck1.2.2.2.2.2.2.2
      ⟨w6d_noSink_caps_ok.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
  · -- 3. (14, 6, ck=0, e=1, N=15): W6D
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 15 + x = 15 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 le_rfl
    rw [hdc20] at hshort; change (L 8).card + 1 < 15 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    exact close_w6d_std_leaf (by decide) rfl free reg hshift (by decide) rfl sub disj stepL
      hfl hL1ne hIH_L hck (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN hshort
      cert_w6d_q14_ck0.1 w6d_sink_caps_ok.2.2.1
      cert_w6d_q14_ck0.2.1 cert_w6d_q14_ck0.2.2.1 cert_w6d_q14_ck0.2.2.2.1
      cert_w6d_q14_ck0.2.2.2.2.1 cert_w6d_q14_ck0.2.2.2.2.2.1 cert_w6d_q14_ck0.2.2.2.2.2.2.1
      cert_w6d_q14_ck0.2.2.2.2.2.2.2
      ⟨w6d_noSink_caps_ok.2.2.2.2.1, fun h => by omega⟩ ⟨w6d_noSink_caps_ok.2.2.2.2.2.1, fun h => by omega⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.1, fun h => by omega⟩ ⟨w6d_noSink_caps_ok.2.2.2.2.2.1, fun h => by omega⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.1, fun h => by omega⟩ ⟨w6d_noSink_caps_ok.2.2.2.2.2.1, fun h => by omega⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.1, fun h => by omega⟩
  · -- 4. (14, 6, ck=1, e=0, N=14): `i₁`-split std
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 14 + x = 14 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 (by decide)
    rw [hdc20] at hshort; change (L 8).card + 0 < 15 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    change ((Icc 1 6).biUnion L).card + shift = (14 + 1) * 6 - 1 at hU_eq
    exact close_i1Std_leaf (by decide) free reg hshift (by decide) (by decide) sub disj stepL
      hfl hL1ne noPairFan hIH_L (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN (by decide) hshort (Or.inl (by decide))
      (fun i₁ h1 h2 => i1Std_certs_q14 h1 h2)
  · -- 5. (14, 6, ck=1, e=1, N=15): W6D
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 15 + x = 15 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 le_rfl
    rw [hdc20] at hshort; change (L 8).card + 1 < 15 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    exact close_w6d_std_leaf (by decide) rfl free reg hshift (by decide) rfl sub disj stepL
      hfl hL1ne hIH_L hck (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN hshort
      cert_w6d_q14_ck1.1 w6d_sink_caps_ok.2.2.2.1
      cert_w6d_q14_ck1.2.1 cert_w6d_q14_ck1.2.2.1 cert_w6d_q14_ck1.2.2.2.1
      cert_w6d_q14_ck1.2.2.2.2.1 cert_w6d_q14_ck1.2.2.2.2.2.1 cert_w6d_q14_ck1.2.2.2.2.2.2.1
      cert_w6d_q14_ck1.2.2.2.2.2.2.2
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
  · -- 6. (16, 7, ck=1, e=0, N=16): `i₁`-split std
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 16 + x = 16 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 (by decide)
    rw [hdc20] at hshort; change (L 9).card + 0 < 17 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    change ((Icc 1 7).biUnion L).card + shift = (16 + 1) * 7 - 1 at hU_eq
    exact close_i1Std_leaf (by decide) free reg hshift (by decide) (by decide) sub disj stepL
      hfl hL1ne noPairFan hIH_L (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN (by decide) hshort (Or.inl (by decide))
      (fun i₁ h1 h2 => i1Std_certs_q16 h1 h2)
  · -- 7. (16, 7, ck=1, e=1, N=17): `i₁`-split + W6D
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 17 + x = 17 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 le_rfl
    rw [hdc20] at hshort; change (L 9).card + 1 < 17 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    exact close_w6d_q16_i1_leaf free reg hshift sub disj stepL hfl hL1ne hIH_L hck
      (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck]) hU_eq hN hshort
  · -- 8. (16, 7, ck=2, e=1, N=17): LP-dual 3-line
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 17 + x = 17 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 le_rfl
    rw [hdc20] at hshort; change (L 9).card + 1 < 17 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    exact close_dual3Line_leaf (by decide) free reg hshift (by decide) (by decide) sub disj stepL
      hfl hL1ne noPairFan hIH_L hck (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN (by decide) hshort (Or.inl (by decide)) (by decide) cert_dual_3line.1
  · -- 9. (18, 8, ck=1, e=1, N=19): W6D
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 19 + x = 19 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 le_rfl
    rw [hdc20] at hshort; change (L 10).card + 1 < 19 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    exact close_w6d_std_leaf (by decide) rfl free reg hshift (by decide) rfl sub disj stepL
      hfl hL1ne hIH_L hck (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN hshort
      cert_w6d_q18_ck1.1 w6d_sink_caps_ok.2.2.2.2.1
      cert_w6d_q18_ck1.2.1 cert_w6d_q18_ck1.2.2.1 cert_w6d_q18_ck1.2.2.2.1
      cert_w6d_q18_ck1.2.2.2.2.1 cert_w6d_q18_ck1.2.2.2.2.2.1 cert_w6d_q18_ck1.2.2.2.2.2.2.1
      cert_w6d_q18_ck1.2.2.2.2.2.2.2
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.1.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.1.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.2.2.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.2.2.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
      ⟨w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.2.2.1, fun _ j hj => allIccLe_sound w6d_noSink_caps_ok.2.2.2.2.2.2.2.2.2.2.2 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)⟩
  · -- 10. (18, 8, ck=2, e=1, N=19): LP-dual 3-line
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 19 + x = 19 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 le_rfl
    rw [hdc20] at hshort; change (L 10).card + 1 < 19 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    exact close_dual3Line_leaf (by decide) free reg hshift (by decide) (by decide) sub disj stepL
      hfl hL1ne noPairFan hIH_L hck (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN (by decide) hshort (Or.inl (by decide)) (by decide) cert_dual_3line.2.1
  · -- 11. (19, 7, ck=1, e=0, N=20): `i₁`-split std (odd `q`, `k + 2 = 9 ≤ bCap = 10`!)
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 20 + x = 20 at hNx_eq; omega
    rw [hdc20] at hshort; change (L 9).card + 0 < 20 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    change ((Icc 1 7).biUnion L).card + shift = (19 + 1) * 7 - 1 at hU_eq
    have hcf_k1 : completeFansIn D V 19 ((Icc 1 8).biUnion L) = 1 := by
      have := hcf_base.1; change completeFansIn D V 19 ((Icc 1 8).biUnion L) = _ at this; rw [this, hck]
    exact close_i1Std_leaf (by decide) free reg hshift (by decide) (by decide) sub disj stepL
      hfl hL1ne noPairFan hIH_L hcf_k1 (by rw [hcf_base.2.2, hck])
      hU_eq hN (by decide) hshort (Or.inr ⟨rfl, rfl⟩)
      (fun i₁ h1 h2 => i1Std_certs_q19 h1 h2)
  · -- 12. (20, 9, ck=2, e=1, N=21): LP-dual 3-line
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 21 + x = 21 at hNx_eq; omega
    have hcfA := hCaseA rfl rfl hdc0 hdc20 (by decide) hx0 le_rfl
    rw [hdc20] at hshort; change (L 11).card + 1 < 21 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    exact close_dual3Line_leaf (by decide) free reg hshift (by decide) (by decide) sub disj stepL
      hfl hL1ne noPairFan hIH_L hck (by rw [hcfA, hcf_base.2.1, hck]) (by rw [hcf_base.2.2, hck])
      hU_eq hN (by decide) hshort (Or.inl (by decide)) (by decide) cert_dual_3line.2.2.1
  · -- 13. (21, 8, ck=2, e=0, N=22): LP-dual 3-line (odd `q`, `k + 2 = 10 ≤ bCap = 11`!)
    have hcf_base := dcF0_dc2F0_completeFansIn_eq (by decide) hshift (by decide) (hdcF0 hdc0) (hdc2F0 hdc20)
    dsimp only at hcf_base
    have hx0 : x = 0 := by rw [hdc0, hN] at hNx_eq; change 22 + x = 22 at hNx_eq; omega
    rw [hdc20] at hshort; change (L 10).card + 0 < 22 at hshort
    rw [hck, hx0, Nat.add_zero] at hU_eq
    have hcf_k1 : completeFansIn D V 21 ((Icc 1 9).biUnion L) = 2 := by
      have := hcf_base.1; change completeFansIn D V 21 ((Icc 1 9).biUnion L) = _ at this; rw [this, hck]
    exact close_dual3Line_leaf (by decide) free reg hshift (by decide) (by decide) sub disj stepL
      hfl hL1ne noPairFan hIH_L hck hcf_k1 (by rw [hcf_base.2.2, hck])
      hU_eq hN (by decide) hshort (Or.inr ⟨rfl, rfl⟩) (by decide) cert_dual_3line.2.2.2

/-! ### 5. Tier 2 Induction, Case A/B on `W4_even`, and Unconditional All-`q` Theorem -/

set_option maxHeartbeats 800000 in
/-- Single Tier 2 inductive step `k + 1 → k + 2` for any valid layer system `(L, shift)`
when either not on `W4_even` top (`q ≤ 24`) OR Case A holds (`completeFansIn(U ∪ N) = completeFansIn(U)`). -/
private theorem tier2_step_of_caseA_or_nonTop {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift k : ℕ}
    (hlo : 9 ≤ q) (hhi : q ≤ 31) (hne30 : q ≠ 30)
    (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1) (hk1 : 1 ≤ k) (hkMax : k ≤ cTier2KMax q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfl : FloorT2 D V q (cTier2Strat q) (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) (k + 1))
    (hL1ne : (L 1).Nonempty)
    (hIH_L : ∀ j, 1 ≤ j → j ≤ k + 1 →
      (q + 1) * j - shift -
        fanCap D V q shift (if cTier2Strat q = 0 then q / 2 + 1 else q / 2) L j -
        cAVal q (cTier2Strat q) j ≤ ((Icc 1 j).biUnion L).card)
    (hCaseA : cTier2Strat q = 2 → k = q / 2 - 1 → q ≤ 24 →
      completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) = completeFansIn D V q ((Icc 1 k).biUnion L)) :
    let strat := cTier2Strat q
    let bCap := if strat = 0 then q / 2 + 1 else q / 2
    (q + 1) * (k + 2) - shift - fanCap D V q shift bCap L (k + 2) - cAVal q strat (k + 2) ≤
      ((Icc 1 (k + 2)).biUnion L).card := by
  classical
  dsimp only
  set strat := cTier2Strat q
  set b := q / 2
  set bCap := if strat = 0 then b + 1 else b
  have hstrat_def : strat = if q % 2 = 1 then 0 else if q = 10 then 1 else 2 := by
    dsimp only [strat]; unfold cTier2Strat; simp only [beq_eq_dec, decide_eq_true_eq]
  have hkMax_def : cTier2KMax q = if q = 10 then 3 else q / 2 - 1 := by
    unfold cTier2KMax; simp only [beq_eq_dec, decide_eq_true_eq]
  have hkMax_le : cTier2KMax q ≤ q / 2 - 1 := by split_ifs at hkMax_def <;> omega
  have hkbCap : k + 1 ≤ bCap := by dsimp only [bCap, b]; split_ifs at hstrat_def hkMax_def ⊢ <;> omega
  by_cases hfan : IsCompleteFan D V q (L (k + 1)) (L (k + 2))
  · -- Jump-over at complete fan `(L (k + 1), L (k + 2))` via `fanCap_jump_over_step`!
    refine fanCap_jump_over_step hk1 hshift disj (hIH_L k hk1 (by omega)) hfan ?_
    by_cases hk2b : k + 2 ≤ bCap
    · left; exact ⟨hk2b, (cAVal_mono q strat k).trans (cAVal_mono q strat (k + 1))⟩
    · right
      have hak0 : cAVal q strat k = 0 := by
        unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
        dsimp only [bCap, b] at hk2b; split_ifs at hstrat_def hkMax_def hk2b ⊢ <;> omega
      have hak2 : cAVal q strat (k + 2) = 1 := by
        unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
        dsimp only [bCap, b] at hk2b; split_ifs at hstrat_def hkMax_def hk2b ⊢ <;> omega
      omega
  · -- Non-fan step: assume floor fails at `k + 2`!
    by_contra hfail
    push Not at hfail
    let U := (Icc 1 k).biUnion L
    let N := L (k + 1)
    let T := L (k + 2)
    have hcard_split : ((Icc 1 (k + 2)).biUnion L).card = U.card + N.card + T.card := by
      have h1 : (Icc 1 (k + 2)).biUnion L = (Icc 1 (k + 1)).biUnion L ∪ T := by
        rw [show Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) by
          ext i; simp only [mem_Icc, mem_insert]; omega, biUnion_insert, union_comm]
      have h2 : (Icc 1 (k + 1)).biUnion L = U ∪ N := by
        rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
          ext i; simp only [mem_Icc, mem_insert]; omega, biUnion_insert, union_comm]
      have hd1 : Disjoint ((Icc 1 (k + 1)).biUnion L) T := disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
        exact disjoint_left.mp (disj i (k + 2) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
          (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega)) hxi hx2
      have hd2 : Disjoint U N := disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
        exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
          (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hx2
      rw [h1, card_union_of_disjoint hd1, h2, card_union_of_disjoint hd2]
    have hdeg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
    have hUN_small : U.card + N.card ≤ q * q := by
      have h1 : (q + 1) * (k + 2) ≤ (q + 1) * (q / 2 + 1) := Nat.mul_le_mul_left (q + 1) (by omega)
      have h2 : (q + 1) * (q / 2 + 1) ≤ q * q := by
        have : 2 * (q / 2) ≤ q := by omega
        nlinarith only [hlo, this]
      rw [hcard_split] at hfail; omega
    have hLj_ne : ∀ j ∈ Icc 1 (k + 2), (L j).Nonempty := fun j hj => by
      obtain ⟨hj1, hjk2⟩ := mem_Icc.mp hj
      refine layer_nonempty_of_small_biUnion free sub stepL hdeg hL1ne hj1 hjk2 ?_
      have hsub_UN : (Icc 1 (j - 1)).biUnion L ⊆ U ∪ N := fun x hx => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        by_cases hik : i ≤ k
        · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hik⟩, hxi⟩)
        · have hieq : i = k + 1 := by omega
          subst hieq
          exact mem_union_right _ hxi
      have hdisj_UN : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
        exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
          (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
      have hc := card_le_card hsub_UN
      rw [card_union_of_disjoint hdisj_UN] at hc; omega
    have hN1 : 1 ≤ N.card := card_pos.mpr (hLj_ne (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
    have hT1 : 1 ≤ T.card := card_pos.mpr (hLj_ne (k + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩))
    set ck := fanCap D V q shift bCap L k
    set ck1 := fanCap D V q shift bCap L (k + 1)
    set ck2 := fanCap D V q shift bCap L (k + 2)
    have hck_le1 : ck ≤ ck1 := fanCap_mono (by omega)
    have hck1_le2 : ck1 ≤ ck2 := fanCap_mono (by omega)
    have hck_half : ck ≤ k / 2 := (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift)
      (bCap := bCap) (L := L) (s := k)).trans (by omega)
    set dcF := if ck1 = ck then 0 else 1
    set dc2F := if ck2 = ck1 then 0 else 1
    have hdcF_le : dcF ≤ 1 := by dsimp only [dcF]; split_ifs <;> omega
    have hdc2F_le : dc2F ≤ 1 := by dsimp only [dc2F]; split_ifs <;> omega
    have hdcF0 : dcF = 0 → ck1 = ck := fun h => by
      by_contra hne; dsimp only [dcF] at h; rw [ite_eq_right hne] at h; omega
    have hdc2F0 : dc2F = 0 → ck2 = ck1 := fun h => by
      by_contra hne; dsimp only [dc2F] at h; rw [ite_eq_right hne] at h; omega
    set a1 := cAVal q strat (k + 1)
    set a2 := cAVal q strat (k + 2)
    have ha1_eq : a1 = if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0 := by
      dsimp only [a1]; change cAVal q strat (k + 1) = if strat = 2 ∧ q / 2 ≤ k + 1 then 1 else 0
      unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
      split_ifs at hstrat_def hkMax_def ⊢ <;> omega
    have ha2_eq : a2 = if cTier2Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
        else if cTier2Strat q = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0 := by
      dsimp only [a2]
      change cAVal q strat (k + 2) = if strat = 0 then (if k = q / 2 - 1 then 1 else 0)
        else if strat = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0
      unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
      split_ifs at hstrat_def hkMax_def ⊢ <;> omega
    have ha12 : a1 ≤ a2 := cAVal_mono q strat (k + 1)
    have haj0 : ∀ j, 1 ≤ j → j ≤ k → cAVal q strat j = 0 := fun j _ hjk => by
      unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]
      split_ifs at hstrat_def hkMax_def ⊢ <;> omega
    have hIH_k : ∀ j, 1 ≤ j → j ≤ k →
        (q + 1) * j - shift - fanCap D V q shift bCap L j ≤ ((Icc 1 j).biUnion L).card := fun j hj1 hjk => by
      have h := hIH_L j hj1 (by omega); rwa [haj0 j hj1 hjk, Nat.sub_zero] at h
    have hIHk1 : (q + 1) * (k + 1) - shift - ck1 - a1 ≤ U.card + N.card := by
      have h := hIH_L (k + 1) (by omega) le_rfl
      have h2 : (Icc 1 (k + 1)).biUnion L = U ∪ N := by
        rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
          ext i; simp only [mem_Icc, mem_insert]; omega, biUnion_insert, union_comm]
      have hd : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
        exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
          (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
      rw [h2, card_union_of_disjoint hd] at h; exact h
    have hcPMin_k : cPMin q ck k = (q + 1) * k - ck := by
      rw [cPMin_pos q ck k hk1, min_eq_left hck_half]
    have hUbase_ge : 1 ≤ (q + 1) * k - ck := by rw [← hcPMin_k]; exact cPMin_ge_one (by omega) hk1
    have hIH_Uk : (q + 1) * k - shift - ck ≤ U.card := hIH_k k hk1 le_rfl
    set x := U.card - ((q + 1) * k - shift - ck)
    have hU_eq : U.card + shift = cPMin q ck k + x := by
      rw [hcPMin_k]; dsimp only [x]; omega
    have hmul1 : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
    have hmul2 : (q + 1) * (k + 2) = (q + 1) * k + (q + 1) + (q + 1) := by ring
    set lb := (a2 - a1) + dc2F
    have hlb_def : lb = (a2 - a1) + dc2F := rfl
    -- Compute `(e, xPrime)` cleanly for BOTH `dcF = 0` (`xPrime = x`) and `dcF = 1` (`0 ≤ x ≤ xPrime`)!
    have hex_exP : ∃ e xPrime : ℕ,
        T.card + (e + lb) < q + 1 ∧
        e + lb ≤ q - 1 ∧
        N.card + xPrime = (q + 1 - a1 - dcF) + e ∧
        (if dcF = 1 then 0 else xPrime) ≤ x ∧ x ≤ xPrime ∧
        (dcF = 0 → xPrime = x) := by
      rw [hcard_split] at hfail
      have hck2_ge : ck1 + dc2F ≤ ck2 := by dsimp only [dc2F]; split_ifs <;> omega
      have hck1_ge : ck + dcF ≤ ck1 := by dsimp only [dcF]; split_ifs <;> omega
      have hck2_le : ck2 ≤ (k + 2) / 2 := (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift)
        (bCap := bCap) (L := L) (s := k + 2)).trans (by omega)
      have hbig : shift + ck2 + a2 ≤ (q + 1) * (k + 2) := by
        have ha2_1 := cAVal_le_one q strat (k + 2)
        have : k + 2 ≤ (q + 1) * (k + 2) := Nat.le_mul_of_pos_left _ (by omega); omega
      by_cases h0 : dcF = 0
      · have hck1_eq : ck1 = ck := hdcF0 h0
        have hNx_ge : q + 1 - a1 ≤ N.card + x := by omega
        refine ⟨N.card + x - (q + 1 - a1), x, ?_, ?_, ?_, ?_, le_rfl, fun _ => rfl⟩
        · omega
        · omega
        · rw [h0, Nat.sub_zero]; omega
        · rw [ite_eq_right (by omega : dcF ≠ 1)]
      · have h1 : dcF = 1 := by omega
        have hTlb : T.card + lb < q + 1 := by omega
        set e1 := q - T.card - lb
        have hTe1 : T.card + (e1 + lb) = q := by dsimp only [e1]; omega
        have hNx_le : N.card + x ≤ (q + 1 - a1 - 1) + e1 := by omega
        refine ⟨e1, (q + 1 - a1 - 1) + e1 - N.card, by omega, by omega, ?_, ?_, by omega, fun h => by omega⟩
        · rw [h1]; omega
        · rw [ite_eq_left h1]; exact Nat.zero_le _
    obtain ⟨e, xPrime, hshort, he_bd, hNx_eq, hxLo, hxHi, hxP0⟩ := hex_exP
    have hNq2 : N.card ≤ q * q := by
      have : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega); omega
    have hsafe : (N.card - 1) / q ≤ e + lb ∨ (e + lb = 0 ∧ N.card = q + 1) :=
      hsafe_or_of_le_q_add_one_add_e (by omega) (by omega)
    have hdis := tier2_cert_sound hlo hhi hne30 hk1 hkMax hck_half hdcF_le hdc2F_le hN1
      (by rw [← ha1_eq, ← ha2_eq]; exact he_bd)
      (by rw [← ha1_eq]; exact hNx_eq) hxLo hxHi
    by_cases hsp : cIsSpecialTier2 q k ck dcF dc2F e N.card = true
    · have hdc0_sp : dcF = 0 := by
        unfold cIsSpecialTier2 at hsp
        simp only [beq_eq_dec, Bool.and_eq_true, decide_eq_true_eq] at hsp
        exact hsp.1.1
      have hNx_x : N.card + x = (q + 1 - (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0) - dcF) + e := by
        rw [← ha1_eq, ← hxP0 hdc0_sp]; exact hNx_eq
      exact tier2_discharge_specials free reg hshift sub disj stepL hfl hL1ne hfan
        hIH_k hdcF0 hdc2F0 hU_eq hNx_x (by rw [← ha1_eq, ← ha2_eq]; exact hshort)
        (fun hs2 hkb _ _ hq24 _ _ => hCaseA hs2 hkb hq24) hsp
    · have hnotSp : cIsSpecialTier2 q k ck dcF dc2F e N.card = false := Bool.eq_false_iff.mpr hsp
      exact tier2_discharge_nonSpecial hlo free reg hshift hk1 hkMax sub disj stepL
        hfl hL1ne (fun j hj => hLj_ne j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩))
        hN1 hNq2 hfan hIH_k hdcF_le hdc2F_le hdcF0 hdc2F0 hU_eq
        (by rw [← ha1_eq, ← ha2_eq]; exact hshort)
        (by rw [← ha1_eq, ← ha2_eq]; exact hsafe)
        (fun hs2 hkb _ _ hq24 _ _ => hCaseA hs2 hkb hq24) hnotSp hdis

set_option maxHeartbeats 800000 in
/-- Top-step Case A / Case B (`B1`, `B2c`, `B2b`, `B2a`) dispatcher for `W4_even`
(`even 12 ≤ q ≤ 28`, `k = q / 2 - 1`, `s = q / 2 + 1`) feeding directly into
`even_shifted_of_fanCap_or_caseB2a`! -/
private theorem tier2_top_w4_even_step {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift : ℕ}
    (hlo : 12 ≤ q) (hhi : q ≤ 28) (heven : q % 2 = 0)
    (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ q / 2 + 1 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 + 1 → 1 ≤ j → j ≤ q / 2 + 1 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ q / 2 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfl : FloorT2 D V q 2 (q / 2) (q / 2))
    (hL1ne : (L 1).Nonempty)
    (hIH_L : ∀ j, 1 ≤ j → j ≤ q / 2 →
      (q + 1) * j - shift - fanCap D V q shift (q / 2) L j - cAVal q 2 j ≤ ((Icc 1 j).biUnion L).card) :
    (q + 1) * (q - (q / 2 - 1)) - shift - fanCap D V q shift (q / 2) L (q - (q / 2 - 1)) - 1 ≤
      ((Icc 1 (q - (q / 2 - 1))).biUnion L).card ∨
    (∃ m ≤ q / 2,
      (q + 1) * fanCap D V q shift (q / 2) L (q - (q / 2 - 1)) + (q + 1 - m) ≤
        (((Icc 1 (q / 2 - 1)).biUnion L) ∩ fanN D V q).card ∧
      (q + 1) * (q - (q / 2 - 1)) - shift - fanCap D V q shift (q / 2) L (q - (q / 2 - 1)) - 2 ≤
        ((Icc 1 (q - (q / 2 - 1))).biUnion L).card) := by
  classical
  set b := q / 2
  set k := b - 1
  have hb_def : b = q / 2 := rfl
  have hk_def : k = b - 1 := rfl
  have hst : cTier2Strat q = 2 := by
    unfold cTier2Strat; simp only [beq_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
  have hkm : cTier2KMax q = k := by
    unfold cTier2KMax; simp only [beq_eq_dec, decide_eq_true_eq]; dsimp only [k, b]; split_ifs <;> omega
  have hk2_eq : k + 2 = q - (q / 2 - 1) := by dsimp only [k, b]; omega
  have hk1_eq : k + 1 = b := by dsimp only [k, b]; omega
  have ha2_eq : cAVal q 2 (k + 2) = 1 := by
    unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; dsimp only [k, b]; split_ifs <;> omega
  by_cases hcaseA_or_hi : 26 ≤ q ∨
      completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) = completeFansIn D V q ((Icc 1 k).biUnion L)
  · left
    have hstep := tier2_step_of_caseA_or_nonTop (by omega) (by omega) (by omega) free reg hshift
      (by dsimp only [k, b]; omega) (by rw [hkm]) (by rw [hk2_eq]; exact fun i h1 h2 => sub i h1 (by omega))
      (by rw [hk2_eq]; exact fun i j h1 h2 h3 h4 => disj i j h1 (by omega) h3 (by omega))
      (by rw [hk1_eq]; exact stepL) (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0), hk1_eq]; exact hfl)
      hL1ne (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0), hk1_eq]; exact hIH_L)
      (fun _ _ hq24 => hcaseA_or_hi.resolve_left (by omega))
    dsimp only at hstep
    rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0), ha2_eq, hk2_eq] at hstep
    exact hstep
  · -- Case B (`12 ≤ q ≤ 24`, `completeFansIn(U) < completeFansIn(U ∪ N)`)!
    have hq24 : q ≤ 24 := by omega
    by_cases hstd : (q + 1) * (q - (q / 2 - 1)) - shift -
        fanCap D V q shift (q / 2) L (q - (q / 2 - 1)) - 1 ≤
        ((Icc 1 (q - (q / 2 - 1))).biUnion L).card
    · exact Or.inl hstd
    · push Not at hstd
      have hfail : ((Icc 1 (k + 2)).biUnion L).card <
          (q + 1) * (k + 2) - shift - fanCap D V q shift b L (k + 2) - 1 := by
        rwa [hk2_eq]
      have hsub_k2 : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V := fun i h1 h2 => sub i h1 (by omega)
      have hdisj_k2 : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j) :=
        fun i j h1 h2 h3 h4 => disj i j h1 (by omega) h3 (by omega)
      have hstep_k1 : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L :=
        fun i h1 h2 => stepL i h1 (by omega)
      have hnoPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)) := by
        intro hfan
        have hstep := fanCap_jump_over_step (q := q) (shift := shift) (bCap := b) (k := k)
          (L := L) (a := cAVal q 2) (by dsimp only [k, b]; omega) hshift hdisj_k2
          (hIH_L k (by dsimp only [k, b]; omega) (by dsimp only [k, b]; omega)) hfan
          (Or.inr (by
            have h0 : cAVal q 2 k = 0 := by
              unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; dsimp only [k, b]; split_ifs <;> omega
            rw [h0, ha2_eq]))
        rw [ha2_eq] at hstep; omega
      let U := (Icc 1 k).biUnion L
      let N := L (k + 1)
      let T := L (k + 2)
      have hUN_disj : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
        exact disjoint_left.mp (hdisj_k2 i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
          (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
      have hUN_eq : (Icc 1 (k + 1)).biUnion L = U ∪ N := by
        rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
          ext i; simp only [mem_Icc, mem_insert]; omega, biUnion_insert, union_comm]
      have hcard_split : ((Icc 1 (k + 2)).biUnion L).card = U.card + N.card + T.card := by
        have h1 : (Icc 1 (k + 2)).biUnion L = (Icc 1 (k + 1)).biUnion L ∪ T := by
          rw [show Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) by
            ext i; simp only [mem_Icc, mem_insert]; omega, biUnion_insert, union_comm]
        have hd1 : Disjoint ((Icc 1 (k + 1)).biUnion L) T := disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
          exact disjoint_left.mp (hdisj_k2 i (k + 2) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
            (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega)) hxi hx2
        rw [h1, card_union_of_disjoint hd1, hUN_eq, card_union_of_disjoint hUN_disj]
      have hdeg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
      have hUN_small : U.card + N.card ≤ q * q := by
        have h1 : (q + 1) * (k + 2) ≤ (q + 1) * (q / 2 + 1) := Nat.mul_le_mul_left (q + 1) (by omega)
        have h2 : (q + 1) * (q / 2 + 1) ≤ q * q := by
          have : 2 * (q / 2) ≤ q := by omega
          nlinarith only [hlo, this]
        rw [hcard_split] at hfail; omega
      have hLj_ne : ∀ j ∈ Icc 1 (k + 2), (L j).Nonempty := fun j hj => by
        obtain ⟨hj1, hjk2⟩ := mem_Icc.mp hj
        refine layer_nonempty_of_small_biUnion free hsub_k2 hstep_k1 hdeg hL1ne hj1 hjk2 ?_
        have hsub_UN : (Icc 1 (j - 1)).biUnion L ⊆ U ∪ N := fun x hx => by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
          obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
          by_cases hik : i ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hik⟩, hxi⟩)
          · have hieq : i = k + 1 := by omega
            subst hieq
            exact mem_union_right _ hxi
        have hc := card_le_card hsub_UN
        rw [card_union_of_disjoint hUN_disj] at hc; omega
      have hN1 : 1 ≤ N.card := card_pos.mpr (hLj_ne (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
      have hT1 : 1 ≤ T.card := card_pos.mpr (hLj_ne (k + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩))
      set ck := fanCap D V q shift b L k
      set ck1 := fanCap D V q shift b L (k + 1)
      set ck2 := fanCap D V q shift b L (k + 2)
      have hck_le1 : ck ≤ ck1 := fanCap_mono (by omega)
      have hck1_le2 : ck1 ≤ ck2 := fanCap_mono (by omega)
      have hck_half : ck ≤ k / 2 := (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift)
        (bCap := b) (L := L) (s := k)).trans (by omega)
      set dcF := if ck1 = ck then 0 else 1
      set dc2F := if ck2 = ck1 then 0 else 1
      have hdcF_le : dcF ≤ 1 := by dsimp only [dcF]; split_ifs <;> omega
      have hdc2F_le : dc2F ≤ 1 := by dsimp only [dc2F]; split_ifs <;> omega
      have hdcF0 : dcF = 0 → ck1 = ck := fun h => by
        by_contra hne; dsimp only [dcF] at h; rw [ite_eq_right hne] at h; omega
      have hdc2F0 : dc2F = 0 → ck2 = ck1 := fun h => by
        by_contra hne; dsimp only [dc2F] at h; rw [ite_eq_right hne] at h; omega
      have hIH_k : ∀ j, 1 ≤ j → j ≤ k →
          (q + 1) * j - shift - fanCap D V q shift b L j ≤ ((Icc 1 j).biUnion L).card := fun j hj1 hjk => by
        have h := hIH_L j hj1 (by omega)
        have haj0 : cAVal q 2 j = 0 := by
          unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; dsimp only [k, b] at hjk; split_ifs <;> omega
        rwa [haj0, Nat.sub_zero] at h
      have ha1_eq : cAVal q 2 (k + 1) = 1 := by
        unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; dsimp only [k, b]; split_ifs <;> omega
      have hIHk1 : (q + 1) * (k + 1) - shift - ck1 - 1 ≤ U.card + N.card := by
        have h := hIH_L (k + 1) (by omega) (by omega)
        rw [hUN_eq, card_union_of_disjoint hUN_disj, ha1_eq] at h; exact h
      have hcPMin_k : cPMin q ck k = (q + 1) * k - ck := by
        rw [cPMin_pos q ck k (by dsimp only [k, b]; omega), min_eq_left hck_half]
      have hUbase_ge : 1 ≤ (q + 1) * k - ck := by
        rw [← hcPMin_k]; exact cPMin_ge_one (by omega) (by dsimp only [k, b]; omega)
      have hIH_Uk : (q + 1) * k - shift - ck ≤ U.card := hIH_k k (by dsimp only [k, b]; omega) le_rfl
      set x := U.card - ((q + 1) * k - shift - ck)
      have hU_eq : U.card + shift = cPMin q ck k + x := by rw [hcPMin_k]; dsimp only [x]; omega
      have hmul1 : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
      have hmul2 : (q + 1) * (k + 2) = (q + 1) * k + (q + 1) + (q + 1) := by ring
      have hex_exP : ∃ e xPrime : ℕ,
          T.card + (e + dc2F) < q + 1 ∧
          e + dc2F ≤ q - 1 ∧
          N.card + xPrime = (q - dcF) + e ∧
          (if dcF = 1 then 0 else xPrime) ≤ x ∧ x ≤ xPrime ∧
          (dcF = 0 → xPrime = x) := by
        rw [hcard_split] at hfail
        have hck2_ge : ck1 + dc2F ≤ ck2 := by dsimp only [dc2F]; split_ifs <;> omega
        have hck1_ge : ck + dcF ≤ ck1 := by dsimp only [dcF]; split_ifs <;> omega
        have hck2_le : ck2 ≤ (k + 2) / 2 := (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift)
          (bCap := b) (L := L) (s := k + 2)).trans (by omega)
        have hbig : shift + ck2 + 1 ≤ (q + 1) * (k + 2) := by
          have : k + 2 ≤ (q + 1) * (k + 2) := Nat.le_mul_of_pos_left _ (by omega); omega
        by_cases h0 : dcF = 0
        · have hck1_eq : ck1 = ck := hdcF0 h0
          have hNx_ge : q ≤ N.card + x := by omega
          refine ⟨N.card + x - q, x, by omega, by omega, ?_, ?_, le_rfl, fun _ => rfl⟩
          · rw [h0, Nat.sub_zero]; omega
          · rw [ite_eq_right (by omega : dcF ≠ 1)]
        · have h1 : dcF = 1 := by omega
          have hTlb : T.card + dc2F < q + 1 := by omega
          set e1 := q - T.card - dc2F
          have hTe1 : T.card + (e1 + dc2F) = q := by dsimp only [e1]; omega
          have hNx_le : N.card + x ≤ (q - 1) + e1 := by omega
          refine ⟨e1, (q - 1) + e1 - N.card, by omega, by omega, ?_, ?_, by omega, fun h => by omega⟩
          · rw [h1]; omega
          · rw [ite_eq_left h1]; exact Nat.zero_le _
      obtain ⟨e, xPrime, hshort, he_bd, hNx_eq, hxLo, hxHi, hxP0⟩ := hex_exP
      have hNq2 : N.card ≤ q * q := by
        have : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega); omega
      have hsafe : (N.card - 1) / q ≤ e + dc2F ∨ (e + dc2F = 0 ∧ N.card = q + 1) :=
        hsafe_or_of_le_q_add_one_add_e (by omega) (by omega)
      have hcond1 : (if cTier2Strat q = 2 ∧ q / 2 ≤ k + 1 then 1 else 0) = 1 := by
        rw [hst, ite_eq_left ⟨rfl, by omega⟩]
      have hcond2 : (if cTier2Strat q = 0 then (if k = q / 2 - 1 then 1 else 0)
          else if cTier2Strat q = 2 then (if q / 2 ≤ k + 2 then 1 else 0) else 0) = 1 := by
        rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_left rfl, ite_eq_left (by omega)]
      -- Split on whether we are on a Case-A-dependent singleton (`dcF = dc2F = x = 0 ∧ e ≤ 1`)!
      by_cases htop : dcF = 0 ∧ dc2F = 0 ∧ x = 0 ∧ e ≤ 1
      · obtain ⟨hdc0, hdc20, hx0, he1⟩ := htop
        have hNcard_eq : N.card = q + e := by
          have := hxP0 hdc0; rw [this, hx0, hdc0, Nat.sub_zero, Nat.add_zero] at hNx_eq; exact hNx_eq
        have hNle : N.card ≤ q + 1 := by omega
        have hTle : T.card ≤ q := by omega
        have hgt_cf : completeFansIn D V q U < completeFansIn D V q (U ∪ N) := by
          have hne : completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) ≠ completeFansIn D V q U :=
            fun heq => hcaseA_or_hi (Or.inr heq)
          have hle : completeFansIn D V q U ≤ completeFansIn D V q (U ∪ N) :=
            card_le_card (completeFanBasesIn_mono subset_union_left)
          rw [hUN_eq] at hne; omega
        obtain ⟨N', T', hfan', hN'sub, _, hmN, _, _, hcap_surp⟩ :=
          caseB_extract_fan (by omega) free reg hUN_disj hgt_cf
        set m := (N' ∩ N).card
        have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv y hy => by
          obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
          obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (hstep_k1 i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
          by_cases hak : a ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)
          · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
            exact mem_union_right _ (show y ∈ L (k + 1) from haeq ▸ hya)
        have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
          obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (hstep_k1 (k + 1) (by omega) le_rfl z hz hy)
          by_cases hak : a ≤ k
          · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩))
          · by_cases hak1 : a = k + 1
            · exact mem_union_left _ (mem_union_right _ (show y ∈ L (k + 1) from hak1 ▸ hya))
            · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
              exact mem_union_right _ (show y ∈ L (k + 2) from haeq ▸ hya)
        by_cases hm_q1 : m = q + 1
        · -- Subcase B1 (`m = q + 1`)!
          have hUle : U.card ≤ (q + 1) * (q / 2 - 1) := by
            have h1 : cPMin q ck k ≤ (q + 1) * k := cPMin_le_p0 q ck k
            have h2 : (q + 1) * k = (q + 1) * (q / 2 - 1) := rfl
            omega
          exact (caseB1_impossible (by omega) free reg hclosedU hclosedN hNle hTle hnoPairFan
            hUle hfan' hm_q1).elim
        · by_cases hm_N : m = N.card
          · -- Subcase B2c (`m = N.card ≤ q`)!
            have hUV : U ⊆ V := fun v hv => by
              obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
              exact hsub_k2 i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
            have hNV : N ⊆ V := hsub_k2 (k + 1) (by omega) (by omega)
            exact (caseB2c_impossible free reg hUV hNV hUN_disj hclosedU (by omega) hUN_small
              hfan' hN'sub hm_N).elim
          · by_cases hm_hi : b + 1 ≤ m
            · -- Subcase B2b (`b + 1 ≤ m ≤ N.card - 1`): `caseB2b_zeroPeel_relV_sum` + `caseB_high_m_certs`!
              have hpAlt_mono : ∀ s, pAlt q s ≤ pAlt q (s + 1) := fun s => by
                unfold pAlt
                have : (q + 1) * (s + 1) = (q + 1) * s + (q + 1) := by ring
                omega
              obtain ⟨hB2b_sum, hB2b_cap⟩ := caseB2b_zeroPeel_relV_sum (P := pAlt q)
                (by omega) heven (by omega) free hsub_k2 hdisj_k2 hstep_k1 hdeg
                hpAlt_mono (fun v hv s hs => pAlt_all_ge_9 (by omega) free reg s (by omega) v hv)
                hNle hTle hfan' hN'sub hm_hi (by change m + 1 ≤ N.card; omega)
              let gB := gCaseB2b q k b (pAlt q)
              have hgB_anti : ∀ j, 1 ≤ j → j < k → gB (j + 1) ≤ gB j := fun j _ _ =>
                gCaseB2b_antitone_j hpAlt_mono (by omega)
              have hgB_cap : ∀ j ∈ Icc 1 k, gB j ≤ 2 * (U.card - 1) := fun j hj =>
                (gCaseB2b_antitone_j hpAlt_mono (mem_Icc.mp hj).1).trans (hB2b_cap hL1ne)
              let drop : ℕ → ℕ := fun j => if j = 0 then 0 else shift + min ck (j / 2)
              have hdrop0 : drop 0 = 0 := rfl
              have hdropMono : ∀ j, j < k → drop j ≤ drop (j + 1) := fun j _ => by
                dsimp only [drop]
                by_cases hj0 : j = 0
                · subst hj0; simp only [↓reduceIte, Nat.zero_le]
                · rw [ite_eq_right hj0, ite_eq_right (by omega)]
                  exact Nat.add_le_add_left (min_le_min_left ck (by omega)) shift
              have hdropLe : ∀ j, j ≤ k → drop j ≤ (q + 1) * j := fun j _ => by
                dsimp only [drop]; by_cases hj0 : j = 0; · subst hj0; simp only [↓reduceIte, Nat.zero_le]
                · rw [ite_eq_right hj0]; have : j ≤ (q + 1) * j := Nat.le_mul_of_pos_left j (by omega); omega
              have hdropStep : ∀ j ∈ Icc 1 k, drop j - drop (j - 1) ≤ q + 1 := fun j hj => by
                have hj1 := (mem_Icc.mp hj).1; dsimp only [drop]; rw [ite_eq_right (by omega : j ≠ 0)]; split_ifs <;> omega
              have hPpref_d : ∀ j, 1 ≤ j → j ≤ k → (q + 1) * j - drop j ≤ ((Icc 1 j).biUnion L).card := by
                intro j hj1 hjk
                dsimp only [drop]; rw [ite_eq_right (by omega : j ≠ 0)]
                have h1 := hIH_k j hj1 hjk
                have hfc1 : fanCap D V q shift b L j ≤ ck := fanCap_mono hjk
                have hfc2 : fanCap D V q shift b L j ≤ j / 2 :=
                  (fanCap_le_half (D := D) (V := V) (q := q) (shift := shift) (bCap := b) (L := L) (s := j)).trans
                    (by omega)
                have : fanCap D V q shift b L j ≤ min ck (j / 2) := le_min hfc1 hfc2
                omega
              have hPmono_d : ∀ j, 1 ≤ j → j < k → (q + 1) * j - drop j ≤ (q + 1) * (j + 1) - drop (j + 1) := by
                intro j hj1 hjk
                have h1 := hdropLe j (by omega); have h2 := hdropLe (j + 1) (by omega)
                have h3 := hdropStep (j + 1) (mem_Icc.mpr ⟨by omega, by omega⟩); rw [Nat.add_sub_cancel] at h3
                have : (q + 1) * (j + 1) = (q + 1) * j + (q + 1) := by ring
                omega
              have hdiff := sum_layer_diff_lower_of_prefix (P := fun j => (q + 1) * j - drop j) (by omega)
                (fun i j h1 h2 h3 h4 hne => hdisj_k2 i j h1 (by omega) h3 (by omega) hne)
                (by simp only [hdrop0, Nat.mul_zero, Nat.sub_zero]) hPmono_d hgB_anti hPpref_d
              change (∑ j ∈ Icc 1 k, (((q + 1) * j - drop j) - ((q + 1) * (j - 1) - drop (j - 1))) * gB j) +
                (U.card - ((q + 1) * k - drop k)) * gB k ≤ ∑ j ∈ Icc 1 k, (L j).card * gB j at hdiff
              have hdropk : drop k = shift + ck := by
                dsimp only [drop]; rw [ite_eq_right (by omega), min_eq_left hck_half]
              have hx0_d : U.card - ((q + 1) * k - drop k) = 0 := by rw [hdropk]; omega
              have hU1 : 1 ≤ U.card := by
                obtain ⟨z₁, hz₁⟩ := hL1ne
                exact card_pos.mpr ⟨z₁, mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, hz₁⟩⟩
              have hsum_d : (∑ j ∈ Icc 1 k, (((q + 1) * j - drop j) - ((q + 1) * (j - 1) - drop (j - 1))) * gB j) +
                  0 * gB k + 0 ≤ U.card * (U.card - 1) := by
                change ∑ j ∈ Icc 1 k, (L j).card * gB j ≤ U.card * (U.card - 1) at hB2b_sum
                rw [hx0_d] at hdiff; omega
              have hlift := sum_layer_drop_D_sq_reduction hU1 hdrop0 hdropMono hdropLe hdropStep hgB_cap hsum_d
              have hUk_drop : U.card + drop k = (q + 1) * k := by rw [hdropk]; omega
              rw [hUk_drop] at hlift
              have hcert := caseB_high_m_certs hlo hq24 heven
              dsimp only at hcert
              change ((q + 1) * k) * ((q + 1) * k - 1) <
                ∑ j ∈ Icc 1 k, (q + 1) * (2 * max (ellNested (q + 1) k b (q + 1) 0 0 (pAlt q) j)
                  (dpMonoSharp q b b (b + 1) (pAlt q) (k - j) - b)) at hcert
              have hgB_eq : ∑ j ∈ Icc 1 k, (q + 1) * gB j =
                  ∑ j ∈ Icc 1 k, (q + 1) * (2 * max (ellNested (q + 1) k b (q + 1) 0 0 (pAlt q) j)
                    (dpMonoSharp q b b (b + 1) (pAlt q) (k - j) - b)) :=
                sum_congr rfl fun j _ => by
                  dsimp only [gB]; unfold gCaseB2b ellNested; simp only [Nat.sub_zero]
              rw [hgB_eq, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at hlift
              omega
            · -- Subcase B2a (`1 ≤ m ≤ b`): fan surplus + `- 2` floor via `dcF = 0, dc2F = 1`!
              right
              refine ⟨m, by omega, ?_, ?_⟩
              · have hck2_le_cf : ck2 ≤ completeFansIn D V q U := by
                  have h1 : ck2 ≤ completeFansIn D V q ((Icc 1 (min (k + 2) b - 1)).biUnion L) :=
                    fanCap_le_completeFansIn
                  have hmin : min (k + 2) b - 1 = k := by omega
                  rwa [hmin] at h1
                have hmul := Nat.mul_le_mul_left (q + 1) hck2_le_cf
                rw [← hk2_eq]; exact (Nat.add_le_add_right hmul (q + 1 - m)).trans hcap_surp
              · by_contra hfail2
                push Not at hfail2
                rw [← hk2_eq] at hfail2
                -- `hfail2` gives `T.card + (e + 1) < q + 1`, matching `tier2_cert_sound` at `dcF = 0, dc2F = 1`!
                have hshort2 : T.card + (e + 1) < q + 1 := by
                  rw [hcard_split] at hfail2; have hck1_eq := hdcF0 hdc0; have hck2_eq := hdc2F0 hdc20; omega
                have he_bd2 : e + 1 ≤ q - 1 := by omega
                have hsafe2 : (N.card - 1) / q ≤ e + 1 ∨ (e + 1 = 0 ∧ N.card = q + 1) :=
                  hsafe_or_of_le_q_add_one_add_e (by omega) (by omega)
                have hdis2 := tier2_cert_sound (q := q) (k := k) (ck := ck) (dcF := 0) (dc2F := 1)
                  (e := e) (N := N.card) (xPrime := 0) (x := 0)
                  (by omega) (by omega) (by omega) (by omega) (by rw [hkm]) hck_half
                  (by decide) le_rfl hN1
                  (by rw [hcond1, hcond2, Nat.sub_self, Nat.zero_add]; exact he_bd2)
                  (by rw [hcond1, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel]; exact hNcard_eq)
                  (by decide) le_rfl
                have hnotSp2 : cIsSpecialTier2 q k ck 0 1 e N.card = false := by
                  unfold cIsSpecialTier2; rfl
                exact tier2_discharge_nonSpecial (dcF := 0) (dc2F := 1) (e := e) (x := 0)
                  (by omega) free reg hshift (by omega) (by rw [hkm])
                  hsub_k2 hdisj_k2 hstep_k1
                  (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0), hk1_eq]; exact hfl)
                  hL1ne (fun j hj => hLj_ne j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩))
                  hN1 hNq2 hnoPairFan
                  (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hIH_k)
                  (by decide) le_rfl (fun _ => by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hdcF0 hdc0) (fun h => by omega)
                  (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; rw [hx0] at hU_eq; exact hU_eq)
                  (by rw [hcond1, hcond2, Nat.sub_self, Nat.zero_add]; exact hshort2)
                  (by rw [hcond1, hcond2, Nat.sub_self, Nat.zero_add]; exact hsafe2)
                  (fun _ _ _ h1 _ _ _ => by omega)
                  (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hnotSp2)
                  (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hdis2)
      · -- Not on a Case-A singleton: `tier2_cert_sound` closes WITHOUT Case A!
        have hdis := tier2_cert_sound (q := q) (k := k) (ck := ck) (dcF := dcF) (dc2F := dc2F)
          (e := e) (N := N.card) (xPrime := xPrime) (x := x)
          (by omega) (by omega) (by omega) (by omega) (by rw [hkm]) hck_half
          hdcF_le hdc2F_le hN1
          (by rw [hcond1, hcond2, Nat.sub_self, Nat.zero_add]; exact he_bd)
          (by rw [hcond1, Nat.add_sub_cancel]; exact hNx_eq) hxLo hxHi
        have hnotSp : cIsSpecialTier2 q k ck dcF dc2F e N.card = false := by
          by_contra hsp
          have hsp' : cIsSpecialTier2 q k ck dcF dc2F e N.card = true := by
            cases h : cIsSpecialTier2 q k ck dcF dc2F e N.card <;> [exact (hsp h).elim; rfl]
          unfold cIsSpecialTier2 at hsp'
          simp only [beq_eq_dec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsp'
          obtain ⟨⟨h1, h2⟩, hcs⟩ := hsp'
          have hxP_eq := hxP0 h1
          rcases hcs with (((((((((((⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩ | ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) |
            ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) |
            ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) |
            ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) |
            ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩) | ⟨⟨⟨⟨rfl, _⟩, _⟩, rfl⟩, hN⟩ <;> omega
        exact (tier2_discharge_nonSpecial (dcF := dcF) (dc2F := dc2F) (e := e) (x := x)
          (by omega) free reg hshift (by omega) (by rw [hkm])
          hsub_k2 hdisj_k2 hstep_k1
          (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0), hk1_eq]; exact hfl)
          hL1ne (fun j hj => hLj_ne j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩))
          hN1 hNq2 hnoPairFan
          (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hIH_k)
          hdcF_le hdc2F_le
          (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hdcF0)
          (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hdc2F0)
          (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hU_eq)
          (by rw [hcond1, hcond2, Nat.sub_self, Nat.zero_add]; exact hshort)
          (by rw [hcond1, hcond2, Nat.sub_self, Nat.zero_add]; exact hsafe)
          (fun _ _ h1 h2 _ hx0 he1 => absurd ⟨h1, h2, hx0, he1⟩ htop)
          (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hnotSp)
          (by rw [hst, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]; exact hdis)).elim

set_option maxHeartbeats 800000 in
/-- **Tier 2 (`9 ≤ q ≤ 31, q ≠ 30`, Out-Regular):**
Simultaneous strong induction for `FloorT2`, followed by Case A/B top step on `W4_even` and
dispatch to `odd_tilted_of_fanCap_floor`, `even_std_of_fanCap_floor`, and
`even_shifted_of_fanCap_or_caseB2a`. -/
theorem order_gt_subdiag1_tier2 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hlo : 9 ≤ q) (hhi : q ≤ 31) (hne30 : q ≠ 30)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    q * (q + 1) < V.card := by
  classical
  set strat := cTier2Strat q
  set b := q / 2
  set bCap := if strat = 0 then b + 1 else b
  set sTarget := if strat = 2 then b else cTier2KMax q + 2
  have hstrat_def : strat = if q % 2 = 1 then 0 else if q = 10 then 1 else 2 := by
    dsimp only [strat]; unfold cTier2Strat; simp only [beq_eq_dec, decide_eq_true_eq]
  have hkMax_def : cTier2KMax q = if q = 10 then 3 else q / 2 - 1 := by
    unfold cTier2KMax; simp only [beq_eq_dec, decide_eq_true_eq]
  have hkMax_le : cTier2KMax q ≤ q / 2 - 1 := by split_ifs at hkMax_def <;> omega
  -- Simultaneous strong induction establishing `FloorT2 D V q strat bCap sMax` for all `sMax ≤ sTarget`!
  have hfl_all : ∀ sMax, sMax ≤ sTarget → FloorT2 D V q strat bCap sMax := by
    intro sMax
    induction sMax with
    | zero =>
      intro _; exact ⟨fun _ _ s h1 h2 => by omega, fun _ _ _ s h1 h2 => by omega⟩
    | succ m ih =>
      intro hm_le
      have hprev := ih (by omega)
      by_cases hm0 : m = 0
      · subst hm0
        -- `sMax = 1`
        have ha1 : cAVal q strat 1 = 0 := by
          unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
        refine ⟨fun v hv s h1 h2 => ?_, fun N₀ T₀ hfan s h1 h2 => ?_⟩
        · have hs1 : s = 1 := by omega
          subst hs1
          rw [ha1, Nat.sub_zero, puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv,
            reg v hv]
          omega
        · have hs1 : s = 1 := by omega
          subst hs1
          rw [ha1, Nat.sub_zero, Nat.sub_self]
          change (q + 1) * 1 - 1 - _ ≤ T₀.card
          rw [hfan.2.2.2.2.1]; omega
      by_cases hm1 : m = 1
      · subst hm1
        -- `sMax = 2`
        have ha2 : cAVal q strat 2 = 0 := by
          unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
        refine ⟨fun v hv s h1 h2 => ?_, fun N₀ T₀ hfan s h1 h2 => ?_⟩
        · by_cases hs1 : s ≤ 1
          · exact hprev.1 v hv s h1 hs1
          · have hs2 : s = 2 := by omega
            subst hs2
            rw [ha2, Nat.sub_zero]
            have h1c : (bfs D V v 1).card = q + 1 := by rw [bfs_one_eq_outN free (by omega) hv, reg v hv]
            have hcard2 : (puncture D V v 2).card = (bfs D V v 1).card + (bfs D V v 2).card := by
              rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
            by_cases hlt : (bfs D V v 2).card < q + 1
            · have hcf := bfs2_lt_implies_completeFan (by omega) free hv reg hlt
              have hfc1 : 1 ≤ fanCap D V q 0 bCap (bfs D V v) 2 := by
                unfold fanCap
                refine le_min ?_ (by omega)
                have hmin : min 2 bCap - 1 = 1 := by dsimp only [bCap, b]; split_ifs at hstrat_def ⊢ <;> omega
                rw [hmin, Icc_self, singleton_biUnion, bfs_one_eq_outN free (by omega) hv]
                exact card_pos.mpr ⟨outN D V v, mem_completeFanBasesIn.mpr ⟨Subset.rfl, bfs D V v 2, hcf.1⟩⟩
              rw [hcard2, h1c, hcf.2]; omega
            · rw [hcard2, h1c]; omega
        · by_cases hs1 : s ≤ 1
          · exact hprev.2 N₀ T₀ hfan s h1 hs1
          · have hs2 : s = 2 := by omega
            subst hs2
            rw [ha2, Nat.sub_zero, ← biUnion_setLayer D V T₀ 2 (by decide)]
            have hbase := setLayer_base_two (by omega) free reg hfan
            omega
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      -- `sMax = k + 2` (`1 ≤ k`, `k + 2 ≤ sTarget` ⇒ never on `W4_even` top!)
      have hk1 : 1 ≤ k := by omega
      have hkMax : k ≤ cTier2KMax q := by
        dsimp only [sTarget, b] at hm_le; split_ifs at hstrat_def hkMax_def hm_le <;> omega
      have hnotW4top : ¬ (strat = 2 ∧ k = q / 2 - 1) := by
        dsimp only [sTarget, b] at hm_le; split_ifs at hstrat_def hkMax_def hm_le <;> omega
      refine ⟨fun v hv s h1 h2 => ?_, fun N₀ T₀ hfan s h1 h2 => ?_⟩
      · by_cases hs_prev : s ≤ k + 1
        · exact hprev.1 v hv s h1 hs_prev
        · have hsk2 : s = k + 2 := by omega
          subst hsk2
          have hL1ne : (bfs D V v 1).Nonempty := by
            rw [bfs_one_eq_outN free (by omega) hv]
            exact card_pos.mp (by rw [reg v hv]; omega)
          exact tier2_step_of_caseA_or_nonTop hlo hhi hne30 free reg (shift := 0) (by decide) hk1 hkMax
            (fun i _ _ => bfs_sub hv i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
            (fun i hi1 _ x hx y hy => puncture_step (k := i) free hv (by omega)
              (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
            hprev hL1ne (fun j hj1 hjk1 => hprev.1 v hv j hj1 hjk1)
            (fun hs2 hkb _ => absurd ⟨hs2, hkb⟩ hnotW4top)
      · by_cases hs_prev : s ≤ k + 1
        · exact hprev.2 N₀ T₀ hfan s h1 hs_prev
        · have hsk2 : s = k + 2 := by omega
          subst hsk2
          have hL1ne : (setLayer D V T₀ 1).Nonempty :=
            card_pos.mp (by rw [setLayer_base_one hfan]; omega)
          have hstep := tier2_step_of_caseA_or_nonTop hlo hhi hne30 free reg (shift := 1) le_rfl hk1 hkMax
            (fun i hi1 _ => setLayer_sub hfan.2.1 i hi1)
            (fun i j hi1 _ hj1 _ hne => setLayer_disj D V T₀ i j hi1 hj1 hne)
            (fun i hi1 _ => setLayer_step i hi1)
            hprev hL1ne
            (fun j hj1 hjk1 => by rw [biUnion_setLayer D V T₀ j hj1]; exact hprev.2 N₀ T₀ hfan j hj1 hjk1)
            (fun hs2 hkb _ => absurd ⟨hs2, hkb⟩ hnotW4top)
          dsimp only at hstep
          rwa [biUnion_setLayer D V T₀ (k + 2) (by omega)] at hstep
  have hfl_top := hfl_all sTarget le_rfl
  by_cases hodd : q % 2 = 1
  · -- Odd `9..31`: `odd_tilted_of_fanCap_floor`!
    have hs0 : strat = 0 := by rw [hstrat_def, ite_eq_left hodd]
    have hbC : bCap = q / 2 + 1 := by dsimp only [bCap, b]; rw [ite_eq_left hs0]
    have hsT : sTarget = q / 2 + 1 := by dsimp only [sTarget, b]; rw [ite_eq_right (by omega), hkMax_def]; split_ifs <;> omega
    have ha1 : cAVal q strat (q / 2) = 0 := by
      rw [hs0]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
    have ha2 : cAVal q strat (q - q / 2) = 1 := by
      rw [hs0]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
    refine odd_tilted_of_fanCap_floor hlo hodd ne free reg ?_ ?_
    · intro v hv
      have h1 := hfl_top.1 v hv (q / 2) (by omega) (by omega)
      have h2 := hfl_top.1 v hv (q - q / 2) (by omega) (by omega)
      rw [hbC, ha1, Nat.sub_zero] at h1; rw [hbC, ha2] at h2
      exact ⟨h1, h2⟩
    · intro N₀ T₀ hfan
      have h1 := hfl_top.2 N₀ T₀ hfan (q / 2) (by omega) (by omega)
      have h2 := hfl_top.2 N₀ T₀ hfan (q - q / 2) (by omega) (by omega)
      rw [hbC, ha1, Nat.sub_zero] at h1; rw [hbC, ha2] at h2
      exact ⟨h1, h2⟩
  · have heven : q % 2 = 0 := by omega
    by_cases hq10 : q = 10
    · -- Even `q = 10`: `even_std_of_fanCap_floor`!
      have hs1 : strat = 1 := by rw [hstrat_def, ite_eq_right hodd, ite_eq_left hq10]
      have hbC : bCap = q / 2 := by dsimp only [bCap, b]; rw [ite_eq_right (by omega)]
      have hsT : sTarget = q / 2 := by dsimp only [sTarget, b]; rw [ite_eq_right (by omega), hkMax_def, ite_eq_left hq10]; omega
      have ha0 : cAVal q strat (q / 2) = 0 := by
        rw [hs1]; unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      refine even_std_of_fanCap_floor (by omega) heven ne free reg ?_ ?_
      · intro v hv
        have h := hfl_top.1 v hv (q / 2) (by omega) (by omega)
        rwa [hbC, ha0, Nat.sub_zero] at h
      · intro N₀ T₀ hfan
        have h := hfl_top.2 N₀ T₀ hfan (q / 2) (by omega) (by omega)
        rwa [hbC, ha0, Nat.sub_zero] at h
    · -- Even `12..28`: `tier2_top_w4_even_step` + `even_shifted_of_fanCap_or_caseB2a`!
      have hs2 : strat = 2 := by rw [hstrat_def, ite_eq_right hodd, ite_eq_right hq10]
      have hbC : bCap = q / 2 := by dsimp only [bCap, b]; rw [ite_eq_right (by omega)]
      have hsT : sTarget = q / 2 := by dsimp only [sTarget, b]; rw [ite_eq_left hs2]
      have ha_lo : cAVal q 2 (q / 2 - 1) = 0 := by
        unfold cAVal; simp only [beq_eq_dec, ble_eq_dec, decide_eq_true_eq]; split_ifs <;> omega
      have hfl_b : FloorT2 D V q 2 (q / 2) (q / 2) := by rwa [hs2, hbC, hsT] at hfl_top
      refine even_shifted_of_fanCap_or_caseB2a (by omega) heven ne free reg ?_ ?_
      · intro v hv
        have h1 := hfl_b.1 v hv (q / 2 - 1) (by omega) (by omega)
        rw [ha_lo, Nat.sub_zero] at h1
        have hL1ne : (bfs D V v 1).Nonempty := by
          rw [bfs_one_eq_outN free (by omega) hv]; exact card_pos.mp (by rw [reg v hv]; omega)
        have htop := tier2_top_w4_even_step (by omega) (by omega) heven free reg (shift := 0) (by decide)
          (fun i _ _ => bfs_sub hv i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
          (fun i hi1 _ x hx y hy => puncture_step (k := i) free hv (by omega)
            (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
          hfl_b hL1ne (fun j hj1 hjb => hfl_b.1 v hv j hj1 hjb)
        simp only [Nat.sub_zero] at htop
        exact ⟨h1, htop⟩
      · intro N₀ T₀ hfan
        have h1 := hfl_b.2 N₀ T₀ hfan (q / 2 - 1) (by omega) (by omega)
        rw [ha_lo, Nat.sub_zero, show q / 2 - 1 - 1 = q / 2 - 2 by omega] at h1
        have hL1ne : (setLayer D V T₀ 1).Nonempty := card_pos.mp (by rw [setLayer_base_one hfan]; omega)
        have htop := tier2_top_w4_even_step (by omega) (by omega) heven free reg (shift := 1) le_rfl
          (fun i hi1 _ => setLayer_sub hfan.2.1 i hi1)
          (fun i j hi1 _ hj1 _ hne => setLayer_disj D V T₀ i j hi1 hj1 hne)
          (fun i hi1 _ => setLayer_step i hi1)
          hfl_b hL1ne
          (fun j hj1 hjb => by rw [biUnion_setLayer D V T₀ j hj1]; exact hfl_b.2 N₀ T₀ hfan j hj1 hjb)
        have hpos_top : 1 ≤ q - (q / 2 - 1) := by clear * - hlo; omega
        have hpos_lo : 1 ≤ q / 2 - 1 := by clear * - hlo; omega
        have hsub_lo : q / 2 - 1 - 1 = q / 2 - 2 := by clear * - hlo; omega
        rw [biUnion_setLayer D V T₀ (q - (q / 2 - 1)) hpos_top,
          biUnion_setLayer D V T₀ (q / 2 - 1) hpos_lo, hsub_lo] at htop
        exact ⟨h1, htop⟩

/-- **Out-Regular First Subdiagonal (`9 ≤ q ≤ 87`):** Combines Tier 2 (`9..29, 31`) and
Tier 1 (`30, 32..87`). -/
theorem order_gt_subdiag1_9_87 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hlo : 9 ≤ q) (hhi : q ≤ 87)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    q * (q + 1) < V.card := by
  by_cases ht1 : 30 ≤ q ∧ q ≠ 31
  · exact order_gt_subdiag1_tier1 ht1.1 hhi ht1.2 ne free reg
  · exact order_gt_subdiag1_tier2 hlo (by omega) (by omega) ne free reg

/-- **Unconditional General `CHdegAt q (q + 1)` for `9 ≤ q ≤ 87` (NO Bi-Regularity!):**
Reduces minimum out-degree `≥ q + 1` to exact `(q + 1)`-out-regularity by thinning excess arcs. -/
theorem chdegAt_subdiag1_9_87 {q : ℕ} (hlo : 9 ≤ q) (hhi : q ≤ 87) : CHdegAt q (q + 1) := by
  intro D V ne deg free
  classical
  let chooseOut : ℕ → Finset ℕ := fun v =>
    if hv : v ∈ V then Classical.choose (exists_subset_card_eq (deg v hv)) else ∅
  have hchoose_spec : ∀ v (hv : v ∈ V), chooseOut v ⊆ outN D V v ∧ (chooseOut v).card = q + 1 := by
    intro v hv
    dsimp only [chooseOut]; rw [dite_eq_left hv]
    exact Classical.choose_spec (exists_subset_card_eq (deg v hv))
  let D' : CH.Digraph := fun u v => decide (v ∈ chooseOut u)
  have hD'sub : ∀ u v, D' u v = true → D u v = true := by
    intro u v huv
    have hv_mem : v ∈ chooseOut u := of_decide_eq_true huv
    by_cases hu : u ∈ V
    · exact (mem_outN.mp ((hchoose_spec u hu).1 hv_mem)).2
    · dsimp only [chooseOut] at hv_mem; rw [dite_eq_right hu] at hv_mem
      exact absurd hv_mem (notMem_empty v)
  have hwalk_mono : ∀ {a b m}, Walk D' V a b m → Walk D V a b m := by
    intro a b m wk
    induction wk with
    | refl u => exact .refl u
    | step hv huv _ ih => exact .step hv (hD'sub _ _ huv) ih
  have free' : QFree D' V q := fun v m hm1 hmq wk => free v m hm1 hmq (hwalk_mono wk)
  have reg' : ∀ v ∈ V, (outN D' V v).card = q + 1 := by
    intro v hv
    have heq : outN D' V v = chooseOut v := by
      ext w
      simp only [mem_outN, D', decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hw => ⟨(mem_outN.mp ((hchoose_spec v hv).1 hw)).1, hw⟩⟩
    rw [heq]
    exact (hchoose_spec v hv).2
  exact order_gt_subdiag1_9_87 hlo hhi ne free' reg'

/-- **UNCONDITIONAL ALL-`q` FIRST-SUBDIAGONAL CACCETTA–HÄGGKVIST THEOREM (`CHdegAt q (q + 1)`):**
For EVERY integer `q ≥ 1`, every nonempty `q`-free finite digraph with minimum out-degree
`≥ q + 1` has strictly more than `q * (q + 1)` vertices! -/
theorem chdegAt_subdiag1_all {q : ℕ} (hq : 1 ≤ q) : CHdegAt q (q + 1) := by
  by_cases h8 : q ≤ 8
  · exact chdegAt_r_le_9_all hq (by omega) (by omega)
  · by_cases h87 : q ≤ 87
    · exact chdegAt_subdiag1_9_87 (by omega) h87
    · by_cases h363 : q ≤ 363
      · exact chdegAt_subdiag1_88_363 (by omega) h363
      · exact chdegAt_subdiag1_ge_364 (by omega)

/-- Direct unfolded form of the unconditional all-`q` first-subdiagonal Caccetta–Häggkvist
theorem (`∀ q ≥ 1`, no regularity or bi-regularity hypothesis). -/
theorem CH_first_subdiagonal_all {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card) :
    q * (q + 1) < V.card :=
  chdegAt_subdiag1_all hq D V ne deg free

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.order_gt_subdiag1_tier1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.order_gt_subdiag1_tier1
/-- info: 'LeanCH.Subdiagonal.order_gt_subdiag1_tier2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.order_gt_subdiag1_tier2
/-- info: 'LeanCH.Subdiagonal.order_gt_subdiag1_9_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.order_gt_subdiag1_9_87
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag1_9_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag1_9_87
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag1_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag1_all
/-- info: 'LeanCH.Subdiagonal.CH_first_subdiagonal_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.CH_first_subdiagonal_all
