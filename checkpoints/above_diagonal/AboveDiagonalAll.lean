import checkpoints.above_diagonal.WideTopExcursion
import checkpoints.above_diagonal.AnalyticTail
import checkpoints.above_diagonal.FiniteCerts

/-!
# Complete Above-the-Diagonal Caccetta–Häggkvist Theorem (`checkpoints/above_diagonal/AboveDiagonalAll.lean`)

Assembles the modular stack:
- `Core` (`ch_base_zero`, `ch_base_r_le_9`, `ch_above_top_strip`, `ch_of_successors`)
- `DPFloor` + `RelV` (`checkFastEBkRelV_sound`)
- `WideTopExcursion` (`rampCheckZ_sound`, `dropZeroCheck_sound`)
- `AnalyticTail` (`ch_analytic_tail`: all `90 ≤ r ∨ r + 13 ≤ q ∨ 89 * r² < q³`; `checkDTZ_sound`)
- `FiniteCerts` (722 zero-import verified cells closing the entire remaining finite box)

into the unconditional theorem **`∀ {q r : ℕ}, r ≤ q → CHdegAt q r`** — equivalently,
every loopless digraph on `n` vertices with minimum out-degree `r ≥ 1` and `r * (r - 1) < n`
(equivalently `r ≤ ⌈n / r⌉`) has a directed cycle of length at most `⌈n / r⌉`, with ZERO open
cells anywhere on or above the diagonal `q ≥ r`!
-/

set_option linter.style.longLine false

namespace LeanCH.AboveDiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal.Certs

/-! ### 1. Exact Bridge from Pure-`Nat` `CertsDefs` to `Core`/`DPFloor`/`RelV`/`WideTopExcursion`/`AnalyticTail` -/

private theorem forceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := by
  cases x <;> rfl

private theorem forceList_eq {α : Type} : ∀ (xs : List ℕ) (f : List ℕ → α), forceList xs f = f xs
  | [], _ => rfl
  | x :: xs, f => by simp only [forceList, forceNat_eq, forceList_eq xs]

private theorem forceTbl_eq {α : Type} :
    ∀ (ts : List (ℕ × List ℕ)) (f : List (ℕ × List ℕ) → α), forceTbl ts f = f ts
  | [], _ => rfl
  | (d, xs) :: rest, f => by simp only [forceTbl, forceNat_eq, forceList_eq, forceTbl_eq rest]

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

private theorem natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  rw [ble_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · have : b ≤ a := by omega
    simp [h, this]

private theorem natMin_eq (a b : ℕ) : natMin a b = min a b := by
  unfold natMin
  rw [ble_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · have : b ≤ a := by omega
    simp [h, this]

private theorem cAllowance_eq (q j : ℕ) : cAllowance q j = allowance q j := by
  unfold cAllowance allowance
  by_cases h1 : q % 2 = 1 <;> by_cases h2 : j = q - q / 2 <;> simp [h1, h2]

private theorem cDepth_eq (q r d : ℕ) : cDepth q r d = depth q r d := by
  unfold cDepth depth; rw [natMin_eq]

private theorem cK_eq (q r : ℕ) : cK q r = K q r := by
  unfold cK K
  simp only [forceNat_eq, natMin_eq, cDepth_eq, ble_eq_decide, blt_eq_decide]
  split <;> split_ifs with h
  · rfl
  · exfalso; apply h; simp_all
  · exfalso; obtain ⟨h1, h2, h3⟩ := h; simp_all
  · rfl

private theorem cTwoPiecePenalty_eq (d R t m1 : ℕ) :
    cTwoPiecePenalty d R t m1 = twoPiecePenalty d R t m1 := rfl

private theorem cCheckDTZ_eq (q R k d t z : ℕ) : cCheckDTZ q R k d t z = checkDTZ q R k d t z := by
  unfold cCheckDTZ checkDTZ
  simp only [forceNat_eq, natMin_eq, cTwoPiecePenalty_eq, ble_eq_decide, blt_eq_decide]
  by_cases hc1 : 2 ≤ d ∧ d ≤ (q + 1) / 2 ∧ d ≤ k + 2 ∧ d < q - k ∧ 1 ≤ t ∧ t ≤ k ∧ 1 ≤ z ∧ z ≤ k
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc1
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, decide_true, and_self, ↓reduceIte]
    by_cases hc2 : 2 * R ≤ d * (q - k - d) ∧ d + R ≤ d * (q - k) ∧ 2 * R ≤ d * (q - k) - d - R
    · obtain ⟨b1, b2, b3⟩ := hc2
      simp only [b1, b2, b3, decide_true, and_self, ↓reduceIte]
      by_cases hR : R ≤ d <;> simp [hR]
    · rw [ite_eq_right hc2]
      split
      · exfalso; apply hc2; simp_all
      · rfl
  · rw [ite_eq_right hc1]
    split
    · exfalso; apply hc1; simp_all
    · rfl

private theorem cDpStep_eq (q d Mp Mc : ℕ) (t0 : Bool) : cDpStep q d Mp Mc t0 = dpStep q d Mp Mc t0 := by
  unfold cDpStep dpStep
  cases Mc with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, forceNat_eq, natMin_eq, natMax_eq,
      ble_eq_decide, blt_eq_decide]
    congr 2
    · by_cases h1 : m + 1 ≤ q * d <;> by_cases h2 : 0 < m + 1 - Mp <;> simp [h1, h2]
    · cases t0 <;> by_cases h1 : m + 1 ≤ q * d <;> by_cases h2 : Mp ≤ q * d <;> simp [h1, h2]

private theorem cDpIter_eq (q d : ℕ) :
    ∀ s Mp Mc t0, cDpIter q d s Mp Mc t0 = dpIter q d s Mp Mc t0
  | 0, _, _, _ => rfl
  | s + 1, Mp, Mc, t0 => by
    unfold cDpIter dpIter
    simp only [blt_eq_decide, forceNat_eq, cDpStep_eq]
    split <;> split_ifs with h
    · rfl
    · exfalso; apply h; simp_all
    · exfalso; obtain ⟨h1, h2⟩ := h; simp_all
    · exact cDpIter_eq q d s _ _ _

private theorem cDpRawT1_eq (q r d a jg t : ℕ) :
    cDpRawT1 q r d a jg t = dpRawT1 q r d a jg t := by
  unfold cDpRawT1 dpRawT1
  simp only [ble_eq_decide, forceNat_eq, natMax_eq, cDpStep_eq, cDpIter_eq]
  by_cases hat : a ≤ t
  · simp [hat]
  · by_cases ht1 : 1 ≤ t <;> simp [hat, ht1]

private theorem cDpTableGo_eq (q r d a jg : ℕ) :
    ∀ (rem t curMax : ℕ) (acc : List ℕ),
      acc.reverse = (List.range t).map (dpMonotoneT1 q r d a jg) →
      (t = 0 ∨ curMax = dpMonotoneT1 q r d a jg (t - 1)) →
      cDpTableGo q r d a jg rem t curMax acc =
        (List.range (t + rem)).map (dpMonotoneT1 q r d a jg) := by
  intro rem
  induction rem with
  | zero =>
    intro t curMax acc hacc _
    simpa [cDpTableGo] using hacc
  | succ rem ih =>
    intro t curMax acc hacc hcur
    unfold cDpTableGo
    simp only [forceNat_eq, natMax_eq, cDpRawT1_eq]
    cases t with
    | zero =>
      have hacc' : (dpMonotoneT1 q r d a jg 0 :: acc).reverse =
          (List.range 1).map (dpMonotoneT1 q r d a jg) := by
        rw [List.reverse_cons, hacc, List.range_succ, List.map_append, List.map_singleton]
      simpa [dpMonotoneT1, Nat.zero_add, Nat.add_comm] using
        ih 1 (dpMonotoneT1 q r d a jg 0) (dpMonotoneT1 q r d a jg 0 :: acc) hacc' (Or.inr rfl)
    | succ t' =>
      have hcur' : curMax = dpMonotoneT1 q r d a jg t' := by
        rcases hcur with h0 | h1
        · omega
        · simpa using h1
      rw [hcur']
      have hm : max (dpMonotoneT1 q r d a jg t') (dpRawT1 q r d a jg (t' + 1)) =
          dpMonotoneT1 q r d a jg (t' + 1) := rfl
      rw [hm]
      have hacc' : (dpMonotoneT1 q r d a jg (t' + 1) :: acc).reverse =
          (List.range (t' + 1 + 1)).map (dpMonotoneT1 q r d a jg) := by
        rw [List.reverse_cons, hacc, List.range_succ (n := t' + 1), List.map_append, List.map_singleton]
      have hres := ih (t' + 1 + 1) (dpMonotoneT1 q r d a jg (t' + 1))
        (dpMonotoneT1 q r d a jg (t' + 1) :: acc) hacc' (Or.inr (by simp))
      rwa [show t' + 1 + 1 + rem = t' + 1 + (rem + 1) by omega] at hres

private theorem cDpTable_eq (q r d a jg k : ℕ) :
    cDpTable q r d a jg k = (List.range k).map (dpMonotoneT1 q r d a jg) := by
  simpa [cDpTable] using cDpTableGo_eq q r d a jg k 0 0 [] rfl (Or.inl rfl)

private theorem cBillN_eq (q r loss nCard d : ℕ) : cBillN q r loss nCard d = billN q r loss nCard d := by
  unfold cBillN billN; simp only [forceNat_eq, natMax_eq]

private theorem cEllRelV_eq (r k b nCard loss j : ℕ) : cEllRelV r k b nCard loss j = ellRelV r k b nCard loss j := by
  unfold cEllRelV ellRelV
  simp only [forceNat_eq, ble_eq_decide]
  by_cases h1 : b ≤ k - j
  · simp [h1]
  · simp only [h1, decide_false, ↓reduceIte]
    by_cases h2 : k - j = b - 1
    · simp [h2]
    · rw [beq_eq_false_iff_ne.mpr h2, ite_eq_right h2]

private theorem cEExcessProperCheck_eq (q r kTop e : ℕ) :
    cEExcessProperCheck q r kTop e = eExcessProperCheck q r kTop e := by
  unfold cEExcessProperCheck eExcessProperCheck
  simp only [forceNat_eq, natMax_eq, ble_eq_decide, blt_eq_decide]
  by_cases h1 : 10 ≤ r ∧ r ≤ q ∧ 2 ≤ kTop ∧ 2 * kTop ≤ r + 1
  · have h1b : (decide (10 ≤ r) && decide (r ≤ q) && decide (2 ≤ kTop) && decide (2 * kTop ≤ r + 1)) = true := by
      simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
    rw [h1b, ite_eq_left h1]
    by_cases h2 : (r + e - 1) / 2 < r
    · simp only [h2, decide_true, ↓reduceIte]
      congr 1
    · simp [h2]
  · have h1b : (decide (10 ≤ r) && decide (r ≤ q) && decide (2 ≤ kTop) && decide (2 * kTop ≤ r + 1)) = false := by
      by_contra ht
      have ht' : (decide (10 ≤ r) && decide (r ≤ q) && decide (2 ≤ kTop) && decide (2 * kTop ≤ r + 1)) = true := by
        cases h : (decide (10 ≤ r) && decide (r ≤ q) && decide (2 ≤ kTop) && decide (2 * kTop ≤ r + 1)) <;> simp_all
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
      exact h1 ⟨ht'.1.1.1, ht'.1.1.2, ht'.1.2, ht'.2⟩
    rw [h1b, ite_eq_right h1]; rfl

private theorem cFlatKilledCheck_eq (q r k e loss : ℕ) :
    cFlatKilledCheck q r k e loss = flatKilledCheck q r k e loss := by
  unfold cFlatKilledCheck flatKilledCheck
  simp only [cEExcessProperCheck_eq, ble_eq_decide]
  by_cases h1 : r + e ≤ q + loss <;> by_cases h2 : r + e ≤ 2 * q <;> by_cases h3 : 1 ≤ loss <;>
    simp [h1, h2, h3]

private theorem cFastSumTabGo_spec (r k billMax Llo : ℕ) (F : ℕ → ℕ) :
    let term (t : ℕ) : ℕ :=
      if t + 2 ≤ k then max (2 * Llo) (F t + Llo - (billMax + r * t))
      else F t - (billMax + r * t)
    ∀ (n t acc last : ℕ),
      cFastSumTabGo r k billMax Llo t acc last ((List.range n).map (fun i => F (t + i))) =
        (acc + ∑ i ∈ range n, term (t + i), if t = 0 ∧ 1 ≤ n then term 0 else last) := by
  intro term n
  induction n with
  | zero => intro t acc last; simp [cFastSumTabGo]
  | succ n ih =>
    intro t acc last
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hmap : (List.range n).map ((fun i => F (t + i)) ∘ Nat.succ) =
        (List.range n).map (fun i => F ((t + 1) + i)) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]; congr 1; omega
    rw [hmap]
    unfold cFastSumTabGo
    simp only [forceNat_eq, natMax_eq, ble_eq_decide, Nat.add_zero]
    have hsum : acc + term t + ∑ i ∈ range n, term (t + 1 + i) =
        acc + ∑ i ∈ range (n + 1), term (t + i) := by
      rw [Finset.sum_range_succ']
      have hcong : ∑ i ∈ range n, term (t + 1 + i) = ∑ i ∈ range n, term (t + (i + 1)) :=
        Finset.sum_congr rfl fun i _ => by congr 1; omega
      rw [hcong, Nat.add_zero]; omega
    cases t with
    | zero =>
      by_cases ht2 : 0 + 2 ≤ k
      · have hteq : term 0 = max (2 * Llo) (F 0 + Llo - (billMax + r * 0)) := by simp [term, ht2]
        simp only [ht2, decide_true]
        rw [← hteq, ih 1 (acc + term 0) (term 0)]
        exact Prod.ext (by simpa using hsum) (by simp)
      · have hteq : term 0 = F 0 - (billMax + r * 0) := by simp [term, ht2]
        simp only [ht2, decide_false]
        rw [← hteq, ih 1 (acc + term 0) (term 0)]
        exact Prod.ext (by simpa using hsum) (by simp)
    | succ t' =>
      by_cases ht2 : t' + 1 + 2 ≤ k
      · have hteq : term (t' + 1) = max (2 * Llo) (F (t' + 1) + Llo - (billMax + r * (t' + 1))) := by simp [term, ht2]
        simp only [ht2, decide_true]
        rw [← hteq, ih (t' + 2) (acc + term (t' + 1)) last]
        exact Prod.ext (by simpa using hsum) (by simp)
      · have hteq : term (t' + 1) = F (t' + 1) - (billMax + r * (t' + 1)) := by simp [term, ht2]
        simp only [ht2, decide_false]
        rw [← hteq, ih (t' + 2) (acc + term (t' + 1)) last]
        exact Prod.ext (by simpa using hsum) (by simp)

private theorem fastESumRelVGo_eq (q r k d billMax Llo : ℕ) :
    let F := dpMonotoneT1 q r d (q - k) d
    let term (t : ℕ) : ℕ :=
      if t + 2 ≤ k then max (2 * Llo) (F t + Llo - (billMax + r * t))
      else F t - (billMax + r * t)
    ∀ (m acc last : ℕ),
      fastESumRelVGo q r k d billMax Llo m acc last =
        (acc + ∑ i ∈ range m, term i, if 1 ≤ m then term 0 else last) := by
  intro F term m
  induction m with
  | zero => intro acc last; simp [fastESumRelVGo]
  | succ m ih =>
    intro acc last
    unfold fastESumRelVGo
    dsimp only
    rw [ih (acc + term m) (term m)]
    refine Prod.ext ?_ ?_
    · rw [Finset.sum_range_succ]; omega
    · cases m <;> simp

private theorem cCheckFastTab_eq (q r k d eLo eHi allow : ℕ) :
    cCheckFastTab r k d allow eLo eHi (cDpTable q r d (q - k) d k) =
      checkFastEBkRelV q r k d eLo eHi allow := by
  unfold cCheckFastTab checkFastEBkRelV fastESumRelV
  simp only [forceNat_eq, natMax_eq, blt_eq_decide]
  rw [cDpTable_eq]
  have htab : (List.range k).map (dpMonotoneT1 q r d (q - k) d) =
      (List.range k).map (fun i => dpMonotoneT1 q r d (q - k) d (0 + i)) := by simp
  rw [htab, cFastSumTabGo_spec, fastESumRelVGo_eq]
  simp

private theorem cFastSumTabGo_mono (r k billMax Llo : ℕ) :
    ∀ (l₁ l₂ : List ℕ) (t acc₁ acc₂ last₁ last₂ : ℕ) (hlen : l₁.length = l₂.length),
      (∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hlen ▸ hi)) →
      acc₁ ≤ acc₂ → last₁ ≤ last₂ →
      (cFastSumTabGo r k billMax Llo t acc₁ last₁ l₁).1 ≤
        (cFastSumTabGo r k billMax Llo t acc₂ last₂ l₂).1 ∧
      (cFastSumTabGo r k billMax Llo t acc₁ last₁ l₁).2 ≤
        (cFastSumTabGo r k billMax Llo t acc₂ last₂ l₂).2 := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ t acc₁ acc₂ last₁ last₂ hlen _ ha hl
    cases l₂ with
    | nil => exact ⟨ha, hl⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro l₂ t acc₁ acc₂ last₁ last₂ hlen hle ha hl
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hxy : x ≤ y := hle 0 (by simp)
      have htail : ∀ i (hi : i < xs.length), xs[i] ≤ ys[i]'(hlen' ▸ hi) := fun i hi =>
        hle (i + 1) (by simp; omega)
      unfold cFastSumTabGo
      simp only [forceNat_eq, natMax_eq, ble_eq_decide]
      cases t with
      | zero =>
        by_cases ht2 : 0 + 2 ≤ k
        · simp only [ht2, decide_true]
          have hterm : max (2 * Llo) (x + Llo - (billMax + r * 0)) ≤
              max (2 * Llo) (y + Llo - (billMax + r * 0)) := by omega
          exact ih ys 1 _ _ _ _ hlen' htail (Nat.add_le_add ha hterm) hterm
        · simp only [ht2, decide_false]
          have hterm : x - (billMax + r * 0) ≤ y - (billMax + r * 0) := by omega
          exact ih ys 1 _ _ _ _ hlen' htail (Nat.add_le_add ha hterm) hterm
      | succ t' =>
        by_cases ht2 : t' + 1 + 2 ≤ k
        · simp only [ht2, decide_true]
          have hterm : max (2 * Llo) (x + Llo - (billMax + r * (t' + 1))) ≤
              max (2 * Llo) (y + Llo - (billMax + r * (t' + 1))) := by omega
          exact ih ys (t' + 2) _ _ _ _ hlen' htail (Nat.add_le_add ha hterm) hl
        · simp only [ht2, decide_false]
          have hterm : x - (billMax + r * (t' + 1)) ≤ y - (billMax + r * (t' + 1)) := by omega
          exact ih ys (t' + 2) _ _ _ _ hlen' htail (Nat.add_le_add ha hterm) hl

private theorem cCheckFastTab_twoPiece_imp {q r k d eLo eHi allow : ℕ}
    (hd2 : 2 ≤ d) (hdr : d < r) (rq : r ≤ q) (hdk : d ≤ k + 2) (hda : d + 1 ≤ q - k)
    (hok : cCheckFastTab r k d allow eLo eHi (cTwoPieceTable q r d k) = true) :
    checkFastEBkRelV q r k d eLo eHi allow = true := by
  rw [← cCheckFastTab_eq]
  unfold cCheckFastTab at hok ⊢
  simp only [forceNat_eq, natMax_eq, blt_eq_decide] at hok ⊢
  have hlen : (cTwoPieceTable q r d k).length = (cDpTable q r d (q - k) d k).length := by
    simp [cTwoPieceTable, forceNat_eq, cDpTable_eq]
  have hle : ∀ i (hi : i < (cTwoPieceTable q r d k).length),
      (cTwoPieceTable q r d k)[i] ≤ (cDpTable q r d (q - k) d k)[i]'(hlen ▸ hi) := by
    intro i hi
    have h1 : (cTwoPieceTable q r d k)[i] =
        min i (min (q - k - 1) ((k + 2 - d) * d / (r - d))) * (r - d) + (q - k) * d := by
      simp [cTwoPieceTable, forceNat_eq, natMin_eq]
    have h2 : (cDpTable q r d (q - k) d k)[i]'(hlen ▸ hi) = dpMonotoneT1 q r d (q - k) d i := by
      simp [cDpTable_eq]
    rw [h1, h2]
    set tcap := min (q - k - 1) ((k + 2 - d) * d / (r - d))
    have hta : tcap + 1 ≤ q - k := by dsimp only [tcap]; omega
    have hreach : tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d := by
      have hmul : tcap * (r - d) ≤ (k + 2 - d) * d :=
        (Nat.mul_le_mul_right (r - d) (Nat.min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
      have hsum : (k + 2 - d) * d + (q - k - 2) * d + d * d = q * d := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        congr 1; omega
      omega
    exact dpMonotoneT1_ge_twoPiece hd2 hdr.le rq hta hreach
  have hmono := cFastSumTabGo_mono r k (max (d * d - eLo * eLo) (d + r)) (eLo + allow + 1)
    (cTwoPieceTable q r d k) (cDpTable q r d (q - k) d k) 0 0 0 0 0 hlen hle le_rfl le_rfl
  have hlt := of_decide_eq_true hok
  have hM : 2 * eHi - (1 + (cFastSumTabGo r k (max (d * d - eLo * eLo) (d + r)) (eLo + allow + 1) 0 0 0
      (cDpTable q r d (q - k) d k)).2) ≤
      2 * eHi - (1 + (cFastSumTabGo r k (max (d * d - eLo * eLo) (d + r)) (eLo + allow + 1) 0 0 0
      (cTwoPieceTable q r d k)).2) := by omega
  have hM2 := Nat.mul_le_mul hM hM
  have hs := Nat.mul_le_mul_left (4 * r) hmono.1
  exact decide_eq_true (by omega)

private theorem cMergeDm_map (bn : ℕ) (f g : ℕ → ℕ) :
    ∀ l : List ℕ, cMergeDm bn (l.map f) (l.map g) = l.map (fun t => max (f t) (g t - bn))
  | [] => rfl
  | _ :: xs => by simp [cMergeDm, forceNat_eq, natMax_eq, cMergeDm_map bn f g xs]

private theorem cDmTab_foldl (q r k b loss nCard : ℕ) :
    ∀ (ds : List ℕ) (init : ℕ → ℕ),
      (ds.map fun d => (d, cDpTable q r d (q - b) d k)).foldl
        (fun acc (p : ℕ × List ℕ) => forceNat (cBillN q r loss nCard p.1) fun bn => cMergeDm bn acc p.2)
        ((List.range k).map init) =
      (List.range k).map (fun t =>
        ds.foldl (fun a d => max a (dpMonotoneT1 q r d (q - b) d t - billN q r loss nCard d)) (init t)) := by
  intro ds
  induction ds with
  | nil => intro init; rfl
  | cons d rest ih =>
    intro init
    rw [List.map_cons, List.foldl_cons, forceNat_eq, cDpTable_eq, cMergeDm_map, cBillN_eq]
    exact ih (fun t => max (init t) (dpMonotoneT1 q r d (q - b) d t - billN q r loss nCard d))

private theorem cDmTab_eq (q r k b loss nCard : ℕ) (ds : List ℕ) :
    cDmTab q r k loss nCard (ds.map fun d => (d, cDpTable q r d (q - b) d k)) =
      (List.range k).map (fun t => deltaMaxList q r k b nCard loss ds (k - t)) := by
  unfold cDmTab
  have hrep : List.replicate k 0 = (List.range k).map (fun _ => 0) := by
    rw [List.map_const', List.length_range]
  rw [hrep, cDmTab_foldl]
  refine List.map_congr_left fun t ht => ?_
  have htk : t < k := List.mem_range.mp ht
  unfold deltaMaxList
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a d => max a (dpMonotoneT1 q r d (q - b) d t - billN q r loss nCard d)) acc =
      l.foldl (fun a d => max a (deltaAtD q r k b nCard loss d (k - t))) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons d rest ih =>
      intro acc
      simp only [List.foldl_cons]
      have hd : deltaAtD q r k b nCard loss d (k - t) =
          dpMonotoneT1 q r d (q - b) d t - billN q r loss nCard d := by
        unfold deltaAtD; rw [show k - (k - t) = t by omega]
      rw [hd]; exact ih _
  exact hfold ds 0

private def fShiftNat (q r k b nCard loss : ℕ) (ds : List ℕ) (t : ℕ) : ℕ :=
  let ell := ellRelV r k b nCard loss (k - t)
  let dm := deltaMaxList q r k b nCard loss ds (k - t)
  max ell dm + ell + 2 * nCard + 2 * r * (k - (t + 1))

private theorem fShiftNat_cast (q r k b nCard loss : ℕ) (ds : List ℕ) {t : ℕ} (ht : t < k) :
    (fShiftNat q r k b nCard loss ds t : ℤ) =
      fRelVZ q r k b nCard loss ds (k - t) + ((2 * r * k : ℕ) : ℤ) := by
  unfold fShiftNat fRelVZ
  dsimp only
  rw [show k - (k - t) = t by omega]
  have hsub : ((k - (t + 1) : ℕ) : ℤ) = (k : ℤ) - ((t : ℤ) + 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast [hsub]; ring

private theorem cFShiftGo_map (r k b nCard loss : ℕ) (g : ℕ → ℕ) :
    ∀ (n t : ℕ) (acc : List ℕ),
      cFShiftGo r k b nCard loss t ((List.range n).map (fun i => g (t + i))) acc =
        acc.reverse ++ (List.range n).map (fun i =>
          let s := t + i
          let ell := ellRelV r k b nCard loss (k - s)
          max ell (g s) + ell + 2 * nCard + 2 * r * (k - (s + 1))) := by
  intro n
  induction n with
  | zero => intro t acc; simp [cFShiftGo]
  | succ n ih =>
    intro t acc
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hmap : (List.range n).map ((fun i => g (t + i)) ∘ Nat.succ) =
        (List.range n).map (fun i => g ((t + 1) + i)) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]; congr 1; omega
    rw [hmap]
    unfold cFShiftGo
    simp only [forceNat_eq, natMax_eq, Nat.add_zero, cEllRelV_eq]
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    rw [show t + 1 + a = t + (a + 1) by omega]

private theorem cFShiftOfTabs_eq (q r k b nCard loss : ℕ) (ds : List ℕ) :
    cFShiftOfTabs q r k b nCard loss (ds.map fun d => (d, cDpTable q r d (q - b) d k)) =
      (List.range k).map (fShiftNat q r k b nCard loss ds) := by
  unfold cFShiftOfTabs
  rw [forceList_eq, cDmTab_eq]
  have h0 : (List.range k).map (fun t => deltaMaxList q r k b nCard loss ds (k - t)) =
      (List.range k).map (fun i => (fun t => deltaMaxList q r k b nCard loss ds (k - t)) (0 + i)) := by simp
  rw [h0, cFShiftGo_map r k b nCard loss (fun t => deltaMaxList q r k b nCard loss ds (k - t)) k 0 []]
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add]
  rfl

private theorem cSumNatGo_eq_sum (l : List ℕ) :
    ∀ acc : ℕ, cSumNatGo l acc = acc + l.sum := by
  induction l with
  | nil => intro acc; simp [cSumNatGo]
  | cons x xs ih =>
    intro acc
    simp only [cSumNatGo, forceNat_eq, List.sum_cons, ih]
    omega

private theorem list_sum_map_range_nat (g : ℕ → ℕ) :
    ∀ n : ℕ, ((List.range n).map g).sum = ∑ t ∈ range n, g t
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      list_sum_map_range_nat g n, Finset.sum_range_succ]

private theorem foldl_range_eq_sum_Icc_int (f : ℕ → ℤ) :
    ∀ (k : ℕ) (acc : ℤ), (List.range k).foldl (fun a i => a + f (i + 1)) acc = acc + ∑ j ∈ Icc 1 k, f j
  | 0, acc => by simp
  | k + 1, acc => by
    rw [List.range_succ, List.foldl_append, foldl_range_eq_sum_Icc_int f k, List.foldl_cons, List.foldl_nil,
      sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    ring

private theorem sum_fShiftNat_cast (q r k b nCard loss : ℕ) (ds : List ℕ) :
    ((((List.range k).map (fShiftNat q r k b nCard loss ds)).sum : ℕ) : ℤ) =
      (List.range k).foldl (fun acc i => acc + fRelVZ q r k b nCard loss ds (i + 1)) 0 +
        (k : ℤ) * ((2 * r * k : ℕ) : ℤ) := by
  rw [list_sum_map_range_nat, Nat.cast_sum, foldl_range_eq_sum_Icc_int, zero_add]
  have h1 : ∑ t ∈ range k, (fShiftNat q r k b nCard loss ds t : ℤ) =
      ∑ t ∈ range k, (fRelVZ q r k b nCard loss ds (k - t) + ((2 * r * k : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun t ht => fShiftNat_cast q r k b nCard loss ds (mem_range.mp ht)
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  refine sum_bij (fun t _ => k - t)
    (fun t ht => mem_Icc.mpr ⟨by have := mem_range.mp ht; omega, by omega⟩)
    (fun a ha b hb hab => by have := mem_range.mp ha; have := mem_range.mp hb; omega)
    (fun j hj => ⟨k - j, mem_range.mpr (by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega),
      by have := (mem_Icc.mp hj).2; omega⟩)
    (fun _ _ => rfl)

private theorem headD_fShiftNat_cast (q r k b nCard loss : ℕ) (ds : List ℕ) (hk : 1 ≤ k) :
    ((((List.range k).map (fShiftNat q r k b nCard loss ds)).headD 0 : ℕ) : ℤ) =
      fRelVZ q r k b nCard loss ds k + ((2 * r * k : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons]
  simpa using fShiftNat_cast q r (m + 1) b nCard loss ds (t := 0) (by omega)

private theorem getD_fShiftNat_cast (q r k b nCard loss : ℕ) (ds : List ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ((((List.range k).map (fShiftNat q r k b nCard loss ds)).getD (k - j) 0 : ℕ) : ℤ) =
      fRelVZ q r k b nCard loss ds j + ((2 * r * k : ℕ) : ℤ) := by
  have hlt : k - j < k := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some]
  have h := fShiftNat_cast q r k b nCard loss ds hlt
  rwa [show k - (k - j) = j by omega] at h

private theorem cRampCheckZOfTabs_eq (q r k b e nCard loss : ℕ) (ds : List ℕ) :
    cRampCheckZOfTabs q r k b e nCard loss ds (ds.map fun d => (d, cDpTable q r d (q - b) d k)) =
      rampCheckZ q r k b e nCard loss ds := by
  unfold cRampCheckZOfTabs rampCheckZ cCheckRampOfTabs
  simp only [forceNat_eq, forceList_eq, natMax_eq, ble_eq_decide, blt_eq_decide]
  have hcond_eq :
      (decide (1 ≤ b) && decide (b ≤ k) && decide (2 * b ≤ q) && decide (nCard ≤ r + e) &&
        decide (nCard ≤ 2 * q) && (decide (1 ≤ loss) || decide (nCard ≤ q)) &&
        ds.all (fun d => decide (2 ≤ d) && decide (d < r) && decide (max 1 (nCard + d - r) ≤ nCard))) =
      decide (1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q ∧ nCard ≤ r + e ∧ nCard ≤ 2 * q ∧
        (1 ≤ loss ∨ nCard ≤ q) ∧
        ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (nCard + d - r) ≤ nCard)) = true) := by
    have hds : ds.all (fun d => decide (2 ≤ d) && decide (d < r) && decide (max 1 (nCard + d - r) ≤ nCard)) =
        ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (nCard + d - r) ≤ nCard)) := by
      congr 1; funext d; by_cases h1 : 2 ≤ d <;> by_cases h2 : d < r <;> by_cases h3 : max 1 (nCard + d - r) ≤ nCard <;> simp [h1, h2, h3]
    rw [hds]
    by_cases h1 : 1 ≤ b; swap; simp [h1]
    by_cases h2 : b ≤ k; swap; simp [h1, h2]
    by_cases h3 : 2 * b ≤ q; swap; simp [h1, h2, h3]
    by_cases h4 : nCard ≤ r + e; swap; simp [h1, h2, h3, h4]
    by_cases h5 : nCard ≤ 2 * q; swap; simp [h1, h2, h3, h4, h5]
    by_cases h6 : 1 ≤ loss ∨ nCard ≤ q
    · rcases h6 with h6a | h6b
      · simp only [h1, h2, h3, h4, h5, h6a, decide_true, Bool.true_and, Bool.true_or,
          true_and, true_or, Bool.decide_eq_true]
      · simp only [h1, h2, h3, h4, h5, h6b, decide_true, Bool.true_and, Bool.or_true,
          true_and, or_true, Bool.decide_eq_true]
    · push Not at h6; simp [h1, h2, h3, h4, h5, Nat.not_le.mpr h6.1, Nat.not_le.mpr h6.2]
  rw [hcond_eq]
  by_cases hc : 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q ∧ nCard ≤ r + e ∧ nCard ≤ 2 * q ∧
      (1 ≤ loss ∨ nCard ≤ q) ∧
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (nCard + d - r) ≤ nCard)) = true
  swap
  · rw [decide_eq_false hc, ite_eq_right hc]; rfl
  rw [decide_eq_true hc, ite_eq_left hc]
  have hk1 : 1 ≤ k := by omega
  rw [cFShiftOfTabs_eq, cSumNatGo_eq_sum, zero_add]
  have hsum := sum_fShiftNat_cast q r k b nCard loss ds
  have hfk := headD_fShiftNat_cast q r k b nCard loss ds hk1
  set x := r + e - nCard
  set S := 2 * r * k
  set sumFN := ((List.range k).map (fShiftNat q r k b nCard loss ds)).sum
  set fkN := ((List.range k).map (fShiftNat q r k b nCard loss ds)).headD 0
  have hiff : r * k * (r - 1 + 2 * e + S) + x * (x - 1 + 2 * nCard + S) < r * sumFN + x * fkN + 2 * r * x ↔
      (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - r) * x <
      (r : ℤ) * (List.range k).foldl (fun acc i => acc + fRelVZ q r k b nCard loss ds (i + 1)) 0 +
      (x : ℤ) * fRelVZ q r k b nCard loss ds k := by
    rw [← Int.ofNat_lt]
    have hrm : ((r * k * (r - 1 + 2 * e + S) : ℕ) : ℤ) =
        (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e + S) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · push_cast [Nat.cast_sub hr]; ring
    have hxm : ((x * (x - 1 + 2 * nCard + S) : ℕ) : ℤ) =
        (x : ℤ) * ((x : ℤ) - 1 + 2 * nCard + S) := by
      rcases Nat.eq_zero_or_pos x with hx0 | hx
      · rw [hx0]; simp
      · push_cast [Nat.cast_sub hx]; ring
    rw [Nat.cast_add, hrm, hxm, Nat.cast_add, Nat.cast_add, Nat.cast_mul r sumFN,
      Nat.cast_mul x fkN, hsum, hfk]
    push_cast
    constructor <;> intro h <;> linarith
  by_cases h : r * k * (r - 1 + 2 * e + S) + x * (x - 1 + 2 * nCard + S) < r * sumFN + x * fkN + 2 * r * x
  · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]; rfl
  · rw [decide_eq_false h, decide_eq_false (fun h' => h (hiff.mpr h'))]; rfl

private theorem cUtailCheckZ_eq (q r k m0 e loss bNew : ℕ) (ds : List ℕ) :
    cUtailCheckZ q r k m0 e loss bNew ds = utailCheckZ q r k m0 e loss bNew ds := by
  unfold cUtailCheckZ utailCheckZ cFShift
  simp only [forceNat_eq, forceTbl_eq, forceList_eq, natMax_eq, ble_eq_decide, blt_eq_decide]
  set kNew := k - m0 - 1
  have hds : ds.all (fun d => decide (2 ≤ d) && decide (d < r) && decide (max 1 (r + e + d - r) ≤ r + e)) =
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e)) := by
    congr 1; funext d; by_cases h1 : 2 ≤ d <;> by_cases h2 : d < r <;> by_cases h3 : max 1 (r + e + d - r) ≤ r + e <;> simp [h1, h2, h3]
  rw [hds]
  by_cases hc : q = r ∧ 10 ≤ r ∧ 1 ≤ m0 ∧ m0 + 2 ≤ k ∧ 2 * (m0 + 1) ≤ r + 1 ∧ k + 3 ≤ r ∧ 1 ≤ bNew ∧
      bNew ≤ kNew ∧ 2 * bNew ≤ q ∧ r + e ≤ 2 * q ∧ (1 ≤ loss ∨ r + e ≤ q) ∧
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e)) = true
  · have hcb : ((q == r) && decide (10 ≤ r) && decide (1 ≤ m0) && decide (m0 + 2 ≤ k) &&
        decide (2 * (m0 + 1) ≤ r + 1) && decide (k + 3 ≤ r) && decide (1 ≤ bNew) &&
        decide (bNew ≤ kNew) && decide (2 * bNew ≤ q) && decide (r + e ≤ 2 * q) &&
        (decide (1 ≤ loss) || decide (r + e ≤ q)) &&
        ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))) = true := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc
      rcases h11 with hl | hq
      · simp only [h1, beq_self_eq_true, h2, h3, h4, h5, h6, h7, h8,
          show 2 * bNew ≤ r by omega, show r + e ≤ 2 * r by omega, hl, h12,
          decide_true, Bool.true_and, Bool.true_or]
      · simp only [h1, beq_self_eq_true, h2, h3, h4, h5, h6, h7, h8,
          show 2 * bNew ≤ r by omega, show r + e ≤ 2 * r by omega, show r + e ≤ r by omega, h12,
          decide_true, Bool.true_and, Bool.or_true]
    rw [hcb, ite_eq_left hc]
    have hk1 : 1 ≤ kNew := by omega
    have hr1 : 1 ≤ r := by omega
    rw [cFShiftOfTabs_eq, cSumNatGo_eq_sum, zero_add]
    have hsum := sum_fShiftNat_cast q r kNew bNew (r + e) loss ds
    have hf1 := getD_fShiftNat_cast q r kNew bNew (r + e) loss ds le_rfl hk1
    set S := 2 * r * kNew
    set sumFN := ((List.range kNew).map (fShiftNat q r kNew bNew (r + e) loss ds)).sum
    set f1N := ((List.range kNew).map (fShiftNat q r kNew bNew (r + e) loss ds)).getD (kNew - 1) 0
    have hiff : r * kNew * (r - 1 + 2 * e + S) + 2 + f1N < r * sumFN + S + 2 * r + 2 * e ↔
        (r : ℤ) * kNew * ((r : ℤ) - 1) + 2 * (r : ℤ) * kNew * e - 2 * (r : ℤ) + 2 - 2 * e <
        (r : ℤ) * (List.range kNew).foldl (fun acc i => acc + fRelVZ q r kNew bNew (r + e) loss ds (i + 1)) 0 -
        fRelVZ q r kNew bNew (r + e) loss ds 1 := by
      rw [← Int.ofNat_lt]
      have hrm : ((r * kNew * (r - 1 + 2 * e + S) : ℕ) : ℤ) =
          (r : ℤ) * kNew * ((r : ℤ) - 1 + 2 * e + S) := by
        push_cast [Nat.cast_sub hr1]; ring
      rw [Nat.cast_add, Nat.cast_add, hrm, hf1, Nat.cast_add, Nat.cast_add, Nat.cast_add,
        Nat.cast_mul r sumFN, hsum]
      push_cast
      constructor <;> intro h <;> linarith
    by_cases h : r * kNew * (r - 1 + 2 * e + S) + 2 + f1N < r * sumFN + S + 2 * r + 2 * e
    · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]; rfl
    · rw [decide_eq_false h, decide_eq_false (fun h' => h (hiff.mpr h'))]; rfl
  · have hcb : ((q == r) && decide (10 ≤ r) && decide (1 ≤ m0) && decide (m0 + 2 ≤ k) &&
        decide (2 * (m0 + 1) ≤ r + 1) && decide (k + 3 ≤ r) && decide (1 ≤ bNew) &&
        decide (bNew ≤ kNew) && decide (2 * bNew ≤ q) && decide (r + e ≤ 2 * q) &&
        (decide (1 ≤ loss) || decide (r + e ≤ q)) &&
        ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))) = false := by
      by_contra hne
      have ht : ((q == r) && decide (10 ≤ r) && decide (1 ≤ m0) && decide (m0 + 2 ≤ k) &&
          decide (2 * (m0 + 1) ≤ r + 1) && decide (k + 3 ≤ r) && decide (1 ≤ bNew) &&
          decide (bNew ≤ kNew) && decide (2 * bNew ≤ q) && decide (r + e ≤ 2 * q) &&
          (decide (1 ≤ loss) || decide (r + e ≤ q)) &&
          ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))) = true := by
        cases h : ((q == r) && decide (10 ≤ r) && decide (1 ≤ m0) && decide (m0 + 2 ≤ k) &&
          decide (2 * (m0 + 1) ≤ r + 1) && decide (k + 3 ≤ r) && decide (1 ≤ bNew) &&
          decide (bNew ≤ kNew) && decide (2 * bNew ≤ q) && decide (r + e ≤ 2 * q) &&
          (decide (1 ≤ loss) || decide (r + e ≤ q)) &&
          ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))) <;> simp_all
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
      exact hc ⟨ht.1.1.1.1.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.1.1.1.1.2, ht.1.1.1.1.1.1.1.1.1.2,
        ht.1.1.1.1.1.1.1.1.2, ht.1.1.1.1.1.1.1.2, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2,
        ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
    rw [hcb, ite_eq_right hc]; rfl

private theorem cCheckNeed1_imp {q r m0 : ℕ} {dsSub need1 : List ℕ}
    (hm0 : 1 ≤ m0) (hok : cCheckNeed1 q r m0 dsSub need1 = true)
    {Az : ℕ} (hAz : Az ∈ need1) :
    (List.range m0).any (fun bz => rampCheckZ q r m0 (bz + 1) (Az + 1) (r + (Az + 1)) (Az + 1 - 1) dsSub) = true := by
  unfold cCheckNeed1 at hok
  have hne : need1.isEmpty = false := by
    cases h : need1 with
    | nil => rw [h] at hAz; simp at hAz
    | cons _ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, forceTbl_eq, forceNat_eq, ble_eq_decide] at hok
  split_ifs at hok with h0 h1
  · have hA := List.all_eq_true.mp h0 Az hAz
    rw [cRampCheckZOfTabs_eq] at hA
    exact List.any_eq_true.mpr ⟨m0 - 1, List.mem_range.mpr (by omega), by rwa [show m0 - 1 + 1 = m0 by omega]⟩
  · obtain ⟨h2, htry⟩ := Bool.and_eq_true_iff.mp h1
    have hm02 : 2 ≤ m0 := of_decide_eq_true h2
    have hA := List.all_eq_true.mp htry Az hAz
    rw [cRampCheckZOfTabs_eq] at hA
    exact List.any_eq_true.mpr ⟨m0 - 2, List.mem_range.mpr (by omega), by rwa [show m0 - 2 + 1 = m0 - 1 by omega]⟩
  · have hA := List.all_eq_true.mp hok Az hAz
    obtain ⟨bz, hbz_mem, hbz_ok⟩ := List.any_eq_true.mp hA
    rw [cRampCheckZOfTabs_eq] at hbz_ok
    exact List.any_eq_true.mpr ⟨bz, List.mem_reverse.mp hbz_mem, hbz_ok⟩

private theorem cCheckNeed2_imp {q r m0 gap fm1 fm : ℕ} {dsSub need2 : List ℕ}
    (hok : cCheckNeed2 q r m0 gap fm1 fm dsSub need2 = true)
    {Az : ℕ} (hAz : Az ∈ need2) :
    (List.range (min (r + (Az + 1) - 1) ((gap - fm1 * (Az + 1)) / fm))).all (fun pz =>
      decide (r + (Az + 1) - (pz + 1) ≤ 2 * q) &&
        ([m0, m0 - 1, m0 - 2]).any (fun bm =>
          rampCheckZ q r m0 bm (Az + 1) (r + (Az + 1) - (pz + 1)) (Az + 1 - 1) dsSub)) = true := by
  unfold cCheckNeed2 at hok
  have hne : need2.isEmpty = false := by
    cases h : need2 with
    | nil => rw [h] at hAz; simp at hAz
    | cons _ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, forceTbl_eq, forceNat_eq, natMin_eq, ble_eq_decide] at hok
  have extract : ∀ (tabs : List (ℕ × List (ℕ × List ℕ))),
      (∀ p ∈ tabs, p.1 ∈ [m0, m0 - 1, m0 - 2] ∧
        p.2 = dsSub.map (fun d => (d, cDpTable q r d (q - p.1) d m0))) →
      (need2.all fun Az' =>
        (List.range (min (r + (Az' + 1) - 1) ((gap - fm1 * (Az' + 1)) / fm))).all fun pz =>
          decide (r + (Az' + 1) - (pz + 1) ≤ 2 * q) &&
            tabs.any fun (bm, dTabs) =>
              cRampCheckZOfTabs q r m0 bm (Az' + 1) (r + (Az' + 1) - (pz + 1)) (Az' + 1 - 1) dsSub dTabs) = true →
      (List.range (min (r + (Az + 1) - 1) ((gap - fm1 * (Az + 1)) / fm))).all (fun pz =>
        decide (r + (Az + 1) - (pz + 1) ≤ 2 * q) &&
          ([m0, m0 - 1, m0 - 2]).any (fun bm =>
            rampCheckZ q r m0 bm (Az + 1) (r + (Az + 1) - (pz + 1)) (Az + 1 - 1) dsSub)) = true := by
    intro tabs htabs hall
    have hA := List.all_eq_true.mp hall Az hAz
    refine List.all_eq_true.mpr fun pz hpz => ?_
    have hp := List.all_eq_true.mp hA pz hpz
    obtain ⟨hNm, hany⟩ := Bool.and_eq_true_iff.mp hp
    rw [Bool.and_eq_true]
    refine ⟨hNm, ?_⟩
    obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp hany
    obtain ⟨hbm_mem, htab_eq⟩ := htabs p hp_mem
    dsimp only at hp_ok
    rw [htab_eq, cRampCheckZOfTabs_eq] at hp_ok
    exact List.any_eq_true.mpr ⟨p.1, hbm_mem, hp_ok⟩
  split_ifs at hok with h0 h1
  · exact extract _ (by simp) h0
  · exact extract _ (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp) h1
  · exact extract _ (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> simp) hok

private theorem cDropZeroCheck_imp {q r k e loss b : ℕ} {ds dsSub : List ℕ}
    (hok : cDropZeroCheck q r k e loss b ds dsSub = true) :
    dropZeroCheck q r k e loss b ds dsSub = true := by
  unfold cDropZeroCheck cFShift at hok
  unfold dropZeroCheck
  simp only [forceNat_eq, forceTbl_eq, forceList_eq, natMax_eq, natMin_eq,
    ble_eq_decide, blt_eq_decide, cFlatKilledCheck_eq] at hok
  dsimp only
  by_cases hflat : flatKilledCheck q r k e loss = true
  swap
  · rw [ite_eq_right hflat] at hok; exact Bool.noConfusion hok
  rw [ite_eq_left hflat] at hok ⊢
  have hr10 : 10 ≤ r := by
    unfold flatKilledCheck eExcessProperCheck at hflat
    obtain ⟨hexc, _⟩ := Bool.and_eq_true_iff.mp hflat
    dsimp only at hexc
    by_cases h : 10 ≤ r ∧ r ≤ q ∧ 2 ≤ k + 1 ∧ 2 * (k + 1) ≤ r + 1
    · exact h.1
    · rw [ite_eq_right h] at hexc; exact Bool.noConfusion hexc
  by_cases hk3 : k < 3
  · rw [ite_eq_left hk3]
  rw [ite_eq_right hk3]
  simp only [hk3, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
  have hds_eq : ds.all (fun d => decide (2 ≤ d) && decide (d < r) && decide (max 1 (r + e + d - r) ≤ r + e)) =
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e)) := by
    congr 1; funext d; by_cases h1 : 2 ≤ d <;> by_cases h2 : d < r <;> by_cases h3 : max 1 (r + e + d - r) ≤ r + e <;> simp [h1, h2, h3]
  rw [hds_eq] at hok
  by_cases hcond : 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q ∧ r + e ≤ 2 * q ∧ (1 ≤ loss ∨ r + e ≤ q) ∧
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e)) = true
  swap
  · have hcb : (decide (1 ≤ b) && decide (b ≤ k) && decide (2 * b ≤ q) && decide (r + e ≤ 2 * q) &&
        (decide (1 ≤ loss) || decide (r + e ≤ q)) &&
        ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))) = false := by
      by_contra hne
      have ht : (decide (1 ≤ b) && decide (b ≤ k) && decide (2 * b ≤ q) && decide (r + e ≤ 2 * q) &&
          (decide (1 ≤ loss) || decide (r + e ≤ q)) &&
          ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))) = true := by
        cases h : (decide (1 ≤ b) && decide (b ≤ k) && decide (2 * b ≤ q) && decide (r + e ≤ 2 * q) &&
          (decide (1 ≤ loss) || decide (r + e ≤ q)) &&
          ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))) <;> simp_all
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
      exact hcond ⟨ht.1.1.1.1.1, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
    rw [hcb] at hok; exact Bool.noConfusion hok
  have hcb : (decide (1 ≤ b) && decide (b ≤ k) && decide (2 * b ≤ q) && decide (r + e ≤ 2 * q) &&
      (decide (1 ≤ loss) || decide (r + e ≤ q)) &&
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))) = true := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcond
    rcases h5 with hl | hq
    · simp only [h1, h2, h3, h4, hl, h6, decide_true, Bool.true_and, Bool.true_or]
    · simp only [h1, h2, h3, h4, hq, h6, decide_true, Bool.true_and, Bool.or_true]
  rw [hcb] at hok
  simp only [↓reduceIte, cFShiftOfTabs_eq, cSumNatGo_eq_sum, zero_add] at hok
  rw [ite_eq_left hcond]
  set f := fRelVZ q r k b (r + e) loss ds
  set sumF := (List.range k).foldl (fun acc i => acc + f (i + 1)) 0
  set lhs : ℤ := (r : ℤ) * sumF
  set rhs : ℤ := (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e)
  set S := 2 * r * k
  set sumFN := ((List.range k).map (fShiftNat q r k b (r + e) loss ds)).sum
  have hsum := sum_fShiftNat_cast q r k b (r + e) loss ds
  have hlhs_cast : ((r * sumFN : ℕ) : ℤ) = lhs + (r : ℤ) * k * S := by
    rw [Nat.cast_mul, hsum]; dsimp only [lhs, sumF, S]; ring
  have hrhs_cast : ((r * k * (r - 1 + 2 * e + S) : ℕ) : ℤ) = rhs + (r : ℤ) * k * S := by
    have hr1 : 1 ≤ r := by omega
    push_cast [Nat.cast_sub hr1]; dsimp only [rhs, S]; ring
  have hlt_iff : r * k * (r - 1 + 2 * e + S) < r * sumFN ↔ rhs < lhs := by
    rw [← Int.ofNat_lt, hlhs_cast, hrhs_cast]; constructor <;> intro h <;> linarith
  by_cases hlt : rhs < lhs
  · rw [ite_eq_left hlt]
  rw [ite_eq_right hlt]
  have hltN : ¬ r * k * (r - 1 + 2 * e + S) < r * sumFN := fun h => hlt (hlt_iff.mp h)
  simp only [hltN, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
  have hgap_eq : r * k * (r - 1 + 2 * e + S) - r * sumFN = (rhs - lhs).toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sub (show r * sumFN ≤ r * k * (r - 1 + 2 * e + S) by omega),
      hrhs_cast, hlhs_cast, Int.toNat_of_nonneg (by linarith)]
    ring
  have hfee_eq : ∀ j, 1 ≤ j → j + 1 ≤ k →
      2 * r + ((List.range k).map (fShiftNat q r k b (r + e) loss ds)).getD (k - j) 0 -
        ((List.range k).map (fShiftNat q r k b (r + e) loss ds)).getD (k - (j + 1)) 0 =
      (2 * (r : ℤ) + f j - f (j + 1)).toNat := by
    intro j hj1 hjk
    set aN := ((List.range k).map (fShiftNat q r k b (r + e) loss ds)).getD (k - j) 0
    set bN := ((List.range k).map (fShiftNat q r k b (r + e) loss ds)).getD (k - (j + 1)) 0
    have ha := getD_fShiftNat_cast q r k b (r + e) loss ds hj1 (by omega)
    have hb := getD_fShiftNat_cast q r k b (r + e) loss ds (by omega) hjk
    have hdiff : ((2 * r + aN : ℕ) : ℤ) - (bN : ℤ) = 2 * (r : ℤ) + f j - f (j + 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      change 2 * (r : ℤ) + (((List.range k).map (fShiftNat q r k b (r + e) loss ds)).getD (k - j) 0 : ℤ) -
        (((List.range k).map (fShiftNat q r k b (r + e) loss ds)).getD (k - (j + 1)) 0 : ℤ) = _
      rw [ha, hb]; dsimp only [f]; ring
    rw [← hdiff]
    by_cases hle : bN ≤ 2 * r + aN
    · zify [hle]; rw [Int.toNat_of_nonneg (by omega)]
    · have h0 : 2 * r + aN - bN = 0 := by omega
      rw [h0]; symm; exact Int.toNat_eq_zero.mpr (by omega)
  refine List.all_eq_true.mpr fun m0z hm0z => ?_
  have hm0_lt : m0z < k - 2 := List.mem_range.mp hm0z
  have hm0_ok := List.all_eq_true.mp hok m0z hm0z
  rw [hgap_eq, hfee_eq (m0z + 1 + 1) (by omega) (by omega)] at hm0_ok
  set m0 := m0z + 1
  set gap := (rhs - lhs).toNat
  set fm1 := (2 * (r : ℤ) + f (m0 + 1) - f (m0 + 1 + 1)).toNat
  by_cases hfm1 : fm1 = 0
  · simp [hfm1] at hm0_ok
  simp only [hfm1, beq_iff_eq, ↓reduceIte] at hm0_ok
  rw [ite_eq_right (show (2 * (r : ℤ) + f (m0 + 1) - f (m0 + 1 + 1)).toNat ≠ 0 from hfm1)]
  obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hm0_ok
  obtain ⟨hokA1, hok1Rest⟩ := Bool.and_eq_true_iff.mp hok1
  rw [Bool.and_eq_true]
  constructor
  · refine List.all_eq_true.mpr fun Az hAz => ?_
    set A := Az + 1
    by_cases hpdl : r * (m0 + 1) + A ≤ q * A
    · rw [ite_eq_left hpdl]
    rw [ite_eq_right hpdl]
    by_cases hA1 : A = 1
    · rw [ite_eq_left hA1]
      have h1 := List.all_eq_true.mp hokA1 Az hAz
      dsimp only [A] at hpdl hA1
      rw [decide_eq_false hpdl] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, hA1] at h1
      by_cases hqgt : r + 1 ≤ q
      · rw [ite_eq_left hqgt]
        simp only [hqgt, decide_true, ↓reduceIte, cEExcessProperCheck_eq] at h1
        exact h1
      · rw [ite_eq_right hqgt]
        simp only [hqgt, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨bz, hbz_mem, hbz_ok⟩ := List.any_eq_true.mp h1
        rw [cUtailCheckZ_eq] at hbz_ok
        exact List.any_eq_true.mpr ⟨bz, List.mem_reverse.mp hbz_mem, hbz_ok⟩
    · rw [ite_eq_right hA1]
      by_cases hfk : flatKilledCheck q r m0 A (A - 1) = true
      · rw [hfk, Bool.true_or]
      · rw [Bool.or_eq_true]
        right
        have hAz_in : Az ∈ (List.range (min (r - 1) (gap / fm1))).filter (fun Az' =>
            !decide (r * (m0 + 1) + (Az' + 1) ≤ q * (Az' + 1)) && !(Az' + 1 == 1) &&
              !flatKilledCheck q r m0 (Az' + 1) (Az' + 1 - 1)) := by
          rw [List.mem_filter]
          refine ⟨hAz, ?_⟩
          dsimp only [A] at hpdl hA1 hfk
          have hfk' : flatKilledCheck q r m0 (Az + 1) (Az + 1 - 1) = false :=
            Bool.eq_false_iff.mpr hfk
          simp only [hpdl, decide_false, Bool.not_false, beq_eq_false_iff_ne.mpr hA1, hfk', Bool.true_and]
        exact cCheckNeed1_imp (by omega) hok1Rest hAz_in
  · by_cases hm0_2 : m0 < 2
    · rw [ite_eq_left hm0_2]
    rw [ite_eq_right hm0_2]
    simp only [hm0_2, decide_false, Bool.false_eq_true, ↓reduceIte] at hok2
    rw [hfee_eq m0 (by omega) (by omega)] at hok2
    set fm := (2 * (r : ℤ) + f m0 - f (m0 + 1)).toNat
    by_cases hfm : fm = 0
    · simp [hfm] at hok2
    simp only [hfm, ↓reduceIte] at hok2
    rw [ite_eq_right (show (2 * (r : ℤ) + f m0 - f (m0 + 1)).toNat ≠ 0 from hfm)]
    refine List.all_eq_true.mpr fun Az hAz => ?_
    set A := Az + 1
    by_cases hpdl : r * (m0 + 1) + A ≤ q * A
    · rw [ite_eq_left hpdl]
    rw [ite_eq_right hpdl]
    set pMax := min (r + A - 1) ((gap - fm1 * A) / fm)
    by_cases hp0 : pMax = 0
    · rw [hp0]; rfl
    have hAz_in : Az ∈ (List.range (min (r - 1) (gap / fm1))).filter (fun Az' =>
        !decide (r * (m0 + 1) + (Az' + 1) ≤ q * (Az' + 1)) &&
          decide (1 ≤ min (r + (Az' + 1) - 1) ((gap - fm1 * (Az' + 1)) / fm))) := by
      rw [List.mem_filter]
      dsimp only [A, pMax] at hpdl hp0
      exact ⟨hAz, by simp only [hpdl, decide_false, Bool.not_false, Bool.true_and, decide_eq_true_eq]; exact Nat.pos_of_ne_zero hp0⟩
    exact cCheckNeed2_imp hok2 hAz_in

private theorem cCheckRampRange_sound {q r k b e loss nLo nHi nCard : ℕ} {ds : List ℕ}
    (hok : cCheckRampRange q r k b e loss nLo nHi ds = true)
    (hlo : nLo ≤ nCard) (hhi : nCard ≤ nHi) :
    rampCheckZ q r k b e nCard loss ds = true := by
  unfold cCheckRampRange at hok
  simp only [forceTbl_eq, ble_eq_decide, blt_eq_decide] at hok
  by_cases hcond : (decide (1 ≤ b) && decide (b ≤ k) && decide (2 * b ≤ q) && decide (1 ≤ nLo) &&
      decide (nLo ≤ nHi) && decide (nHi ≤ r + e) && decide (nHi ≤ 2 * q) &&
      (decide (1 ≤ loss) || decide (nHi ≤ q)) &&
      ds.all (fun d => decide (2 ≤ d) && decide (d < r))) = true
  swap
  · rw [ite_eq_right hcond] at hok; exact Bool.noConfusion hok
  rw [ite_eq_left hcond] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb1, hbk⟩, h2b⟩, hnLo1⟩, hnLoHi⟩, hnHi_re⟩, hnHi_2q⟩, hsafe⟩, hds⟩ := hcond
  have hNchk := List.all_eq_true.mp hok (nCard - nLo) (List.mem_range.mpr (by omega))
  rw [show nLo + (nCard - nLo) = nCard by omega] at hNchk
  rw [← cRampCheckZOfTabs_eq]
  unfold cRampCheckZOfTabs
  simp only [natMax_eq, ble_eq_decide, blt_eq_decide]
  have hds' : ds.all (fun d => decide (2 ≤ d) && decide (d < r) && decide (max 1 (nCard + d - r) ≤ nCard)) = true := by
    refine List.all_eq_true.mpr fun d hd => ?_
    have hd0 := List.all_eq_true.mp hds d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd0 ⊢
    exact ⟨⟨hd0.1, hd0.2⟩, by omega⟩
  have hcond' : (decide (1 ≤ b) && decide (b ≤ k) && decide (2 * b ≤ q) && decide (nCard ≤ r + e) &&
      decide (nCard ≤ 2 * q) && (decide (1 ≤ loss) || decide (nCard ≤ q)) &&
      ds.all (fun d => decide (2 ≤ d) && decide (d < r) && decide (max 1 (nCard + d - r) ≤ nCard))) = true := by
    rw [hds']
    have hre : nCard ≤ r + e := by omega
    have h2q : nCard ≤ 2 * q := by omega
    rcases hsafe with hl | hq
    · simp only [hb1, hbk, h2b, hre, h2q, hl, decide_true, Bool.true_and, Bool.true_or]
    · have hnq : nCard ≤ q := by omega
      simp only [hb1, hbk, h2b, hre, h2q, hnq, decide_true, Bool.true_and, Bool.or_true]
  rw [ite_eq_left hcond']
  exact hNchk

/-! ### 2. Whole-Cell Certificate Soundness (`cCheckCell_sound`) -/

private theorem two_le_K {q r : ℕ} (r10 : 10 ≤ r) (rq : r ≤ q) : 2 ≤ K q r := by
  unfold K
  dsimp only
  set d := min (r - 1) ((q + 1) / 2) with hd
  have hd_ge5 : 5 ≤ d := by dsimp only [d]; omega
  have hd_lt : d < r := by dsimp only [d]; omega
  have hsq : 2 * r - 1 ≤ d * d := by
    by_cases hle : r - 1 ≤ (q + 1) / 2
    · have hdeq : d = r - 1 := by dsimp only [d]; omega
      rw [hdeq]
      have : 9 * (r - 1) ≤ (r - 1) * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
      omega
    · have hdeq : d = (q + 1) / 2 := by dsimp only [d]; omega
      have h2d : r ≤ 2 * d := by omega
      have h4 := Nat.mul_le_mul h2d h2d
      have h10 : 10 * r ≤ r * r := Nat.mul_le_mul_right r r10
      have h4' : 2 * d * (2 * d) = 4 * (d * d) := by ring
      omega
  have hcond : 2 ≤ d ∧ d < r ∧ 2 * r - 1 ≤ d * d := ⟨by omega, hd_lt, hsq⟩
  rw [ite_eq_left hcond]
  unfold depth
  have hdiv0 := Nat.zero_le (d * (q - d) / r)
  omega

private theorem fastTP_group_sound {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    {groups : List (ℕ × List (ℕ × ℕ))}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (rq : r ≤ q) (hk1 : 1 ≤ k) (half : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hok : cCheckFastTPGroups q r k (cAllowance q (k + 2)) groups = true)
    (hcov : cGroupsCoverE groups e = true) :
    r ≤ (bfs D V u (k + 2)).card + (e + allowance q (k + 2)) := by
  unfold cGroupsCoverE at hcov
  obtain ⟨grp, hgrp_mem, hgrp_any⟩ := List.any_eq_true.mp hcov
  obtain ⟨iv, hiv_mem, hiv_in⟩ := List.any_eq_true.mp hgrp_any
  simp only [ble_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hiv_in
  obtain ⟨heLo, heHi⟩ := hiv_in
  unfold cCheckFastTPGroups at hok
  have hgrp_ok := List.all_eq_true.mp hok grp hgrp_mem
  simp only [forceList_eq, ble_eq_decide, blt_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hgrp_ok
  obtain ⟨⟨⟨⟨hd2, hdr⟩, hdk⟩, hda⟩, hivs_ok⟩ := hgrp_ok
  have hiv_ok := List.all_eq_true.mp hivs_ok iv hiv_mem
  rw [cAllowance_eq] at hiv_ok
  have hfast := cCheckFastTab_twoPiece_imp hd2 hdr rq hdk hda hiv_ok
  exact checkFastEBkRelV_sound free hu reg hd2 hdr rq hk1 half heLo heHi low prev hInd hfast

private theorem fastDP_group_sound {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    {groups : List (ℕ × List (ℕ × ℕ))}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (rq : r ≤ q) (hk1 : 1 ≤ k) (half : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hok : cCheckFastDPGroups q r k (cAllowance q (k + 2)) groups = true)
    (hcov : cGroupsCoverE groups e = true) :
    r ≤ (bfs D V u (k + 2)).card + (e + allowance q (k + 2)) := by
  unfold cGroupsCoverE at hcov
  obtain ⟨grp, hgrp_mem, hgrp_any⟩ := List.any_eq_true.mp hcov
  obtain ⟨iv, hiv_mem, hiv_in⟩ := List.any_eq_true.mp hgrp_any
  simp only [ble_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hiv_in
  obtain ⟨heLo, heHi⟩ := hiv_in
  unfold cCheckFastDPGroups at hok
  have hgrp_ok := List.all_eq_true.mp hok grp hgrp_mem
  simp only [forceList_eq, ble_eq_decide, blt_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hgrp_ok
  obtain ⟨⟨hd2, hdr⟩, hivs_ok⟩ := hgrp_ok
  have hiv_ok := List.all_eq_true.mp hivs_ok iv hiv_mem
  rw [cAllowance_eq, cCheckFastTab_eq] at hiv_ok
  exact checkFastEBkRelV_sound free hu reg hd2 hdr rq hk1 half heLo heHi low prev hInd hiv_ok

theorem cCheckCell_sound {cc : CellCert} (r10 : 10 ≤ cc.r) (rq : cc.r ≤ cc.q)
    (hstrip : cc.q ≤ 2 * cc.r - 3)
    (hok : cCheckCell cc = true)
    (hInd : ∀ m, 1 ≤ m → m < cc.r → CHdegAt cc.q m) : CHdegAt cc.q cc.r := by
  unfold cCheckCell at hok
  simp only [forceNat_eq, ble_eq_decide] at hok
  obtain ⟨hlevels, hcover⟩ := Bool.and_eq_true_iff.mp hok
  apply ch_of_successors (by omega) rq hInd
  intro k deep half D V u e free hu reg low prev
  by_cases her : cc.r ≤ e
  · omega
  have he : e < cc.r := by omega
  have hK2 : 2 ≤ K cc.q cc.r := two_le_K r10 rq
  have hk1 : 1 ≤ k := by omega
  have hcov_k := List.all_eq_true.mp hcover k (List.mem_range.mpr (by omega))
  have hnot_deep : decide (k + 2 ≤ cK cc.q cc.r) = false := by
    rw [cK_eq]; exact decide_eq_false (by omega)
  rw [hnot_deep, Bool.false_or] at hcov_k
  obtain ⟨lc, hlc_mem, hlc_k⟩ := List.any_eq_true.mp hcov_k
  have hk_eq : lc.k = k := beq_iff_eq.mp hlc_k
  have hlc_ok := List.all_eq_true.mp hlevels lc hlc_mem
  unfold cCheckLevel at hlc_ok
  simp only [forceNat_eq] at hlc_ok
  rw [hk_eq] at hlc_ok
  cases hmode : lc.mode with
  | dtz d t z =>
    rw [hmode] at hlc_ok; dsimp only at hlc_ok
    rw [cCheckDTZ_eq] at hlc_ok
    have hstep := checkDTZ_sound free hu reg rq le_rfl hstrip half low prev hInd hlc_ok
    omega
  | fastTwoPiece groups =>
    rw [hmode] at hlc_ok; dsimp only at hlc_ok
    obtain ⟨htp_ok, hcov_e⟩ := Bool.and_eq_true_iff.mp hlc_ok
    have he_cov := List.all_eq_true.mp hcov_e e (List.mem_range.mpr he)
    exact fastTP_group_sound free hu reg rq hk1 half low prev hInd htp_ok he_cov
  | full fastTP fastDP hardEs =>
    rw [hmode] at hlc_ok; dsimp only at hlc_ok
    obtain ⟨h123, hcov_e⟩ := Bool.and_eq_true_iff.mp hlc_ok
    obtain ⟨h12, hhard_ok⟩ := Bool.and_eq_true_iff.mp h123
    obtain ⟨htp_ok, hdp_ok⟩ := Bool.and_eq_true_iff.mp h12
    have he_chk := List.all_eq_true.mp hcov_e e (List.mem_range.mpr he)
    rcases Bool.or_eq_true_iff.mp he_chk with hfast_cov | hhard_cov
    · rcases Bool.or_eq_true_iff.mp hfast_cov with htp_cov | hdp_cov
      · exact fastTP_group_sound free hu reg rq hk1 half low prev hInd htp_ok htp_cov
      · exact fastDP_group_sound free hu reg rq hk1 half low prev hInd hdp_ok hdp_cov
    · obtain ⟨hc, hhc_mem, hhc_e⟩ := List.any_eq_true.mp hhard_cov
      have he_eq : hc.e = e := beq_iff_eq.mp hhc_e
      have hhc_ok := List.all_eq_true.mp hhard_ok hc hhc_mem
      unfold cCheckHardE at hhc_ok
      simp only [forceNat_eq, ble_eq_decide] at hhc_ok
      rw [he_eq, cAllowance_eq] at hhc_ok
      obtain ⟨hrd, hcov_N⟩ := Bool.and_eq_true_iff.mp hhc_ok
      obtain ⟨hranges_ok, hdz_ok⟩ := Bool.and_eq_true_iff.mp hrd
      set N := (bfs D V u (k + 1)).card with hN_def
      have hN1 : 1 ≤ N := layer_next_pos free hu reg (by omega) rq hk1 half hInd prev he
      have hPeq := puncture_next_card D V u k
      have hPge := low u hu k (by omega)
      have hNle : N ≤ cc.r + e := by rw [Nat.mul_succ] at prev; omega
      set nLo := if decide (k ≤ 1) = true then cc.r + e else 1
      have hnLo_le : nLo ≤ N := by
        dsimp only [nLo]
        split_ifs with hk_le1
        · have hk_eq1 : k = 1 := by have := of_decide_eq_true hk_le1; omega
          have hP1 : (puncture D V u 1).card = cc.r := by
            rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hu, reg u hu]
          dsimp only [N]
          rw [hk_eq1] at hPeq prev ⊢
          rw [hP1] at hPeq
          rw [Nat.mul_succ] at prev
          omega
        · exact hN1
      have hN_chk := List.all_eq_true.mp hcov_N (N - nLo) (List.mem_range.mpr (by omega))
      rw [show nLo + (N - nLo) = N by omega] at hN_chk
      rcases Bool.or_eq_true_iff.mp hN_chk with hramp_cov | hdz_cov
      · obtain ⟨rng, hrng_mem, hrng_in⟩ := List.any_eq_true.mp hramp_cov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng_in
        obtain ⟨hlo, hhi⟩ := hrng_in
        have hrng_ok := List.all_eq_true.mp hranges_ok rng hrng_mem
        have hrc := cCheckRampRange_sound hrng_ok hlo hhi
        exact rampCheckZ_sound free hu reg rq hk1 (by omega) low prev hInd hrc
      · obtain ⟨hNeq_b, hsome⟩ := Bool.and_eq_true_iff.mp hdz_cov
        have hNeq : N = cc.r + e := beq_iff_eq.mp hNeq_b
        cases hdz_eq : hc.dz with
        | none => simp [hdz_eq] at hsome
        | some w =>
          rcases w with ⟨b, ds, dsSub⟩
          simp only [hdz_eq] at hdz_ok
          have hdz_true := cDropZeroCheck_imp hdz_ok
          have hUk : (puncture D V u k).card = cc.r * k := by
            rw [Nat.mul_succ] at prev; omega
          exact dropZeroCheck_sound free hu reg (by omega) rq hk1 half low hUk prev hInd hdz_true

/-! ### 3. Unconditional Strong Induction Assembly (`∀ q r, r ≤ q → CHdegAt q r`) -/

theorem above_diagonal_all_deg {q r : ℕ} (rq : r ≤ q) : CHdegAt q r := by
  induction r using Nat.strong_induction_on generalizing q with
  | h r ih =>
    have hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m := fun m _ hm => ih m hm (by omega)
    by_cases hr0 : r = 0
    · subst hr0; exact ch_base_zero q
    by_cases hr9 : r ≤ 9
    · exact ch_base_r_le_9 (by omega) hr9 rq
    by_cases hstrip : 2 * r - 6 < q
    · exact ch_above_top_strip (by omega) hstrip
    by_cases htail : 90 ≤ r ∨ r + 13 ≤ q ∨ 89 * r ^ 2 < q ^ 3
    · exact ch_analytic_tail rq htail hInd
    · have hcov := finite_box_covered
      unfold finiteBoxCovered at hcov
      have h1 := List.all_eq_true.mp hcov (r - 10) (List.mem_range.mpr (by omega))
      dsimp only at h1
      rw [show 10 + (r - 10) = r by omega] at h1
      have h2 := List.all_eq_true.mp h1 (q - r) (List.mem_range.mpr (by omega))
      rw [show r + (q - r) = q by omega] at h2
      have hnot : ¬ (2 * r - 6 < q ∨ 89 * r * r < q * q * q) := by
        push Not at htail ⊢
        exact ⟨by omega, by nlinarith only [htail.2.2,
          show r ^ 2 = r * r by ring, show q ^ 3 = q * q * q by ring]⟩
      have hfalse : decide (2 * r - 6 < q ∨ 89 * r * r < q * q * q) = false := decide_eq_false hnot
      rw [hfalse, Bool.false_or] at h2
      obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp h2
      obtain ⟨cc, hcc_mem, hcc_pair⟩ := List.mem_map.mp hp_mem
      have hq_eq : cc.q = q := by
        have := (Bool.and_eq_true_iff.mp hp_eq).1
        rw [← hcc_pair] at this; exact beq_iff_eq.mp this
      have hr_eq : cc.r = r := by
        have := (Bool.and_eq_true_iff.mp hp_eq).2
        rw [← hcc_pair] at this; exact beq_iff_eq.mp this
      have hcc_ok := List.all_eq_true.mp allCells_ok cc hcc_mem
      rw [← hq_eq, ← hr_eq]
      exact cCheckCell_sound (by omega) (by omega) (by omega) hcc_ok (by rw [hq_eq, hr_eq]; exact hInd)

end LeanCH.AboveDiagonal

/-! ### 4. Public Theorem Exports in `LeanCH.Results` -/

namespace LeanCH.Results

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal

/-- **Complete Above-the-Diagonal Caccetta–Häggkvist Theorem (vertex-set form):**
For every `r ≤ q` (all `q, r : ℕ`), every nonempty `q`-free digraph with minimum out-degree
at least `r` has strictly more than `q * r` vertices. -/
theorem above_diagonal_all {q r : ℕ} (rq : r ≤ q) : CHdegAt q r :=
  above_diagonal_all_deg rq

/-- **Complete Above-the-Diagonal Caccetta–Häggkvist Theorem (`r ≤ ⌈n / r⌉` form):**
Every loopless digraph on `n > 0` vertices with minimum out-degree `r ≥ 1` and `r ≤ ⌈n / r⌉`
contains a directed cycle of length at most `⌈n / r⌉`. -/
theorem ch_of_deg_le_ceilDiv {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 1 ≤ r)
    (diag : r ≤ CH.ceilDiv n r) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  classical
  by_contra hno
  let q := CH.ceilDiv n r
  have hfree : QFree D (range n) q := qfree_of_noShort loopless hno
  have hne : (range n).Nonempty := ⟨0, mem_range.mpr order⟩
  have hdeg : ∀ v ∈ range n, r ≤ (outN D (range n) v).card := by
    intro v hv
    obtain ⟨L, hLlen, hLnd, hLsub⟩ := degree v (mem_range.mp hv)
    have hsub : L.toFinset ⊆ outN D (range n) v := by
      intro w hw
      obtain ⟨hwn, hdw⟩ := hLsub w (List.mem_toFinset.mp hw)
      exact mem_outN.mpr ⟨mem_range.mpr hwn, hdw⟩
    have hc : L.toFinset.card = r := by rw [List.toFinset_card_of_nodup hLnd, hLlen]
    exact hc ▸ card_le_card hsub
  have hbig := above_diagonal_all diag D (range n) hne hdeg hfree
  rw [card_range] at hbig
  have hle : n ≤ CH.ceilDiv n r * r := by
    unfold CH.ceilDiv
    have := Nat.lt_div_mul_add (a := n + r - 1) (by omega : 0 < r)
    omega
  omega

/-- **Complete Above-the-Diagonal Caccetta–Häggkvist Theorem (`n ≥ r² - r + 1` form):**
Every loopless digraph on `n > 0` vertices with minimum out-degree `r ≥ 1` and `r * (r - 1) < n`
contains a directed cycle of length at most `⌈n / r⌉`. Zero open cells anywhere in `q ≥ r`! -/
theorem ch_above_diagonal {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 1 ≤ r)
    (above : r * (r - 1) < n) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  apply ch_of_deg_le_ceilDiv D order positive _ loopless degree
  unfold CH.ceilDiv
  apply (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr
  have hmul : r * r = r * (r - 1) + r := by
    calc r * r = r * ((r - 1) + 1) := by congr 1; omega
      _ = r * (r - 1) + r := by rw [Nat.mul_succ]
  omega

end LeanCH.Results

/-- info: 'LeanCH.Results.above_diagonal_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.above_diagonal_all

/-- info: 'LeanCH.Results.ch_of_deg_le_ceilDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_of_deg_le_ceilDiv

/-- info: 'LeanCH.Results.ch_above_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_above_diagonal
