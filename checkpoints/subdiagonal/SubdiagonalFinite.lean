import checkpoints.subdiagonal.SubdiagCerts
import checkpoints.subdiagonal.LinearCollarRelV
import checkpoints.subdiagonal.CompleteFanDichotomy

/-!
# Soundness Bridge & Unconditional All-`q` Subdiagonal Closures
(`checkpoints/subdiagonal/SubdiagonalFinite.lean`)

Connects the zero-import kernel-verified boxes in `SubdiagCerts` to the analytic symbolic tails
in `CollarRelV`, `LinearCollarRelV`, and `CompleteFanDichotomy`, exporting four unconditional
all-`q` theorems:

1. **`subdiag1_collar_floor_ge_46` (Theorem 1):**
   For ALL `46 ≤ q`, every `q`-free `(q + 1)`-out-regular host satisfies
   `|puncture(u, j)| ≥ (q + 1) * j - j / 2` for all `j ≤ q - q / 2`.
2. **`subdiag_lin_collar_floor_q2_ge_38` (Theorem 2A):**
   For ALL `38 ≤ q`, every `q`-free `(q + 2)`-out-regular host satisfies
   `|puncture(u, j)| ≥ (q + 1) * j + 1` for all `1 ≤ j ≤ q - q / 2`.
3. **`subdiag1_forces_complete_fan_ge_45` (Theorem 3):**
   For ALL `45 ≤ q`, every nonempty `q`-free `(q + 1)`-out-regular host with
   `|V| ≤ q * (q + 1)` MUST contain a `C_{q+1}` complete fan `(N, T)`.
4. **`biregular_subdiag1_ch_ge_45` (Theorem 3 + M1 Bi-Regular Subdiagonal CH):**
   For ALL `45 ≤ q`, every nonempty `q`-free `(q + 1)`-bi-regular digraph has
   `q * (q + 1) < |V|`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results
open LeanCH.Subdiagonal.Certs

/-! ### 1. Exact Bridge from `SubdiagCerts` to `Subdiagonal` -/

private theorem cForceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : cForceNat x f = f x := by
  cases x <;> rfl

private theorem cForceBool_eq {α : Type} (b : Bool) (f : Bool → α) : cForceBool b f = f b := by
  cases b <;> rfl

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

private theorem cBillSubdiag_eq {q : ℕ} (hq : 1 ≤ q) (r loss nCard d : ℕ) :
    cBillSubdiag q r loss nCard d = billSubdiag q r loss nCard d := by
  unfold cBillSubdiag billSubdiag
  simp only [cForceNat_eq, cNatMax_eq, cPeelCap_eq hq]

private theorem cDpStep_eq (q d Mp Mc : ℕ) : cDpStep q d Mp Mc = dpStep q d Mp Mc false := by
  unfold cDpStep dpStep
  simp only [cForceNat_eq, ble_eq_decide, blt_eq_decide, cNatMax_eq, cNatMin_eq, Nat.le_zero,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.max_zero]
  by_cases h0 : Mc = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : Mc ≤ q * d <;> by_cases h2 : 0 < Mc - Mp <;> simp [h1, h2]

private theorem dpStep_zero_of_gt {q d Mp Mc : ℕ} (hq : 0 < q) (hgt : q * d < Mc) :
    dpStep q d Mp Mc false = 0 := by
  unfold dpStep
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
        unfold dpStep at h0 ⊢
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

private theorem cFloor_zero_eq (q s : ℕ) : cFloor 0 q s = (q + 1) * s := rfl
private theorem cFloor_one_eq (q s : ℕ) : cFloor 1 q s = pAlt q s := rfl
private theorem cFloor_two_eq (q s : ℕ) : cFloor 2 q s = pLin (q + 2) s := by
  unfold cFloor cPLinQ2 pLin
  rw [ble_eq_decide]
  by_cases hs : s = 0
  · simp [hs]
  · simp [hs]

private theorem cDpRaw_eq (mode q r d a t : ℕ) :
    cDpRaw mode q r d a t = dpRawSubdiag q r d a (cFloor mode q) t := by
  unfold cDpRaw dpRawSubdiag
  simp only [cForceNat_eq, ble_eq_decide, cNatMax_eq, cDpStep_eq, cDpIter_eq]
  by_cases hat : a ≤ t <;> by_cases ht1 : 1 ≤ t <;> simp [hat, ht1]

private theorem cDpMonoListAux_eq (mode q r d a : ℕ) :
    ∀ (rem t curMax : ℕ) (acc : List ℕ),
      (t = 0 → curMax = 0) →
      (1 ≤ t → curMax = dpMonoSubdiag q r d a (cFloor mode q) (t - 1)) →
      cDpMonoListAux mode q r d a rem t curMax acc =
        acc.reverse ++ (List.range rem).map (fun j => dpMonoSubdiag q r d a (cFloor mode q) (t + j))
  | 0, _, _, acc, _, _ => by simp [cDpMonoListAux]
  | rem + 1, t, curMax, acc, h0, h1 => by
    unfold cDpMonoListAux
    rw [cDpRaw_eq, cNatMax_eq, cForceNat_eq]
    have hnxt : max curMax (dpRawSubdiag q r d a (cFloor mode q) t) =
        dpMonoSubdiag q r d a (cFloor mode q) t := by
      cases t with
      | zero => rw [h0 rfl, Nat.zero_max]; rfl
      | succ t' => rw [h1 (Nat.succ_pos t'), Nat.add_sub_cancel]; rfl
    rw [hnxt, cDpMonoListAux_eq mode q r d a rem (t + 1) _ _ (by omega) (by intro _; simp)]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.range_succ_eq_map,
        List.map_cons, List.map_map]
    congr 2
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    congr 1; omega

private theorem cDpMonoList_eq (mode q r d a k : ℕ) :
    cDpMonoList mode q r d a k = (List.range k).map (dpMonoSubdiag q r d a (cFloor mode q)) := by
  unfold cDpMonoList
  rw [cDpMonoListAux_eq mode q r d a k 0 0 [] (fun _ => rfl) (by omega)]
  simp

private theorem cEllSubdiag_eq (mode q r k b nCard loss j : ℕ) :
    cEllSubdiag mode q r k b nCard loss j = ellSubdiag r k b nCard loss (cFloor mode q) j := by
  unfold cEllSubdiag ellSubdiag
  simp only [cForceNat_eq, ble_eq_decide]
  by_cases h1 : b ≤ k - j
  · simp [h1]
  · by_cases h2 : k - j = b - 1 <;> simp [h1, h2]

/-! ### 2. Monotonicity Lemmas (`dpMono` in `a`, `billSubdiag` / `gSubdiag` in `(loss, N)`, Parabola Endpoints) -/

private theorem dpIter_ge_start (q d : ℕ) :
    ∀ steps Mp Mc, Mc ≤ dpIter q d steps Mp Mc false
  | 0, _, _ => le_rfl
  | steps + 1, Mp, Mc => by
    unfold dpIter
    split_ifs
    · exact le_rfl
    · exact (Nat.le_add_right _ _).trans (dpIter_ge_start q d steps Mc _)

private theorem dpIter_mono_steps (q d : ℕ) :
    ∀ {s1 s2 : ℕ} (Mp Mc : ℕ), s1 ≤ s2 →
      dpIter q d s1 Mp Mc false ≤ dpIter q d s2 Mp Mc false
  | 0, s2, Mp, Mc, _ => dpIter_ge_start q d s2 Mp Mc
  | s1 + 1, 0, _, _, h => by omega
  | s1 + 1, s2 + 1, Mp, Mc, h => by
    unfold dpIter
    split_ifs
    · exact le_rfl
    · exact dpIter_mono_steps q d Mc _ (by omega)

/-- Clean linear lower bound on `dpIter`: if `1 ≤ δ ≤ M_curr - M_prev ≤ d`, then
`min (q * d - (d - 1) * d) (M_curr + s * δ) ≤ dpIter q d s M_prev M_curr false`. -/
private theorem dpIter_ge_min_cap {q d δ : ℕ} (hδ1 : 1 ≤ δ) :
    ∀ (s M_prev M_curr : ℕ),
      M_prev + δ ≤ M_curr → M_curr ≤ M_prev + d →
      min (q * d - (d - 1) * d) (M_curr + s * δ) ≤ dpIter q d s M_prev M_curr false
  | 0, _, M_curr, _, _ => by simp [dpIter]
  | s + 1, M_prev, M_curr, hlo, hhi => by
    by_cases hcap : q * d - (d - 1) * d ≤ M_curr
    · exact (min_le_left _ _).trans (hcap.trans (dpIter_ge_start q d (s + 1) M_prev M_curr))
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
      have ih := dpIter_ge_min_cap (q := q) (d := d) hδ1 s M_curr
        (M_curr + dpStep q d M_prev M_curr false) (by omega) (by omega)
      have hmul : M_curr + (s + 1) * δ ≤ M_curr + dpStep q d M_prev M_curr false + s * δ := by
        rw [Nat.add_mul, one_mul]; omega
      exact (min_le_min_left _ hmul).trans ih

private theorem cDpLinBound_le_dpRaw {mode q r d a t : ℕ}
    (hstep : cFloor mode q (t + 1) ≤ cFloor mode q t + r) :
    cDpLinBound mode q r d a t ≤ dpRawSubdiag q r d a (cFloor mode q) t := by
  unfold cDpLinBound dpRawSubdiag
  simp only [cForceNat_eq, ble_eq_decide, cNatMin_eq]
  by_cases hat : a ≤ t
  · simp [hat]
  · simp only [hat, ↓reduceIte]
    set Pt := cFloor mode q t
    set delta := min d (cFloor mode q (t + 1) + d - r - Pt)
    set Mp := if 1 ≤ t then cFloor mode q (t - 1) else 0
    set Mc1 := max (Pt + dpStep q d Mp Pt false) (max Pt (cFloor mode q (t + 1) + d - r))
    by_cases hd0 : delta = 0
    · simp only [Nat.le_zero, hd0]
      exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans
        (dpIter_ge_start q d (a - (t + 1)) Pt Mc1)
    · simp only [Nat.le_zero, hd0]
      have hstep_le : dpStep q d Mp Pt false ≤ d := dpStep_le_d q d Mp Pt false
      have hMc1_hi : Mc1 ≤ Pt + d := max_le (by omega) (max_le (by omega) (by omega))
      have hMc1_lo : Pt + delta ≤ Mc1 := by
        have h1 : delta ≤ cFloor mode q (t + 1) + d - r - Pt := min_le_right _ _
        have h2 : cFloor mode q (t + 1) + d - r ≤ Mc1 :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      have ih := dpIter_ge_min_cap (q := q) (d := d) (δ := delta) (by omega)
        (a - (t + 1)) Pt Mc1 hMc1_lo hMc1_hi
      have hmul : Pt + (a - t) * delta ≤ Mc1 + (a - (t + 1)) * delta := by
        have hsub : a - t = (a - (t + 1)) + 1 := by omega
        rw [hsub, Nat.add_mul, one_mul]; omega
      exact (min_le_min_left _ hmul).trans ih

private theorem dpRawSubdiag_mono_a {q r d a1 a2 t : ℕ} {P : ℕ → ℕ}
    (hta : t < a1) (ha : a1 ≤ a2) :
    dpRawSubdiag q r d a1 P t ≤ dpRawSubdiag q r d a2 P t := by
  unfold dpRawSubdiag
  have h1 : ¬ a1 ≤ t := by omega
  have h2 : ¬ a2 ≤ t := by omega
  simp only [h1, h2, ↓reduceIte]
  exact dpIter_mono_steps q d _ _ (by omega)

private theorem dpMonoSubdiag_mono_a {q r d a1 a2 : ℕ} {P : ℕ → ℕ} (ha : a1 ≤ a2) :
    ∀ t, t < a1 → dpMonoSubdiag q r d a1 P t ≤ dpMonoSubdiag q r d a2 P t
  | 0, ht => dpRawSubdiag_mono_a ht ha
  | t + 1, ht =>
    max_le_max (dpMonoSubdiag_mono_a ha t (by omega)) (dpRawSubdiag_mono_a ht ha)

private theorem peelCap_add_sub (q a : ℕ) :
    ∀ h, peelCap q (a + h) - peelCap q a = ∑ j ∈ Finset.range h, (a + j) / q
  | 0 => by simp
  | h + 1 => by
    have hstep : peelCap q (a + (h + 1)) = peelCap q (a + h) + (a + h) / q := by
      rw [show a + (h + 1) = (a + h) + 1 by omega]; rfl
    rw [hstep, sum_range_succ, Nat.sub_add_comm (peelCap_mono (Nat.le_add_right a h)),
      peelCap_add_sub q a h]

private theorem peelCap_sub_mono {q n1 n2 h1 h2 : ℕ}
    (hh1 : h1 ≤ n1) (hh2 : h2 ≤ n2) (hh : h1 ≤ h2) (hbase : n1 - h1 ≤ n2 - h2) :
    peelCap q n1 - peelCap q (n1 - h1) ≤ peelCap q n2 - peelCap q (n2 - h2) := by
  have e1 : peelCap q n1 - peelCap q (n1 - h1) = ∑ j ∈ Finset.range h1, (n1 - h1 + j) / q := by
    have := peelCap_add_sub q (n1 - h1) h1
    rwa [Nat.sub_add_cancel hh1] at this
  have e2 : peelCap q n2 - peelCap q (n2 - h2) = ∑ j ∈ Finset.range h2, (n2 - h2 + j) / q := by
    have := peelCap_add_sub q (n2 - h2) h2
    rwa [Nat.sub_add_cancel hh2] at this
  rw [e1, e2]
  calc ∑ j ∈ Finset.range h1, (n1 - h1 + j) / q
      ≤ ∑ j ∈ Finset.range h1, (n2 - h2 + j) / q :=
        sum_le_sum fun j _ => Nat.div_le_div_right (by omega)
    _ ≤ ∑ j ∈ Finset.range h2, (n2 - h2 + j) / q :=
        sum_le_sum_of_subset (Finset.range_mono hh)

theorem billSubdiag_mono_N_anti_loss {q r loss1 loss2 n1 n2 d : ℕ}
    (hn1 : 1 ≤ n1) (hn : n1 ≤ n2) (hloss : loss1 ≤ loss2) (hdr : d ≤ r) :
    billSubdiag q r loss2 n1 d ≤ billSubdiag q r loss1 n2 d := by
  unfold billSubdiag
  dsimp only
  set h1 := max 1 (n1 + d - r)
  set h2 := max 1 (n2 + d - r)
  have hh1 : h1 ≤ n1 := by dsimp only [h1]; omega
  have hh2 : h2 ≤ n2 := by dsimp only [h2]; omega
  have hh : h1 ≤ h2 := by dsimp only [h1, h2]; omega
  have hbase : n1 - h1 ≤ n2 - h2 := by dsimp only [h1, h2]; omega
  have hp := peelCap_sub_mono (q := q) hh1 hh2 hh hbase
  have hm : h1 * (d - (loss2 + 1)) ≤ h2 * (d - (loss1 + 1)) :=
    Nat.mul_le_mul hh (by omega)
  omega

theorem ellSubdiag_anti_N_mono_loss {r k b n1 n2 loss1 loss2 j : ℕ} {P : ℕ → ℕ}
    (hn : n1 ≤ n2) (hloss : loss1 ≤ loss2) :
    ellSubdiag r k b n2 loss1 P j ≤ ellSubdiag r k b n1 loss2 P j := by
  unfold ellSubdiag
  dsimp only
  split_ifs <;> omega

theorem deltaMaxSubdiag_anti_N_mono_loss {q r k b n1 n2 loss1 loss2 j : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hn1 : 1 ≤ n1) (hn : n1 ≤ n2) (hloss : loss1 ≤ loss2) (hds : ∀ d ∈ ds, d ≤ r) :
    deltaMaxSubdiag q r k b n2 loss1 P ds j ≤ deltaMaxSubdiag q r k b n1 loss2 P ds j := by
  unfold deltaMaxSubdiag
  suffices ∀ (a1 a2 : ℕ) (l : List ℕ), a1 ≤ a2 → (∀ d ∈ l, d ≤ r) →
      l.foldl (fun acc d => max acc (deltaSubdiag q r k b n2 loss1 d P j)) a1 ≤
      l.foldl (fun acc d => max acc (deltaSubdiag q r k b n1 loss2 d P j)) a2 from
    this 0 0 ds le_rfl hds
  intro a1 a2 l
  induction l generalizing a1 a2 with
  | nil => intro h _; exact h
  | cons d rest ih =>
    intro h hl
    simp only [List.foldl_cons]
    apply ih _ _ _ (fun d' hd' => hl d' (List.mem_cons_of_mem d hd'))
    apply max_le_max h
    unfold deltaSubdiag
    exact Nat.sub_le_sub_left
      (billSubdiag_mono_N_anti_loss hn1 hn hloss (hl d List.mem_cons_self)) _

theorem gSubdiag_anti_N_mono_loss {q r k b n1 n2 loss1 loss2 j : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hn1 : 1 ≤ n1) (hn : n1 ≤ n2) (hloss : loss1 ≤ loss2) (hds : ∀ d ∈ ds, d ≤ r) :
    gSubdiag q r k b n2 loss1 P ds j ≤ gSubdiag q r k b n1 loss2 P ds j := by
  unfold gSubdiag
  have h1 := ellSubdiag_anti_N_mono_loss (r := r) (k := k) (b := b) (P := P) (j := j) hn hloss
  have h2 := deltaMaxSubdiag_anti_N_mono_loss (q := q) (r := r) (k := k) (b := b) (P := P) (j := j)
    hn1 hn hloss hds
  exact_mod_cast Nat.add_le_add (max_le_max h1 h2) h1

/-- Convexity of the parabola `x ↦ (P + x)(P + x - 1) - x * g`: bounded by its two endpoints. -/
theorem quad_le_max_endpoints {P g x xLo xHi : ℤ} (h1 : xLo ≤ x) (h2 : x ≤ xHi) :
    (P + x) * (P + x - 1) - x * g ≤
      max ((P + xLo) * (P + xLo - 1) - xLo * g) ((P + xHi) * (P + xHi - 1) - xHi * g) := by
  set M := max ((P + xLo) * (P + xLo - 1) - xLo * g) ((P + xHi) * (P + xHi - 1) - xHi * g)
  have hLo : (P + xLo) * (P + xLo - 1) - xLo * g ≤ M := le_max_left _ _
  have hHi : (P + xHi) * (P + xHi - 1) - xHi * g ≤ M := le_max_right _ _
  rcases eq_or_lt_of_le (le_trans h1 h2) with heq | hlt
  · have : x = xLo := by linarith
    rw [this]; exact hLo
  · have hpos : 0 < xHi - xLo := by linarith
    have hmul : (xHi - xLo) * ((P + x) * (P + x - 1) - x * g) ≤ (xHi - xLo) * M := by
      have hid : (xHi - x) * ((P + xLo) * (P + xLo - 1) - xLo * g) +
          (x - xLo) * ((P + xHi) * (P + xHi - 1) - xHi * g) -
          (xHi - xLo) * ((P + x) * (P + x - 1) - x * g) =
          (xHi - xLo) * ((x - xLo) * (xHi - x)) := by ring
      have hsq : 0 ≤ (xHi - xLo) * ((x - xLo) * (xHi - x)) := by
        exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      have hb1 : (xHi - x) * ((P + xLo) * (P + xLo - 1) - xLo * g) ≤ (xHi - x) * M :=
        mul_le_mul_of_nonneg_left hLo (by linarith)
      have hb2 : (x - xLo) * ((P + xHi) * (P + xHi - 1) - xHi * g) ≤ (x - xLo) * M :=
        mul_le_mul_of_nonneg_left hHi (by linarith)
      linarith
    exact le_of_mul_le_mul_left hmul hpos

/-! ### 3. Tier 0 & Tier 1 Lazy-Scan Extractors & Soundness -/

private theorem cLowDepthEndAux_sound (mode q kMax : ℕ) :
    ∀ rem kStart k, kStart ≤ k → k < cLowDepthEndAux mode q kMax rem kStart →
      cCheckLowDepth mode q k = true
  | 0, kStart, k, h1, h2 => by unfold cLowDepthEndAux at h2; omega
  | rem + 1, kStart, k, h1, h2 => by
    unfold cLowDepthEndAux at h2
    rw [blt_eq_decide] at h2
    by_cases hgt : kMax < kStart
    · simp [hgt] at h2; omega
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
      cases hc : cCheckLowDepth mode q kStart with
      | false => simp [hc] at h2; omega
      | true =>
        simp only [hc, ↓reduceIte] at h2
        by_cases heq : k = kStart
        · rw [heq]; exact hc
        · exact cLowDepthEndAux_sound mode q kMax rem (kStart + 1) k (by omega) h2

private theorem cLowDepthEnd_sound (mode q k : ℕ) (hk1 : 1 ≤ k) (hlt : k < cLowDepthEnd mode q) :
    cCheckLowDepth mode q k = true := by
  unfold cLowDepthEnd at hlt
  rw [cForceNat_eq] at hlt
  exact cLowDepthEndAux_sound mode q (q - q / 2 - 2) (q - q / 2 - 2) 1 k hk1 hlt

private theorem cO1LazyP0_sound (useLin : Bool) (q k d a : ℕ) :
    ∀ (rem t0 curMax sumM sumP : ℕ) (ok1 ok2 : Bool),
      1 ≤ t0 →
      (t0 = 1 → curMax = 0) →
      (2 ≤ t0 → curMax ≤ dpMonoSubdiag q (q + 1) d a (fun s => (q + 1) * s) (t0 - 2)) →
      sumM ≤ ∑ i ∈ Finset.range (t0 - 1), dpMonoSubdiag q (q + 1) d a (fun s => (q + 1) * s) i →
      sumP = ∑ i ∈ Finset.range (t0 - 1), (q + 1) * i →
      cO1LazyP0 useLin q k d a rem t0 curMax sumM sumP ok1 ok2 = true →
      (ok1 = true ∨ ∃ t1, t0 ≤ t1 ∧ t1 < t0 + rem ∧
        4 * t1 * k * (q - 2) + (t1 + 2) * (t1 + 2) +
          4 * t1 * (t1 * (d * d + 1) + (∑ i ∈ Finset.range t1, (q + 1) * i) + t1 + 2) <
          4 * t1 * (∑ i ∈ Finset.range t1, dpMonoSubdiag q (q + 1) d a (fun s => (q + 1) * s) i)) ∧
      (ok2 = true ∨ ∃ z1, t0 ≤ z1 ∧ z1 < t0 + rem ∧
        k * (q - 2) + (z1 + 2) * q + z1 * (d + q + 2) +
          (∑ i ∈ Finset.range z1, (q + 1) * i) + z1 + 2 <
          ∑ i ∈ Finset.range z1, dpMonoSubdiag q (q + 1) d a (fun s => (q + 1) * s) i)
  | 0, _, _, _, _, ok1, ok2, _, _, _, _, _, h => by
    unfold cO1LazyP0 at h
    rw [Bool.and_eq_true] at h
    exact ⟨Or.inl h.1, Or.inl h.2⟩
  | rem + 1, t0, curMax, sumM, sumP, ok1, ok2, ht1, h0, h2, hsumM, hsumP, h => by
    unfold cO1LazyP0 at h
    simp only [cForceNat_eq, cForceBool_eq, cNatMax_eq, blt_eq_decide] at h
    set raw := if useLin = true then cDpLinBound 0 q (q + 1) d a (t0 - 1)
      else cDpRaw 0 q (q + 1) d a (t0 - 1)
    have hraw_le : raw ≤ dpRawSubdiag q (q + 1) d a (fun s => (q + 1) * s) (t0 - 1) := by
      dsimp only [raw]
      cases useLin with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [cDpRaw_eq]; rfl
      | true =>
        simp only [↓reduceIte]
        exact cDpLinBound_le_dpRaw (mode := 0) (r := q + 1) (by
          change (q + 1) * (t0 - 1 + 1) ≤ (q + 1) * (t0 - 1) + (q + 1)
          have : (q + 1) * (t0 - 1 + 1) = (q + 1) * (t0 - 1) + (q + 1) := by ring
          omega)
    have hm_le : max curMax raw ≤
        dpMonoSubdiag q (q + 1) d a (fun s => (q + 1) * s) (t0 - 1) := by
      rcases (by omega : t0 = 1 ∨ 2 ≤ t0) with rfl | ht2
      · rw [h0 rfl, Nat.zero_max]; exact hraw_le
      · rw [show t0 - 1 = (t0 - 2) + 1 by omega]
        exact max_le_max (h2 ht2) (by simpa only [show t0 - 1 = (t0 - 2) + 1 by omega] using hraw_le)
    have hsumM' : sumM + max curMax raw ≤
        ∑ i ∈ Finset.range t0, dpMonoSubdiag q (q + 1) d a (fun s => (q + 1) * s) i := by
      rw [show t0 = (t0 - 1) + 1 by omega, sum_range_succ]
      exact Nat.add_le_add hsumM hm_le
    have hsumP' : sumP + cP0 q (t0 - 1) = ∑ i ∈ Finset.range t0, (q + 1) * i := by
      rw [hsumP, show t0 = (t0 - 1) + 1 by omega, sum_range_succ, Nat.add_sub_cancel]; rfl
    set c1 := decide (4 * t0 * k * (q - 2) + (t0 + 2) * (t0 + 2) +
      4 * t0 * (t0 * (d * d + 1) + (sumP + cP0 q (t0 - 1)) + t0 + 2) <
      4 * t0 * (sumM + max curMax raw))
    set c2 := decide (k * (q - 2) + (t0 + 2) * q + t0 * (d + q + 2) +
      (sumP + cP0 q (t0 - 1)) + t0 + 2 < sumM + max curMax raw)
    have h1_lift : c1 = true →
        4 * t0 * k * (q - 2) + (t0 + 2) * (t0 + 2) +
          4 * t0 * (t0 * (d * d + 1) + (∑ i ∈ Finset.range t0, (q + 1) * i) + t0 + 2) <
          4 * t0 * ∑ i ∈ Finset.range t0, dpMonoSubdiag q (q + 1) d a (fun s => (q + 1) * s) i := by
      intro hc1
      have hlt := of_decide_eq_true hc1
      rw [hsumP'] at hlt
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left (4 * t0) hsumM')
    have h2_lift : c2 = true →
        k * (q - 2) + (t0 + 2) * q + t0 * (d + q + 2) +
          (∑ i ∈ Finset.range t0, (q + 1) * i) + t0 + 2 <
          ∑ i ∈ Finset.range t0, dpMonoSubdiag q (q + 1) d a (fun s => (q + 1) * s) i := by
      intro hc2
      have hlt := of_decide_eq_true hc2
      rw [hsumP'] at hlt
      exact lt_of_lt_of_le hlt hsumM'
    by_cases hboth : ((ok1 || c1) && (ok2 || c2)) = true
    · obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.mp hboth
      constructor
      · rcases Bool.or_eq_true_iff.mp ho1 with h1' | hc1
        · exact Or.inl h1'
        · exact Or.inr ⟨t0, le_rfl, by omega, h1_lift hc1⟩
      · rcases Bool.or_eq_true_iff.mp ho2 with h2' | hc2
        · exact Or.inl h2'
        · exact Or.inr ⟨t0, le_rfl, by omega, h2_lift hc2⟩
    · simp only [hboth] at h
      have ih := cO1LazyP0_sound useLin q k d a rem (t0 + 1) (max curMax raw)
        (sumM + max curMax raw) (sumP + cP0 q (t0 - 1)) (ok1 || c1) (ok2 || c2)
        (by omega) (by omega)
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

private theorem cO1LazyPAlt_sound (useLin : Bool) (q k d a : ℕ) :
    ∀ (rem t0 curMax sumMq sumP : ℕ) (ok1 ok2 : Bool),
      1 ≤ t0 →
      (t0 = 1 → curMax = 0) →
      (2 ≤ t0 → curMax ≤ dpMonoSubdiag q (q + 1) d a (pAlt q) (t0 - 2)) →
      sumMq ≤ ∑ i ∈ Finset.range (t0 - 1), (dpMonoSubdiag q (q + 1) d a (pAlt q) i + q) →
      sumP = ∑ i ∈ Finset.range (t0 - 1), pAlt q (i + 1) →
      cO1LazyPAlt useLin q k d a rem t0 curMax sumMq sumP ok1 ok2 = true →
      (ok1 = true ∨ ∃ t1, t0 ≤ t1 ∧ t1 < t0 + rem ∧
        4 * q * t1 * (q + 1) * k * q + (2 * k + q * (t1 + 2)) * (2 * k + q * (t1 + 2)) +
          4 * q * q * t1 * (t1 * d * d + ∑ i ∈ Finset.range t1, pAlt q (i + 1)) <
          4 * q * q * t1 * ∑ i ∈ Finset.range t1, (dpMonoSubdiag q (q + 1) d a (pAlt q) i + q)) ∧
      (ok2 = true ∨ ∃ z1, t0 ≤ z1 ∧ z1 < t0 + rem ∧
        (q + 1) * k * q + (2 * k + q * (z1 + 2)) * q +
          q * (z1 * (d + q + 1) + ∑ i ∈ Finset.range z1, pAlt q (i + 1)) <
          q * ∑ i ∈ Finset.range z1, (dpMonoSubdiag q (q + 1) d a (pAlt q) i + q))
  | 0, _, _, _, _, ok1, ok2, _, _, _, _, _, h => by
    unfold cO1LazyPAlt at h; rw [Bool.and_eq_true] at h; exact ⟨Or.inl h.1, Or.inl h.2⟩
  | rem + 1, t0, curMax, sumMq, sumP, ok1, ok2, ht1, h0, h2, hsumM, hsumP, h => by
    unfold cO1LazyPAlt at h
    simp only [cForceNat_eq, cForceBool_eq, cNatMax_eq, blt_eq_decide] at h
    set raw := if useLin = true then cDpLinBound 1 q (q + 1) d a (t0 - 1)
      else cDpRaw 1 q (q + 1) d a (t0 - 1)
    have hraw_le : raw ≤ dpRawSubdiag q (q + 1) d a (pAlt q) (t0 - 1) := by
      dsimp only [raw]
      cases useLin with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [cDpRaw_eq]; rfl
      | true =>
        simp only [↓reduceIte]
        exact cDpLinBound_le_dpRaw (mode := 1) (r := q + 1) (by
          change pAlt q (t0 - 1 + 1) ≤ pAlt q (t0 - 1) + (q + 1)
          unfold pAlt
          have hdiv : (t0 - 1) / 2 ≤ (t0 - 1 + 1) / 2 := Nat.div_le_div_right (by omega)
          have hmul : (q + 1) * (t0 - 1 + 1) = (q + 1) * (t0 - 1) + (q + 1) := by ring
          omega)
    have hm_le : max curMax raw ≤ dpMonoSubdiag q (q + 1) d a (pAlt q) (t0 - 1) := by
      rcases (by omega : t0 = 1 ∨ 2 ≤ t0) with rfl | ht2
      · rw [h0 rfl, Nat.zero_max]; exact hraw_le
      · rw [show t0 - 1 = (t0 - 2) + 1 by omega]
        exact max_le_max (h2 ht2) (by simpa only [show t0 - 1 = (t0 - 2) + 1 by omega] using hraw_le)
    have hsumM' : sumMq + max curMax raw + q ≤
        ∑ i ∈ Finset.range t0, (dpMonoSubdiag q (q + 1) d a (pAlt q) i + q) := by
      rw [show t0 = (t0 - 1) + 1 by omega, sum_range_succ]; omega
    have hsumP' : sumP + cPAlt q t0 = ∑ i ∈ Finset.range t0, pAlt q (i + 1) := by
      rw [hsumP, show t0 = (t0 - 1) + 1 by omega, sum_range_succ, Nat.add_sub_cancel]; rfl
    set m := max curMax raw
    set c1 := decide (4 * q * t0 * (q + 1) * k * q +
      (2 * k + q * (t0 + 2)) * (2 * k + q * (t0 + 2)) +
      4 * q * q * t0 * (t0 * d * d + (sumP + cPAlt q t0)) < 4 * q * q * t0 * (sumMq + m + q))
    set c2 := decide ((q + 1) * k * q + (2 * k + q * (t0 + 2)) * q +
      q * (t0 * (d + q + 1) + (sumP + cPAlt q t0)) < q * (sumMq + m + q))
    have h1_lift : c1 = true →
        4 * q * t0 * (q + 1) * k * q + (2 * k + q * (t0 + 2)) * (2 * k + q * (t0 + 2)) +
          4 * q * q * t0 * (t0 * d * d + ∑ i ∈ Finset.range t0, pAlt q (i + 1)) <
          4 * q * q * t0 * ∑ i ∈ Finset.range t0, (dpMonoSubdiag q (q + 1) d a (pAlt q) i + q) := by
      intro hc1; have hlt := of_decide_eq_true hc1; rw [hsumP'] at hlt
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left (4 * q * q * t0) hsumM')
    have h2_lift : c2 = true →
        (q + 1) * k * q + (2 * k + q * (t0 + 2)) * q +
          q * (t0 * (d + q + 1) + ∑ i ∈ Finset.range t0, pAlt q (i + 1)) <
          q * ∑ i ∈ Finset.range t0, (dpMonoSubdiag q (q + 1) d a (pAlt q) i + q) := by
      intro hc2; have hlt := of_decide_eq_true hc2; rw [hsumP'] at hlt
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left q hsumM')
    by_cases hboth : ((ok1 || c1) && (ok2 || c2)) = true
    · obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.mp hboth
      constructor
      · rcases Bool.or_eq_true_iff.mp ho1 with h1' | hc1
        · exact Or.inl h1'
        · exact Or.inr ⟨t0, le_rfl, by omega, h1_lift hc1⟩
      · rcases Bool.or_eq_true_iff.mp ho2 with h2' | hc2
        · exact Or.inl h2'
        · exact Or.inr ⟨t0, le_rfl, by omega, h2_lift hc2⟩
    · simp only [hboth] at h
      have ih := cO1LazyPAlt_sound useLin q k d a rem (t0 + 1) m (sumMq + m + q) (sumP + cPAlt q t0)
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

private theorem cO1LazyPLin_sound (useLin : Bool) (q k d a : ℕ) :
    ∀ (rem t0 curMax sumMr sumP : ℕ) (ok1 ok2 : Bool),
      1 ≤ t0 →
      (t0 = 1 → curMax = 0) →
      (2 ≤ t0 → curMax ≤ dpMonoSubdiag q (q + 2) d a (pLin (q + 2)) (t0 - 2)) →
      sumMr ≤ ∑ i ∈ Finset.range (t0 - 1), (dpMonoSubdiag q (q + 2) d a (pLin (q + 2)) i + (q + 1)) →
      sumP = ∑ i ∈ Finset.range (t0 - 1), pLin (q + 2) (i + 1) →
      cO1LazyPLin useLin q k d a rem t0 curMax sumMr sumP ok1 ok2 = true →
      (ok1 = true ∨ ∃ t1, t0 ≤ t1 ∧ t1 < t0 + rem ∧
        4 * t1 * (k * (q + 1 - 5) + 4) + (t1 + 2) * (t1 + 2) +
          4 * t1 * (t1 * (d * d + 1) + (∑ i ∈ Finset.range t1, pLin (q + 2) (i + 1)) + t1 + 2) <
          4 * t1 * ∑ i ∈ Finset.range t1, (dpMonoSubdiag q (q + 2) d a (pLin (q + 2)) i + (q + 1))) ∧
      (ok2 = true ∨ ∃ z1, t0 ≤ z1 ∧ z1 < t0 + rem ∧
        k * (q + 1 - 5) + 4 + (z1 + 2) * q + z1 * (d + (q + 1) + (q + 2)) +
          (∑ i ∈ Finset.range z1, pLin (q + 2) (i + 1)) + z1 + 2 <
          ∑ i ∈ Finset.range z1, (dpMonoSubdiag q (q + 2) d a (pLin (q + 2)) i + (q + 1)))
  | 0, _, _, _, _, ok1, ok2, _, _, _, _, _, h => by
    unfold cO1LazyPLin at h; rw [Bool.and_eq_true] at h; exact ⟨Or.inl h.1, Or.inl h.2⟩
  | rem + 1, t0, curMax, sumMr, sumP, ok1, ok2, ht1, h0, h2, hsumM, hsumP, h => by
    unfold cO1LazyPLin at h
    simp only [cForceNat_eq, cForceBool_eq, cNatMax_eq, blt_eq_decide] at h
    have hfloor : cFloor 2 q = pLin (q + 2) := funext (cFloor_two_eq q)
    set raw := if useLin = true then cDpLinBound 2 q (q + 2) d a (t0 - 1)
      else cDpRaw 2 q (q + 2) d a (t0 - 1)
    have hraw_le : raw ≤ dpRawSubdiag q (q + 2) d a (pLin (q + 2)) (t0 - 1) := by
      dsimp only [raw]
      cases useLin with
      | false =>
        have := cDpRaw_eq 2 q (q + 2) d a (t0 - 1)
        rw [hfloor] at this
        simpa only [Bool.false_eq_true, ↓reduceIte] using this.le
      | true =>
        simp only [↓reduceIte]
        have hstep : cFloor 2 q (t0 - 1 + 1) ≤ cFloor 2 q (t0 - 1) + (q + 2) := by
          rw [cFloor_two_eq, cFloor_two_eq]; unfold pLin
          by_cases h0' : t0 - 1 = 0
          · simp [h0']
          · have h1' : t0 - 1 + 1 ≠ 0 := by omega
            simp only [h0', h1', ↓reduceIte]
            have : (q + 2 - 1) * (t0 - 1 + 1) = (q + 2 - 1) * (t0 - 1) + (q + 2 - 1) := by ring
            omega
        have := cDpLinBound_le_dpRaw (mode := 2) (r := q + 2) (d := d) (a := a) (t := t0 - 1) hstep
        rwa [hfloor] at this
    have hm_le : max curMax raw ≤ dpMonoSubdiag q (q + 2) d a (pLin (q + 2)) (t0 - 1) := by
      rcases (by omega : t0 = 1 ∨ 2 ≤ t0) with rfl | ht2
      · rw [h0 rfl, Nat.zero_max]; exact hraw_le
      · rw [show t0 - 1 = (t0 - 2) + 1 by omega]
        exact max_le_max (h2 ht2) (by simpa only [show t0 - 1 = (t0 - 2) + 1 by omega] using hraw_le)
    have hsumM' : sumMr + max curMax raw + (q + 1) ≤
        ∑ i ∈ Finset.range t0, (dpMonoSubdiag q (q + 2) d a (pLin (q + 2)) i + (q + 1)) := by
      rw [show t0 = (t0 - 1) + 1 by omega, sum_range_succ]; omega
    have hsumP' : sumP + cPLinQ2 q t0 = ∑ i ∈ Finset.range t0, pLin (q + 2) (i + 1) := by
      rw [hsumP, show t0 = (t0 - 1) + 1 by omega, sum_range_succ, Nat.add_sub_cancel]
      have : cPLinQ2 q (t0 - 1 + 1) = pLin (q + 2) (t0 - 1 + 1) := cFloor_two_eq q (t0 - 1 + 1)
      rw [show t0 - 1 + 1 = t0 by omega] at this ⊢; rw [this]
    set m := max curMax raw
    set c1 := decide (4 * t0 * (k * (q + 1 - 5) + 4) + (t0 + 2) * (t0 + 2) +
      4 * t0 * (t0 * (d * d + 1) + (sumP + cPLinQ2 q t0) + t0 + 2) < 4 * t0 * (sumMr + m + (q + 1)))
    set c2 := decide (k * (q + 1 - 5) + 4 + (t0 + 2) * q + t0 * (d + (q + 1) + (q + 2)) +
      (sumP + cPLinQ2 q t0) + t0 + 2 < sumMr + m + (q + 1))
    have h1_lift : c1 = true →
        4 * t0 * (k * (q + 1 - 5) + 4) + (t0 + 2) * (t0 + 2) +
          4 * t0 * (t0 * (d * d + 1) + (∑ i ∈ Finset.range t0, pLin (q + 2) (i + 1)) + t0 + 2) <
          4 * t0 * ∑ i ∈ Finset.range t0, (dpMonoSubdiag q (q + 2) d a (pLin (q + 2)) i + (q + 1)) := by
      intro hc1; have hlt := of_decide_eq_true hc1; rw [hsumP'] at hlt
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left (4 * t0) hsumM')
    have h2_lift : c2 = true →
        k * (q + 1 - 5) + 4 + (t0 + 2) * q + t0 * (d + (q + 1) + (q + 2)) +
          (∑ i ∈ Finset.range t0, pLin (q + 2) (i + 1)) + t0 + 2 <
          ∑ i ∈ Finset.range t0, (dpMonoSubdiag q (q + 2) d a (pLin (q + 2)) i + (q + 1)) := by
      intro hc2; have hlt := of_decide_eq_true hc2; rw [hsumP'] at hlt
      exact lt_of_lt_of_le hlt hsumM'
    by_cases hboth : ((ok1 || c1) && (ok2 || c2)) = true
    · obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.mp hboth
      constructor
      · rcases Bool.or_eq_true_iff.mp ho1 with h1' | hc1
        · exact Or.inl h1'
        · exact Or.inr ⟨t0, le_rfl, by omega, h1_lift hc1⟩
      · rcases Bool.or_eq_true_iff.mp ho2 with h2' | hc2
        · exact Or.inl h2'
        · exact Or.inr ⟨t0, le_rfl, by omega, h2_lift hc2⟩
    · simp only [hboth] at h
      have ih := cO1LazyPLin_sound useLin q k d a rem (t0 + 1) m (sumMr + m + (q + 1)) (sumP + cPLinQ2 q t0)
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

/-! ### 4. Tier 1 Soundness Theorems (All 3 Modes) -/

/-- Split `∑ j ∈ Icc 1 k, F j` into `t ∈ range m` (`j = k - t`) and `t ∈ Ico m (k - 1)` plus `j = 1`. -/
private theorem sum_Icc_split_tail {k m : ℕ} {c : ℤ} (F : ℕ → ℤ) (hm : m < k)
    (h1 : 0 ≤ F 1) (hmid : ∀ j, 2 ≤ j → j ≤ k - m → c ≤ F j) :
    (∑ t ∈ Finset.range m, F (k - t)) + ((k - 1 - m : ℕ) : ℤ) * c ≤ ∑ j ∈ Icc 1 k, F j := by
  have hdisj1 : Disjoint (Icc 1 1) (Icc 2 (k - m)) := by
    apply disjoint_left.mpr; intro x hx1 hx2; have := (mem_Icc.mp hx1).2; have := (mem_Icc.mp hx2).1; omega
  have hdisj2 : Disjoint (Icc 1 (k - m)) (Icc (k - m + 1) k) := by
    apply disjoint_left.mpr; intro x hx1 hx2; have := (mem_Icc.mp hx1).2; have := (mem_Icc.mp hx2).1; omega
  have hU1 : Icc 1 (k - m) = Icc 1 1 ∪ Icc 2 (k - m) := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hU2 : Icc 1 k = Icc 1 (k - m) ∪ Icc (k - m + 1) k := by
    ext x; simp only [mem_Icc, mem_union]; omega
  rw [hU2, sum_union hdisj2, hU1, sum_union hdisj1, Icc_self, sum_singleton]
  have htail : ∑ t ∈ Finset.range m, F (k - t) = ∑ j ∈ Icc (k - m + 1) k, F j := by
    refine sum_bij (fun t _ => k - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [mem_range] at ht; rw [mem_Icc]; omega
    · intro t1 ht1 t2 ht2 h; rw [mem_range] at ht1 ht2; omega
    · intro j hj; obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj; exact ⟨k - j, mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hmid_le : ((k - 1 - m : ℕ) : ℤ) * c ≤ ∑ j ∈ Icc 2 (k - m), F j := by
    calc ((k - 1 - m : ℕ) : ℤ) * c = ∑ _j ∈ Icc 2 (k - m), c := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 1; omega
      _ ≤ ∑ j ∈ Icc 2 (k - m), F j := sum_le_sum fun j hj => hmid j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  linarith

/-- Tier 1 (`cCheckO1Lim 0`) soundness for `P₀` in a complete-fan-free host! -/
theorem checkO1P0_sound {D : CH.Digraph} {V : Finset ℕ} {useLin : Bool} {u q k kRef lim d e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T')
    (hk2 : 2 ≤ k) (hkRef : k ≤ kRef) (hkRef_q : kRef + 2 ≤ q - q / 2) (hlim : lim < k)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → (q + 1) * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = (q + 1) * (k + 1) + e)
    (hcert : cCheckO1Lim useLin 0 q kRef lim d = true) :
    (q + 1) * (k + 2) ≤ (puncture D V u (k + 2)).card := by
  classical
  unfold cCheckO1Lim at hcert
  simp only [cForceNat_eq, ble_eq_decide, beq_iff_eq, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte] at hcert
  by_cases hd2 : 2 ≤ d
  · simp only [hd2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hdq : d ≤ q
    · simp only [hdq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
      have hscan := cO1LazyP0_sound useLin q kRef d (q - kRef) lim 1 0 0 0 false false le_rfl
        (fun _ => rfl) (by omega) (by simp) (by simp) hcert
      obtain ⟨h1, h2⟩ := hscan
      obtain ⟨t1, ht1_lo, ht1_hi, hcond1⟩ := h1.resolve_left (by decide)
      obtain ⟨z1, hz1_lo, hz1_hi, hcond2⟩ := h2.resolve_left (by decide)
      -- Lift sums from `a_ref = q - kRef` to `a = q - k` (`t1, z1 ≤ lim < k ≤ q - kRef`).
      have hM_le : ∀ n ≤ lim,
          ∑ i ∈ Finset.range n, dpMonoSubdiag q (q + 1) d (q - kRef) (fun s => (q + 1) * s) i ≤
          ∑ i ∈ Finset.range n, dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i := by
        intro n hn
        refine sum_le_sum fun i hi => dpMonoSubdiag_mono_a (by omega) i (by rw [mem_range] at hi; omega)
      have hcond1' : 4 * t1 * k * (q - 2) + (t1 + 2) * (t1 + 2) +
          4 * t1 * (t1 * (d * d + 1) + (∑ i ∈ Finset.range t1, (q + 1) * i) + t1 + 2) <
          4 * t1 * ∑ i ∈ Finset.range t1, dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i := by
        have hm1 : 4 * t1 * k * (q - 2) ≤ 4 * t1 * kRef * (q - 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkRef)
        have hm2 := Nat.mul_le_mul_left (4 * t1) (hM_le t1 (by omega))
        omega
      have hcond2' : k * (q - 2) + (z1 + 2) * q + z1 * (d + q + 2) +
          (∑ i ∈ Finset.range z1, (q + 1) * i) + z1 + 2 <
          ∑ i ∈ Finset.range z1, dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i := by
        have hm1 : k * (q - 2) ≤ kRef * (q - 2) := Nat.mul_le_mul_right _ hkRef
        have hm2 := hM_le z1 (by omega)
        omega
      -- Now run the `RelV` contradiction!
      have hnxt := puncture_next_card D V u (k + 1)
      rw [show k + 1 + 1 = k + 2 by omega] at hnxt
      by_contra! hfail
      have he : e ≤ q := by
        have : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
        omega
      have hshort : (bfs D V u (k + 2)).card + e < q + 1 := by
        have : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
        omega
      have hPge := low u hu k (by omega)
      let x := (puncture D V u k).card - (q + 1) * k
      have hUcard : (puncture D V u k).card = (q + 1) * k + x := by dsimp only [x]; omega
      set N := bfs D V u (k + 1)
      have hNcard : N.card + x = (q + 1) + e := by
        have := puncture_next_card D V u k
        have : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
        dsimp only [N]; omega
      have hP0_mono : ∀ s, (q + 1) * s ≤ (q + 1) * (s + 1) := fun s => Nat.mul_le_mul_left _ (Nat.le_succ s)
      have hNpos : 1 ≤ N.card := by
        have h1 : q + 1 ≤ (q + 1) * (k + 1) := Nat.le_mul_of_pos_right (q + 1) (by omega)
        exact layer_next_pos_subdiag (P := fun s => (q + 1) * s) (r := q + 1) free hu (by omega) (by omega)
          (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
      have hN2q1 : N.card ≤ 2 * q + 1 := by omega
      have hnq : N.card ≤ q * q := by nlinarith only [hN2q1, hq12]
      have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card = q + 1) := by
        by_cases he0 : e = 0
        · by_cases hNq : N.card ≤ q
          · left; rw [Nat.div_eq_of_lt (by omega)]; omega
          · right; exact ⟨he0, by omega⟩
        · left
          by_cases he1 : e = 1
          · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
          · have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
      have hrel := closed_layer_relV_sum_noFan (L := bfs D V u) (q := q) (k := k)
        (b := k) (loss := e) (P := fun s => (q + 1) * s) (ds := [d]) free (by omega) (by omega)
        (by omega) le_rfl (by omega) (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
        (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
          (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
        (fun v hv => (reg v hv).ge) noFan hP0_mono (fun v hv s hs => low v hv s (by omega))
        hshort hNpos hnq hsafe_or (by intro d' hd'; rw [List.mem_singleton.mp hd']; exact ⟨hd2, hdq⟩)
      have habel := abel_antitone_lower (L := bfs D V u) (P := fun s => (q + 1) * s)
        (g := gSubdiag q (q + 1) k k N.card e (fun s => (q + 1) * s) [d]) (k := k) (x := x)
        (by omega) (by simp) (fun a _ b _ hne => bfs_disj a b hne)
        (fun j _ hjk => low u hu j (by omega)) hUcard
        (fun j _ hjk => gSubdiag_antitone_j hP0_mono (by omega) (by omega))
      let g := gSubdiag q (q + 1) k k N.card e (fun s => (q + 1) * s) [d]
      let f : ℕ → ℤ := fun j => g j - 2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))
      have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = (((q + 1) * k + x : ℕ) : ℤ) := by
        exact_mod_cast hUcard
      have hrhs := p0_abel_rhs (q := q) (k := k) (e := e) (x := x) (nCard := N.card) hNcard
      have hf_sum : ((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k ≤
          ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) +
            (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) := by
        have hdiff_eq : ∀ j ∈ Icc 1 k,
            (((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) := by
          intro j hj
          have hj1 := (mem_Icc.mp hj).1
          have hmul : (q + 1) * j = (q + 1) * (j - 1) + (q + 1) := by
            have hj_eq : j = (j - 1) + 1 := by omega
            conv_lhs => rw [hj_eq]
            ring
          rw [hmul, Nat.cast_add]; ring
        have hsplit : (∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) * g j) +
            (x : ℤ) * g k =
            (((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k) +
            ((∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
              (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ)))) +
              (x : ℤ) * (2 * ((((q + 1 : ℕ) : ℤ)) - (N.card : ℤ)))) := by
          have h1 : ∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) * g j =
              ((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, f j) +
              ∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
                (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))) := by
            rw [mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun j hj => by rw [hdiff_eq j hj]; dsimp only [f]; ring
          have h2 : g k = f k + 2 * ((((q + 1 : ℕ) : ℤ)) - (N.card : ℤ)) := by
            dsimp only [f]; rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]; ring
          rw [h1, h2]; ring
        dsimp only at hrhs hrel; rw [hUZ] at hrel
        linarith only [hrel, habel, hsplit, hrhs]
      -- Pointwise lower bounds on `f j`:
      have hf1 : 0 ≤ f 1 := by
        dsimp only [f, g, gSubdiag, ellSubdiag]
        have h1 : ¬ k ≤ k - 1 := by omega
        simp only [h1, ↓reduceIte, show k - 1 + 1 = k by omega]
        have hle : (((q + 1) * k : ℕ) : ℤ) - (N.card : ℤ) ≤ (((q + 1) * k - N.card : ℕ) : ℤ) := by omega
        have hmax : ((((q + 1) * k - N.card : ℕ) : ℤ)) ≤
            ((max ((q + 1) * k - N.card) (deltaMaxSubdiag q (q + 1) k k N.card e (fun s => (q + 1) * s) [d] 1) : ℕ) : ℤ) := by
          exact_mod_cast le_max_left _ _
        rw [Nat.cast_add]; linarith only [hle, hmax]
      have hell_boost : ∀ j, 2 ≤ j → j ≤ k →
          ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ)) + (e : ℤ) + 1 ≤
          (ellSubdiag (q + 1) k k N.card e (fun s => (q + 1) * s) j : ℤ) := by
        intro j hj2 hjk
        unfold ellSubdiag
        have h1 : ¬ k ≤ k - j := by omega
        have h2 : ¬ k - j = k - 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hstep : (q + 1) * (k - j + 2) + e + 1 - (q + 1) = (q + 1) * (k - j + 1) + e + 1 := by
          have : (q + 1) * (k - j + 2) = (q + 1) * (k - j + 1) + (q + 1) := by ring
          omega
        rw [hstep]; omega
      have hf_ge_2e : ∀ j, 2 ≤ j → j ≤ k → 2 * ((e : ℤ) + 1) ≤ f j := by
        intro j hj2 hjk
        have hb := hell_boost j hj2 hjk
        dsimp only [f, g, gSubdiag]
        have hmax : (ellSubdiag (q + 1) k k N.card e (fun s => (q + 1) * s) j : ℤ) ≤
            ((max (ellSubdiag (q + 1) k k N.card e (fun s => (q + 1) * s) j)
                  (deltaMaxSubdiag q (q + 1) k k N.card e (fun s => (q + 1) * s) [d] j) : ℕ) : ℤ) := by
          exact_mod_cast le_max_left _ _
        rw [Nat.cast_add]; linarith only [hb, hmax]
      have hNxZ : (N.card : ℤ) - ((q + 1 : ℕ) : ℤ) = (e : ℤ) - (x : ℤ) := by
        have : (N.card : ℤ) + (x : ℤ) = ((q + 1 : ℕ) : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
        linarith only [this]
      have hx_end : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) ≤
          (x : ℤ) * f k := by
        have hfk := hf_ge_2e k hk2 le_rfl
        have h4 : (0 : ℤ) ≤ (x : ℤ) * (f k - ((x : ℤ) - 1 + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)))) :=
          mul_nonneg (Nat.cast_nonneg x) (by linarith only [hfk, hNxZ, (Nat.cast_nonneg x : (0 : ℤ) ≤ x)])
        linarith only [h4]
      have hS_upper : ∑ j ∈ Icc 1 k, f j ≤ (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) := by
        have h1 : ((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, f j) ≤
            ((q + 1 : ℕ) : ℤ) * ((k : ℤ) * ((q : ℤ) + 2 * (e : ℤ))) := by
          linarith only [hf_sum, hx_end]
        exact le_of_mul_le_mul_left h1 (by positivity)
      have hf_dp : ∀ t, t ≤ k - 2 →
          (dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) t : ℤ) - (((q + 1) * t : ℕ) : ℤ) -
            ((billSubdiag q (q + 1) e N.card d : ℤ) + (x : ℤ) - (e : ℤ)) + ((e : ℤ) + 1) ≤ f (k - t) := by
        intro t ht
        have hj2 : 2 ≤ k - t := by omega
        have hjk : k - t ≤ k := Nat.sub_le k t
        have hb := hell_boost (k - t) hj2 hjk
        have hsub : k - (k - t) = t := by omega
        rw [hsub] at hb
        have hdm : (dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) t : ℤ) -
            (billSubdiag q (q + 1) e N.card d : ℤ) ≤
            (deltaMaxSubdiag q (q + 1) k k N.card e (fun s => (q + 1) * s) [d] (k - t) : ℤ) := by
          simp only [deltaMaxSubdiag, deltaSubdiag, List.foldl_cons, List.foldl_nil, hsub, Nat.zero_max]
          omega
        have hmax : (deltaMaxSubdiag q (q + 1) k k N.card e (fun s => (q + 1) * s) [d] (k - t) : ℤ) ≤
            ((max (ellSubdiag (q + 1) k k N.card e (fun s => (q + 1) * s) (k - t))
                  (deltaMaxSubdiag q (q + 1) k k N.card e (fun s => (q + 1) * s) [d] (k - t)) : ℕ) : ℤ) := by
          exact_mod_cast le_max_right _ _
        have hpeq : (((q + 1) * (t + 1) : ℕ) : ℤ) = (((q + 1) * t : ℕ) : ℤ) + ((q + 1 : ℕ) : ℤ) := by
          push_cast; ring
        dsimp only [f, g, gSubdiag]
        rw [hsub, Nat.cast_add]
        linarith only [hb, hdm, hmax, hNxZ, hpeq]
      have hbill := billSubdiag_p0_le hd2 hdq he hNcard hNpos
      by_cases hcase : d + q + 2 ≤ d * d - e * e + 1
      · -- Case 1 (`t1`)
        have hed : e < d := by
          by_contra hge
          have : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
          omega
        rw [max_eq_left hcase] at hbill
        have hbillZ : (billSubdiag q (q + 1) e N.card d : ℤ) + (x : ℤ) - (e : ℤ) ≤
            (d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1 := by
          have hsq : e * e ≤ d * d := Nat.mul_le_mul hed.le hed.le
          rw [Nat.cast_add, Nat.cast_sub hsq] at hbill; push_cast at hbill; linarith only [hbill]
        have hsp := sum_Icc_split_tail (k := k) (m := t1) f (by omega) hf1
          (fun j hj2 hjm => hf_ge_2e j hj2 (by omega))
        have htail : (∑ i ∈ Finset.range t1,
            ((dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i : ℤ) - (((q + 1) * i : ℕ) : ℤ))) -
            (t1 : ℤ) * ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1) + (t1 : ℤ) * ((e : ℤ) + 1) ≤
            ∑ i ∈ Finset.range t1, f (k - i) := by
          have hsum_step : ∑ i ∈ Finset.range t1,
              ((dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i : ℤ) - (((q + 1) * i : ℕ) : ℤ) -
                ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1) + ((e : ℤ) + 1)) ≤
              ∑ i ∈ Finset.range t1, f (k - i) := by
            refine sum_le_sum fun i hi => ?_
            have := hf_dp i (by rw [mem_range] at hi; omega)
            linarith only [this, hbillZ]
          simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum_step
          rw [sum_sub_distrib]
          linarith only [hsum_step]
        have hcond1Z : 4 * (t1 : ℤ) * (k : ℤ) * ((q : ℤ) - 2) + ((t1 : ℤ) + 2) * ((t1 : ℤ) + 2) +
            4 * (t1 : ℤ) * ((t1 : ℤ) * ((d : ℤ) * (d : ℤ) + 1) +
              (∑ i ∈ Finset.range t1, (((q + 1) * i : ℕ) : ℤ)) + (t1 : ℤ) + 2) <
            4 * (t1 : ℤ) * (∑ i ∈ Finset.range t1,
              (dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i : ℤ)) := by
          have hcast : ((4 * t1 * k * (q - 2) + (t1 + 2) * (t1 + 2) +
              4 * t1 * (t1 * (d * d + 1) + (∑ i ∈ Finset.range t1, (q + 1) * i) + t1 + 2) : ℕ) : ℤ) <
              ((4 * t1 * ∑ i ∈ Finset.range t1,
                dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i : ℕ) : ℤ) :=
            Nat.cast_lt.mpr hcond1'
          push_cast [Nat.cast_sub (show 2 ≤ q by omega)] at hcast ⊢
          linarith only [hcast]
        have hsubk : ((k - 1 - t1 : ℕ) : ℤ) = (k : ℤ) - 1 - (t1 : ℤ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsubk] at hsp
        have hcomb : (∑ i ∈ Finset.range t1, (dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i : ℤ)) -
            (∑ i ∈ Finset.range t1, (((q + 1) * i : ℕ) : ℤ)) -
            (t1 : ℤ) * ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1) +
            (2 * (k : ℤ) - 2 - (t1 : ℤ)) * ((e : ℤ) + 1) ≤ (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) := by
          rw [sum_sub_distrib] at htail
          linarith only [hsp, htail, hS_upper]
        have hmul4 := mul_le_mul_of_nonneg_left hcomb (show (0 : ℤ) ≤ 4 * (t1 : ℤ) by positivity)
        have hsq := sq_nonneg (2 * (t1 : ℤ) * (e : ℤ) - ((t1 : ℤ) + 2))
        linarith only [hmul4, hsq, hcond1Z]
      · -- Case 2 (`z1`)
        rw [max_eq_right (by omega)] at hbill
        have hbillZ : (billSubdiag q (q + 1) e N.card d : ℤ) + (x : ℤ) - (e : ℤ) ≤
            (d : ℤ) + (q : ℤ) + 2 := by push_cast at hbill; linarith only [hbill]
        have hsp := sum_Icc_split_tail (k := k) (m := z1) f (by omega) hf1
          (fun j hj2 hjm => hf_ge_2e j hj2 (by omega))
        have htail : (∑ i ∈ Finset.range z1,
            ((dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i : ℤ) - (((q + 1) * i : ℕ) : ℤ))) -
            (z1 : ℤ) * ((d : ℤ) + (q : ℤ) + 2) + (z1 : ℤ) * ((e : ℤ) + 1) ≤
            ∑ i ∈ Finset.range z1, f (k - i) := by
          have hsum_step : ∑ i ∈ Finset.range z1,
              ((dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i : ℤ) - (((q + 1) * i : ℕ) : ℤ) -
                ((d : ℤ) + (q : ℤ) + 2) + ((e : ℤ) + 1)) ≤
              ∑ i ∈ Finset.range z1, f (k - i) := by
            refine sum_le_sum fun i hi => ?_
            have := hf_dp i (by rw [mem_range] at hi; omega)
            linarith only [this, hbillZ]
          simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum_step
          rw [sum_sub_distrib]
          linarith only [hsum_step]
        have hcond2Z : (k : ℤ) * ((q : ℤ) - 2) + ((z1 : ℤ) + 2) * (q : ℤ) + (z1 : ℤ) * ((d : ℤ) + (q : ℤ) + 2) +
            (∑ i ∈ Finset.range z1, (((q + 1) * i : ℕ) : ℤ)) + (z1 : ℤ) + 2 <
            ∑ i ∈ Finset.range z1, (dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i : ℤ) := by
          have hcast : ((k * (q - 2) + (z1 + 2) * q + z1 * (d + q + 2) +
              (∑ i ∈ Finset.range z1, (q + 1) * i) + z1 + 2 : ℕ) : ℤ) <
              ((∑ i ∈ Finset.range z1,
                dpMonoSubdiag q (q + 1) d (q - k) (fun s => (q + 1) * s) i : ℕ) : ℤ) :=
            Nat.cast_lt.mpr hcond2'
          push_cast [Nat.cast_sub (show 2 ≤ q by omega)] at hcast ⊢
          linarith only [hcast]
        have hsubk : ((k - 1 - z1 : ℕ) : ℤ) = (k : ℤ) - 1 - (z1 : ℤ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsubk] at hsp
        rw [sum_sub_distrib] at htail
        have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast he
        have hecap : ((z1 : ℤ) + 2) * (e : ℤ) ≤ ((z1 : ℤ) + 2) * (q : ℤ) :=
          mul_le_mul_of_nonneg_left heZ (by positivity)
        linarith only [hsp, htail, hS_upper, hcond2Z, hecap]
    · simp [hdq] at hcert
  · simp [hd2] at hcert

/-- Tier 1 (`cCheckO1Lim 1`) soundness for `P_alt` (`r = q + 1`)! -/
theorem checkO1PAlt_sound {D : CH.Digraph} {V : Finset ℕ} {useLin : Bool} {u q k kRef lim d e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hk2 : 2 ≤ k) (hkRef : k ≤ kRef) (hkRef_q : kRef + 2 ≤ q - q / 2) (hlim : lim < k)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pAlt q j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pAlt q (k + 1) + e)
    (hcert : cCheckO1Lim useLin 1 q kRef lim d = true) :
    pAlt q (k + 2) ≤ (puncture D V u (k + 2)).card := by
  classical
  unfold cCheckO1Lim at hcert
  simp only [cForceNat_eq, ble_eq_decide, beq_iff_eq, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hcert
  by_cases hd2 : 2 ≤ d
  · simp only [hd2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hdq : d ≤ q
    · simp only [hdq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
      have hscan := cO1LazyPAlt_sound useLin q kRef d (q - kRef) lim 1 0 0 0 false false le_rfl
        (fun _ => rfl) (by omega) (by simp) (by simp) hcert
      obtain ⟨h1, h2⟩ := hscan
      obtain ⟨t1, ht1_lo, ht1_hi, hcond1⟩ := h1.resolve_left (by decide)
      obtain ⟨z1, hz1_lo, hz1_hi, hcond2⟩ := h2.resolve_left (by decide)
      have hM_le : ∀ n ≤ lim,
          ∑ i ∈ Finset.range n, (dpMonoSubdiag q (q + 1) d (q - kRef) (pAlt q) i + q) ≤
          ∑ i ∈ Finset.range n, (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i + q) := by
        intro n hn
        refine sum_le_sum fun i hi =>
          Nat.add_le_add_right (dpMonoSubdiag_mono_a (by omega) i (by rw [mem_range] at hi; omega)) q
      have hcond1' : 4 * q * t1 * (q + 1) * k * q +
          (2 * k + q * (t1 + 2)) * (2 * k + q * (t1 + 2)) +
          4 * q * q * t1 * (t1 * d * d + ∑ i ∈ Finset.range t1, pAlt q (i + 1)) <
          4 * q * q * t1 * ∑ i ∈ Finset.range t1, (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i + q) := by
        have hm1 : 4 * q * t1 * (q + 1) * k * q ≤ 4 * q * t1 * (q + 1) * kRef * q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkRef)
        have hgap : 2 * k + q * (t1 + 2) ≤ 2 * kRef + q * (t1 + 2) := by omega
        have hm2 := Nat.mul_le_mul hgap hgap
        have hm3 := Nat.mul_le_mul_left (4 * q * q * t1) (hM_le t1 (by omega))
        omega
      have hcond2' : (q + 1) * k * q + (2 * k + q * (z1 + 2)) * q +
          q * (z1 * (d + q + 1) + ∑ i ∈ Finset.range z1, pAlt q (i + 1)) <
          q * ∑ i ∈ Finset.range z1, (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i + q) := by
        have hm1 : (q + 1) * k * q ≤ (q + 1) * kRef * q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkRef)
        have hm2 : (2 * k + q * (z1 + 2)) * q ≤ (2 * kRef + q * (z1 + 2)) * q :=
          Nat.mul_le_mul_right _ (by omega)
        have hm3 := Nat.mul_le_mul_left q (hM_le z1 (by omega))
        omega
      -- RelV contradiction for `P_alt`!
      have hnxt := puncture_next_card D V u (k + 1)
      rw [show k + 1 + 1 = k + 2 by omega] at hnxt
      by_contra! hfail
      let dP1 := pAlt q (k + 1) - pAlt q k
      let dP2 := pAlt q (k + 2) - pAlt q (k + 1)
      have hdP_cases : (dP1 = q + 1 ∧ dP2 = q) ∨ (dP1 = q ∧ dP2 = q + 1) := by
        dsimp only [dP1, dP2]; rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · left
          exact ⟨by rw [show k = 2 * m by omega, pAlt_diff_even],
                 by rw [show k + 2 = 2 * (m + 1) by omega, show k + 1 = 2 * m + 1 by omega, pAlt_diff_odd]⟩
        · right
          exact ⟨by rw [show k + 1 = 2 * (m + 1) by omega, show k = 2 * m + 1 by omega, pAlt_diff_odd],
                 by rw [show k + 2 = 2 * (m + 1) + 1 by omega, show k + 1 = 2 * (m + 1) by omega, pAlt_diff_even]⟩
      have hdP1_bd : q ≤ dP1 ∧ dP1 ≤ q + 1 := by omega
      have hdP2_bd : q ≤ dP2 ∧ dP2 ≤ q + 1 := by omega
      have he : e < dP2 := by dsimp only [dP2]; omega
      let loss := e + ((q + 1) - dP2)
      have hshort : (bfs D V u (k + 2)).card + loss < q + 1 := by dsimp only [loss, dP2]; omega
      have hPge := low u hu k (by omega)
      let x := (puncture D V u k).card - pAlt q k
      have hUcard : (puncture D V u k).card = pAlt q k + x := by dsimp only [x]; omega
      set N := bfs D V u (k + 1)
      have hNcard : N.card + x = dP1 + e := by
        have := puncture_next_card D V u k; dsimp only [N, dP1]; omega
      have hP2_le : 2 * q + 1 ≤ pAlt q (k + 1) := by
        have := Nat.rec (motive := fun n => pAlt q 2 ≤ pAlt q (2 + n)) le_rfl
          (fun n ih => ih.trans (pAlt_mono q (2 + n))) (k - 1)
        rw [show 2 + (k - 1) = k + 1 by omega, pAlt_two] at this; exact this
      have hNpos : 1 ≤ N.card :=
        layer_next_pos_subdiag (P := pAlt q) (r := q + 1) free hu (by omega) (by omega)
          (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
      have hN2q : N.card ≤ 2 * q := by omega
      have hnq : N.card ≤ q * q := by nlinarith only [hN2q, hq12]
      have hsafe : (N.card - 1) / q ≤ loss := pAlt_safe (by omega) he hNcard
      have hrel := closed_layer_relV_sum_subdiag (L := bfs D V u) (q := q) (r := q + 1) (k := k)
        (b := k) (loss := loss) (P := pAlt q) (ds := [d]) free (by omega) (by omega) (by omega) le_rfl
        (by omega) (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
        (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
          (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
        (fun v hv => (reg v hv).ge) (pAlt_mono q) (fun v hv s hs => low v hv s (by omega))
        hshort hNpos hnq hsafe (by intro d' hd'; rw [List.mem_singleton.mp hd']; exact ⟨hd2, hdq, by omega⟩)
      have habel := abel_antitone_lower (L := bfs D V u) (P := pAlt q)
        (g := gSubdiag q (q + 1) k k N.card loss (pAlt q) [d]) (k := k) (x := x)
        (by omega) (pAlt_zero q) (fun a _ b _ hne => bfs_disj a b hne)
        (fun j _ hjk => low u hu j (by omega)) hUcard
        (fun j _ hjk => gSubdiag_antitone_j (pAlt_mono q) (by omega) (by omega))
      let g := gSubdiag q (q + 1) k k N.card loss (pAlt q) [d]
      let f : ℕ → ℤ := fun j => g j - 2 * ((pAlt q (k - j + 1) : ℤ) - (N.card : ℤ))
      have hf_sum : (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * f j) + (x : ℤ) * f k ≤
          ((q + 1 : ℕ) : ℤ) * k * ((q : ℤ) + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
            2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * x := by
        have hsplit : (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * g j) + (x : ℤ) * g k =
            ((∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * f j) + (x : ℤ) * f k) +
            ((∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) *
              (2 * ((pAlt q (k - j + 1) : ℤ) - (N.card : ℤ)))) +
              (x : ℤ) * (2 * ((pAlt q 1 : ℤ) - (N.card : ℤ)))) := by
          have h1 : ∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * g j =
              (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * f j) +
              ∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) *
                (2 * ((pAlt q (k - j + 1) : ℤ) - (N.card : ℤ))) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ => by dsimp only [f]; ring
          have h2 : g k = f k + 2 * ((pAlt q 1 : ℤ) - (N.card : ℤ)) := by
            dsimp only [f]; rw [Nat.sub_self, Nat.zero_add]; ring
          rw [h1, h2]; ring
        have hrhs := pAlt_abel_rhs (q := q) (k := k) (e := e) (x := x) (nCard := N.card) hNcard
        dsimp only at hrhs hrel
        have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = (pAlt q k : ℤ) + (x : ℤ) := by
          exact_mod_cast hUcard
        rw [hUZ] at hrel
        have hslack_nonneg : (0 : ℤ) ≤
            if k % 2 = 0 then 2 * ((k / 2 : ℕ) : ℤ) * ((e : ℤ) + q)
            else 2 * ((e : ℤ) * ((k / 2 : ℕ) : ℤ) + 2 * ((k / 2 : ℕ) : ℤ) * q + ((k / 2 : ℕ) : ℤ) + q + 1) := by
          split_ifs <;> positivity
        linarith only [hrel, habel, hsplit, hrhs, hslack_nonneg]
      have hf1 : 0 ≤ f 1 := by
        dsimp only [f, g, gSubdiag, ellSubdiag]
        have h1 : ¬ k ≤ k - 1 := by omega
        simp only [h1, ↓reduceIte, show k - 1 + 1 = k by omega]
        have hle : (pAlt q k : ℤ) - (N.card : ℤ) ≤ ((pAlt q k - N.card : ℕ) : ℤ) := by omega
        have hmax : ((pAlt q k - N.card : ℕ) : ℤ) ≤
            ((max (pAlt q k - N.card) (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] 1) : ℕ) : ℤ) := by
          exact_mod_cast le_max_left _ _
        rw [Nat.cast_add]; linarith only [hle, hmax]
      have hell_boost : ∀ j, 2 ≤ j → j ≤ k →
          ((pAlt q (k - j + 1) : ℤ) - (N.card : ℤ)) + (e : ℤ) ≤
          (ellSubdiag (q + 1) k k N.card loss (pAlt q) j : ℤ) := by
        intro j hj2 hjk
        unfold ellSubdiag
        have h1 : ¬ k ≤ k - j := by omega
        have h2 : ¬ k - j = k - 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hd : q ≤ pAlt q (k - j + 2) - pAlt q (k - j + 1) := by
          rcases Nat.even_or_odd (k - j + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [show k - j + 2 = 2 * m + 1 by omega, show k - j + 1 = 2 * m by omega, pAlt_diff_even]; omega
          · rw [show k - j + 2 = 2 * (m + 1) by omega, show k - j + 1 = 2 * m + 1 by omega, pAlt_diff_odd]
        have hle : pAlt q (k - j + 1) + e ≤ pAlt q (k - j + 2) + loss + 1 - (q + 1) := by
          dsimp only [loss]; omega
        omega
      have hf_ge_2e : ∀ j, 2 ≤ j → j ≤ k → 2 * (e : ℤ) ≤ f j := by
        intro j hj2 hjk
        have hb := hell_boost j hj2 hjk
        dsimp only [f, g, gSubdiag]
        have hmax : (ellSubdiag (q + 1) k k N.card loss (pAlt q) j : ℤ) ≤
            ((max (ellSubdiag (q + 1) k k N.card loss (pAlt q) j)
                  (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] j) : ℕ) : ℤ) := by
          exact_mod_cast le_max_left _ _
        rw [Nat.cast_add]; linarith only [hb, hmax]
      have hx_end : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) ≤
          (x : ℤ) * f k := by
        have hfk : (x : ℤ) - 1 + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) ≤ f k := by
          rcases hdP_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hloss_eq : loss = e + 1 := by dsimp only [loss]; omega
            have hN_eq : (N.card : ℤ) - ((q + 1 : ℕ) : ℤ) = (e : ℤ) - (x : ℤ) := by
              have : (N.card : ℤ) + (x : ℤ) = ((q + 1 : ℕ) : ℤ) + (e : ℤ) := by exact_mod_cast (h1 ▸ hNcard)
              linarith only [this]
            have hellk : ((pAlt q 1 : ℤ) - (N.card : ℤ)) + (e : ℤ) + 1 ≤
                (ellSubdiag (q + 1) k k N.card loss (pAlt q) k : ℤ) := by
              unfold ellSubdiag
              simp only [Nat.sub_self, show ¬ k ≤ 0 by omega, show ¬ (0 : ℕ) = k - 1 by omega,
                ↓reduceIte, Nat.zero_add, pAlt_two, pAlt_one, hloss_eq]
              omega
            have hfk2 : 2 * ((e : ℤ) + 1) ≤ f k := by
              dsimp only [f, g, gSubdiag]; rw [Nat.sub_self, Nat.zero_add, Nat.cast_add]
              have hmax : (ellSubdiag (q + 1) k k N.card loss (pAlt q) k : ℤ) ≤
                  ((max (ellSubdiag (q + 1) k k N.card loss (pAlt q) k)
                        (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] k) : ℕ) : ℤ) := by
                exact_mod_cast le_max_left _ _
              linarith only [hellk, hmax]
            linarith only [hfk2, hN_eq, (Nat.cast_nonneg x : (0 : ℤ) ≤ x)]
          · have hN_eq : (N.card : ℤ) - ((q + 1 : ℕ) : ℤ) = (e : ℤ) - (x : ℤ) - 1 := by
              have : (N.card : ℤ) + (x : ℤ) = (q : ℤ) + (e : ℤ) := by exact_mod_cast (h1 ▸ hNcard)
              push_cast; linarith only [this]
            have hfk2 := hf_ge_2e k hk2 le_rfl
            linarith only [hfk2, hN_eq, (Nat.cast_nonneg x : (0 : ℤ) ≤ x)]
        have h4 := mul_nonneg (Nat.cast_nonneg x) (sub_nonneg.mpr hfk)
        linarith only [h4]
      have hf_nonneg : ∀ j ∈ Icc 1 k, (0 : ℤ) ≤ f j := by
        intro j hj
        obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
        by_cases hj' : j = 1
        · rw [hj']; exact hf1
        · have := hf_ge_2e j (by omega) hjk; linarith only [this, (Nat.cast_nonneg e : (0 : ℤ) ≤ e)]
      have hS_upper : (q : ℤ) * (∑ j ∈ Icc 1 k, f j) ≤ ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) := by
        have hle : (q : ℤ) * (∑ j ∈ Icc 1 k, f j) ≤
            ∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * f j := by
          rw [mul_sum]
          refine sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right (pAlt_diff_ge q j (mem_Icc.mp hj).1) (hf_nonneg j hj)
        linarith only [hf_sum, hx_end, hle]
      have hNqZ : (q : ℤ) + (e : ℤ) - (x : ℤ) ≤ (N.card : ℤ) := by
        have h1 : (N.card : ℤ) + (x : ℤ) = (dP1 : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
        have h2 : (q : ℤ) ≤ (dP1 : ℤ) := by exact_mod_cast hdP1_bd.1
        linarith only [h1, h2]
      have hf_dp : ∀ t, t ≤ k - 2 →
          (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) t : ℤ) + (q : ℤ) - (pAlt q (t + 1) : ℤ) -
            ((billSubdiag q (q + 1) loss N.card d : ℤ) + (x : ℤ) - (e : ℤ)) + (e : ℤ) ≤ f (k - t) := by
        intro t ht
        have hj2 : 2 ≤ k - t := by omega
        have hjk : k - t ≤ k := Nat.sub_le k t
        have hb := hell_boost (k - t) hj2 hjk
        have hsub : k - (k - t) = t := by omega
        rw [hsub] at hb
        have hdm : (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) t : ℤ) -
            (billSubdiag q (q + 1) loss N.card d : ℤ) ≤
            (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] (k - t) : ℤ) := by
          simp only [deltaMaxSubdiag, deltaSubdiag, List.foldl_cons, List.foldl_nil, hsub, Nat.zero_max]
          omega
        have hmax : (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] (k - t) : ℤ) ≤
            ((max (ellSubdiag (q + 1) k k N.card loss (pAlt q) (k - t))
                  (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] (k - t)) : ℕ) : ℤ) := by
          exact_mod_cast le_max_right _ _
        dsimp only [f, g, gSubdiag]
        rw [hsub, Nat.cast_add]
        linarith only [hb, hdm, hmax, hNqZ]
      have hbill := billSubdiag_pAlt_le (q := q) (k := k) (d := d) (eLo := e) (e := e)
        (nCard := N.card) (x := x) hd2 hdq le_rfl he hNcard hNpos
      dsimp only [loss, dP2] at hbill ⊢
      by_cases hcase : d + (q + 1) ≤ d * d - e * e
      · have hed : e < d := by
          by_contra hge
          have : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
          omega
        rw [max_eq_left hcase] at hbill
        have hbillZ : (billSubdiag q (q + 1) (e + (q + 1 - (pAlt q (k + 2) - pAlt q (k + 1)))) N.card d : ℤ) +
            (x : ℤ) - (e : ℤ) ≤ (d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) := by
          have hsq : e * e ≤ d * d := Nat.mul_le_mul hed.le hed.le
          rw [Nat.cast_sub hsq] at hbill; push_cast at hbill; linarith only [hbill]
        have hsp := sum_Icc_split_tail (k := k) (m := t1) f (by omega) hf1
          (fun j hj2 hjm => hf_ge_2e j hj2 (by omega))
        have htail : (∑ i ∈ Finset.range t1,
            ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ) + (q : ℤ) - (pAlt q (i + 1) : ℤ))) -
            (t1 : ℤ) * ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ)) + (t1 : ℤ) * (e : ℤ) ≤
            ∑ i ∈ Finset.range t1, f (k - i) := by
          have hsum_step : ∑ i ∈ Finset.range t1,
              ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ) + (q : ℤ) - (pAlt q (i + 1) : ℤ) -
                ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ)) + (e : ℤ)) ≤
              ∑ i ∈ Finset.range t1, f (k - i) := by
            refine sum_le_sum fun i hi => ?_
            have := hf_dp i (by rw [mem_range] at hi; omega)
            dsimp only [loss, dP2] at this
            linarith only [this, hbillZ]
          simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum_step ⊢
          linarith only [hsum_step]
        have hcond1Z : 4 * (q : ℤ) * (t1 : ℤ) * ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (q : ℤ) +
            (2 * (k : ℤ) + (q : ℤ) * ((t1 : ℤ) + 2)) * (2 * (k : ℤ) + (q : ℤ) * ((t1 : ℤ) + 2)) +
            4 * (q : ℤ) * (q : ℤ) * (t1 : ℤ) * ((t1 : ℤ) * (d : ℤ) * (d : ℤ) +
              ∑ i ∈ Finset.range t1, (pAlt q (i + 1) : ℤ)) <
            4 * (q : ℤ) * (q : ℤ) * (t1 : ℤ) *
              ∑ i ∈ Finset.range t1, ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ) + (q : ℤ)) := by
          have hcast : ((4 * q * t1 * (q + 1) * k * q +
              (2 * k + q * (t1 + 2)) * (2 * k + q * (t1 + 2)) +
              4 * q * q * t1 * (t1 * d * d + ∑ i ∈ Finset.range t1, pAlt q (i + 1)) : ℕ) : ℤ) <
              ((4 * q * q * t1 *
                ∑ i ∈ Finset.range t1, (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i + q) : ℕ) : ℤ) :=
            Nat.cast_lt.mpr hcond1'
          push_cast at hcast ⊢; linarith only [hcast]
        have hsubk : ((k - 1 - t1 : ℕ) : ℤ) = (k : ℤ) - 1 - (t1 : ℤ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsubk] at hsp
        rw [sum_sub_distrib] at htail
        have hcomb : (q : ℤ) * ((∑ i ∈ Finset.range t1, ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ) + (q : ℤ))) -
            (∑ i ∈ Finset.range t1, (pAlt q (i + 1) : ℤ)) -
            (t1 : ℤ) * ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ)) +
            (2 * (k : ℤ) - 2 - (t1 : ℤ)) * (e : ℤ)) ≤
            ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) := by
          have hsum_lb : (∑ i ∈ Finset.range t1, ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ) + (q : ℤ))) -
              (∑ i ∈ Finset.range t1, (pAlt q (i + 1) : ℤ)) -
              (t1 : ℤ) * ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ)) +
              (2 * (k : ℤ) - 2 - (t1 : ℤ)) * (e : ℤ) ≤ ∑ j ∈ Icc 1 k, f j := by
            linarith only [hsp, htail]
          have hmulq := mul_le_mul_of_nonneg_left hsum_lb (Nat.cast_nonneg q)
          linarith only [hmulq, hS_upper]
        have hmul4 := mul_le_mul_of_nonneg_left hcomb (show (0 : ℤ) ≤ 4 * (q : ℤ) * (t1 : ℤ) by positivity)
        have hsq := sq_nonneg (2 * (q : ℤ) * (t1 : ℤ) * (e : ℤ) - (2 * (k : ℤ) + (q : ℤ) * ((t1 : ℤ) + 2)))
        push_cast at hmul4 hcond1Z
        linarith only [hmul4, hsq, hcond1Z]
      · rw [max_eq_right (by omega)] at hbill
        have hbillZ : (billSubdiag q (q + 1) (e + (q + 1 - (pAlt q (k + 2) - pAlt q (k + 1)))) N.card d : ℤ) +
            (x : ℤ) - (e : ℤ) ≤ (d : ℤ) + (q : ℤ) + 1 := by push_cast at hbill; linarith only [hbill]
        have hsp := sum_Icc_split_tail (k := k) (m := z1) f (by omega) hf1
          (fun j hj2 hjm => hf_ge_2e j hj2 (by omega))
        have htail : (∑ i ∈ Finset.range z1,
            ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ) + (q : ℤ) - (pAlt q (i + 1) : ℤ))) -
            (z1 : ℤ) * ((d : ℤ) + (q : ℤ) + 1) + (z1 : ℤ) * (e : ℤ) ≤
            ∑ i ∈ Finset.range z1, f (k - i) := by
          have hsum_step : ∑ i ∈ Finset.range z1,
              ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ) + (q : ℤ) - (pAlt q (i + 1) : ℤ) -
                ((d : ℤ) + (q : ℤ) + 1) + (e : ℤ)) ≤
              ∑ i ∈ Finset.range z1, f (k - i) := by
            refine sum_le_sum fun i hi => ?_
            have := hf_dp i (by rw [mem_range] at hi; omega)
            dsimp only [loss, dP2] at this
            linarith only [this, hbillZ]
          simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum_step ⊢
          linarith only [hsum_step]
        have hcond2Z : ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (q : ℤ) +
            (2 * (k : ℤ) + (q : ℤ) * ((z1 : ℤ) + 2)) * (q : ℤ) +
            (q : ℤ) * ((z1 : ℤ) * ((d : ℤ) + (q : ℤ) + 1) + ∑ i ∈ Finset.range z1, (pAlt q (i + 1) : ℤ)) <
            (q : ℤ) * ∑ i ∈ Finset.range z1,
              ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ) + (q : ℤ)) := by
          have hcast : (((q + 1) * k * q + (2 * k + q * (z1 + 2)) * q +
              q * (z1 * (d + q + 1) + ∑ i ∈ Finset.range z1, pAlt q (i + 1)) : ℕ) : ℤ) <
              ((q * ∑ i ∈ Finset.range z1,
                (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i + q) : ℕ) : ℤ) :=
            Nat.cast_lt.mpr hcond2'
          push_cast at hcast ⊢; linarith only [hcast]
        have hsubk : ((k - 1 - z1 : ℕ) : ℤ) = (k : ℤ) - 1 - (z1 : ℤ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsubk] at hsp
        rw [sum_sub_distrib] at htail
        have hsum_lb : (∑ i ∈ Finset.range z1, ((dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) i : ℤ) + (q : ℤ))) -
            (∑ i ∈ Finset.range z1, (pAlt q (i + 1) : ℤ)) -
            (z1 : ℤ) * ((d : ℤ) + (q : ℤ) + 1) +
            (2 * (k : ℤ) - 2 - (z1 : ℤ)) * (e : ℤ) ≤ ∑ j ∈ Icc 1 k, f j := by
          linarith only [hsp, htail]
        have hmulq := mul_le_mul_of_nonneg_left hsum_lb (Nat.cast_nonneg q)
        have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast (show e ≤ q by omega)
        have hecap : (2 * (k : ℤ) + (q : ℤ) * ((z1 : ℤ) + 2)) * (e : ℤ) ≤
            (2 * (k : ℤ) + (q : ℤ) * ((z1 : ℤ) + 2)) * (q : ℤ) :=
          mul_le_mul_of_nonneg_left heZ (by positivity)
        push_cast at hmulq hS_upper hcond2Z
        linarith only [hmulq, hS_upper, hcond2Z, hecap]
    · simp [hdq] at hcert
  · simp [hd2] at hcert

/-- Tier 1 (`cCheckO1Lim 2`) soundness for `P_lin (q + 2)`! -/
theorem checkO1PLin_sound {D : CH.Digraph} {V : Finset ℕ} {useLin : Bool} {u q k kRef lim d e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hk2 : 2 ≤ k) (hkRef : k ≤ kRef) (hkRef_q : kRef + 2 ≤ q - q / 2) (hlim : lim < k)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLin (q + 2) j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pLin (q + 2) (k + 1) + e)
    (hcert : cCheckO1Lim useLin 2 q kRef lim d = true) :
    pLin (q + 2) (k + 2) ≤ (puncture D V u (k + 2)).card := by
  classical
  unfold cCheckO1Lim at hcert
  simp only [cForceNat_eq, ble_eq_decide, beq_iff_eq, ↓reduceIte] at hcert
  by_cases hd2 : 2 ≤ d
  · simp only [hd2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hdq1 : d ≤ q - 1
    · simp only [hdq1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
      have hdq : d ≤ q := by omega
      have hscan := cO1LazyPLin_sound useLin q kRef d (q - kRef) lim 1 0 0 0 false false le_rfl
        (fun _ => rfl) (by omega) (by simp) (by simp) hcert
      obtain ⟨h1, h2⟩ := hscan
      obtain ⟨t1, ht1_lo, ht1_hi, hcond1⟩ := h1.resolve_left (by decide)
      obtain ⟨z1, hz1_lo, hz1_hi, hcond2⟩ := h2.resolve_left (by decide)
      have hM_le : ∀ n ≤ lim,
          ∑ i ∈ Finset.range n, (dpMonoSubdiag q (q + 2) d (q - kRef) (pLin (q + 2)) i + (q + 1)) ≤
          ∑ i ∈ Finset.range n, (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i + (q + 1)) := by
        intro n hn
        refine sum_le_sum fun i hi =>
          Nat.add_le_add_right (dpMonoSubdiag_mono_a (by omega) i (by rw [mem_range] at hi; omega)) _
      have hcond1' : 4 * t1 * (k * (q + 1 - 5) + 4) + (t1 + 2) * (t1 + 2) +
          4 * t1 * (t1 * (d * d + 1) + (∑ i ∈ Finset.range t1, pLin (q + 2) (i + 1)) + t1 + 2) <
          4 * t1 * ∑ i ∈ Finset.range t1, (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i + (q + 1)) := by
        have hm1 : 4 * t1 * (k * (q + 1 - 5) + 4) ≤ 4 * t1 * (kRef * (q + 1 - 5) + 4) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hkRef) 4)
        have hm2 := Nat.mul_le_mul_left (4 * t1) (hM_le t1 (by omega))
        omega
      have hcond2' : k * (q + 1 - 5) + 4 + (z1 + 2) * q + z1 * (d + (q + 1) + (q + 2)) +
          (∑ i ∈ Finset.range z1, pLin (q + 2) (i + 1)) + z1 + 2 <
          ∑ i ∈ Finset.range z1, (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i + (q + 1)) := by
        have hm1 : k * (q + 1 - 5) ≤ kRef * (q + 1 - 5) := Nat.mul_le_mul_right _ hkRef
        have hm2 := hM_le z1 (by omega)
        omega
      -- RelV contradiction for `P_lin (q + 2)`!
      have hnxt := puncture_next_card D V u (k + 1)
      rw [show k + 1 + 1 = k + 2 by omega] at hnxt
      by_contra! hfail
      set rp := q + 1
      have hp_step1 : pLin (q + 2) (k + 1) = pLin (q + 2) k + rp := by
        have := pLin_succ (r := q + 2) (s := k) (by omega); dsimp only [rp]; omega
      have hp_step2 : pLin (q + 2) (k + 2) = pLin (q + 2) (k + 1) + rp := by
        have := pLin_succ (r := q + 2) (s := k + 1) (by omega)
        rw [show k + 1 + 1 = k + 2 by omega] at this
        dsimp only [rp]; omega
      have he : e < rp := by omega
      have hshort : (bfs D V u (k + 2)).card + (e + 1) < q + 2 := by omega
      have hPge := low u hu k (by omega)
      let x := (puncture D V u k).card - pLin (q + 2) k
      have hUcard : (puncture D V u k).card = pLin (q + 2) k + x := by dsimp only [x]; omega
      set N := bfs D V u (k + 1)
      have hNcard : N.card + x = rp + e := by
        have := puncture_next_card D V u k; dsimp only [N]; omega
      have hP2_le : 2 * (q + 2) - 1 ≤ pLin (q + 2) (k + 1) := by
        have := Nat.rec (motive := fun n => pLin (q + 2) 2 ≤ pLin (q + 2) (2 + n)) le_rfl
          (fun n ih => ih.trans (pLin_mono (q + 2) (2 + n))) (k - 1)
        rw [show 2 + (k - 1) = k + 1 by omega, pLin_two (by omega)] at this; exact this
      have hNpos : 1 ≤ N.card :=
        layer_next_pos_subdiag (P := pLin (q + 2)) (r := q + 2) free hu (by omega) (by omega)
          (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
      have hN4q : N.card ≤ 4 * q := by omega
      have hnq : N.card ≤ q * q := by nlinarith only [hN4q, hq12]
      have hsafe : (N.card - 1) / q ≤ e + 1 := pLin_safe (r := q + 2) (by omega) (by omega) he hNcard
      have hrel := closed_layer_relV_sum_subdiag (L := bfs D V u) (q := q) (r := q + 2) (k := k)
        (b := k) (loss := e + 1) (P := pLin (q + 2)) (ds := [d]) free (by omega) (by omega)
        (by omega) le_rfl (by omega) (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
        (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
          (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
        (fun v hv => (reg v hv).ge) (pLin_mono (q + 2)) (fun v hv s hs => low v hv s (by omega))
        hshort hNpos hnq hsafe (by intro d' hd'; rw [List.mem_singleton.mp hd']; exact ⟨hd2, hdq, by omega⟩)
      have habel := abel_antitone_lower (L := bfs D V u) (P := pLin (q + 2))
        (g := gSubdiag q (q + 2) k k N.card (e + 1) (pLin (q + 2)) [d]) (k := k) (x := x)
        (by omega) (pLin_zero (q + 2)) (fun a _ b _ hne => bfs_disj a b hne)
        (fun j _ hjk => low u hu j (by omega)) hUcard
        (fun j _ hjk => gSubdiag_antitone_j (pLin_mono (q + 2)) (by omega) (by omega))
      let g := gSubdiag q (q + 2) k k N.card (e + 1) (pLin (q + 2)) [d]
      let f : ℕ → ℤ := fun j => g j - 2 * ((pLin (q + 2) (k - j + 1) : ℤ) - (N.card : ℤ))
      have hf_sum : (∑ j ∈ Icc 1 k, ((pLin (q + 2) j : ℤ) - (pLin (q + 2) (j - 1) : ℤ)) * f j) + (x : ℤ) * f k ≤
          (rp : ℤ) * (k : ℤ) * ((rp : ℤ) - 3 + 2 * (e : ℤ)) + (x : ℤ) * ((x : ℤ) - 1) +
            2 * ((N.card : ℤ) - (rp : ℤ)) * (x : ℤ) + 2 * (rp : ℤ) + 2 * (e : ℤ) - 2 := by
        have hsplit : (∑ j ∈ Icc 1 k, ((pLin (q + 2) j : ℤ) - (pLin (q + 2) (j - 1) : ℤ)) * g j) + (x : ℤ) * g k =
            ((∑ j ∈ Icc 1 k, ((pLin (q + 2) j : ℤ) - (pLin (q + 2) (j - 1) : ℤ)) * f j) + (x : ℤ) * f k) +
            ((∑ j ∈ Icc 1 k, ((pLin (q + 2) j : ℤ) - (pLin (q + 2) (j - 1) : ℤ)) *
              (2 * ((pLin (q + 2) (k - j + 1) : ℤ) - (N.card : ℤ)))) +
              (x : ℤ) * (2 * ((pLin (q + 2) 1 : ℤ) - (N.card : ℤ)))) := by
          have h1 : ∑ j ∈ Icc 1 k, ((pLin (q + 2) j : ℤ) - (pLin (q + 2) (j - 1) : ℤ)) * g j =
              (∑ j ∈ Icc 1 k, ((pLin (q + 2) j : ℤ) - (pLin (q + 2) (j - 1) : ℤ)) * f j) +
              ∑ j ∈ Icc 1 k, ((pLin (q + 2) j : ℤ) - (pLin (q + 2) (j - 1) : ℤ)) *
                (2 * ((pLin (q + 2) (k - j + 1) : ℤ) - (N.card : ℤ))) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ => by dsimp only [f]; ring
          have h2 : g k = f k + 2 * ((pLin (q + 2) 1 : ℤ) - (N.card : ℤ)) := by
            dsimp only [f]; rw [Nat.sub_self, Nat.zero_add]; ring
          rw [h1, h2]; ring
        have hrhs := pLin_abel_rhs (r := q + 2) (k := k) (e := e) (x := x) (nCard := N.card)
          (by omega) (by omega) hNcard
        dsimp only at hrhs hrel
        have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = (pLin (q + 2) k : ℤ) + (x : ℤ) := by
          exact_mod_cast hUcard
        rw [hUZ] at hrel
        have hNr : ((N.card : ℤ) - ((q + 2 : ℕ) : ℤ)) * (x : ℤ) ≤ ((N.card : ℤ) - (rp : ℤ)) * (x : ℤ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [rp]; push_cast; omega) (Nat.cast_nonneg x)
        have hrp_eq : ((q + 2 - 1 : ℕ) : ℤ) = (rp : ℤ) := by dsimp only [rp]; omega
        rw [hrp_eq] at hrhs
        linarith only [hrel, habel, hsplit, hrhs, hNr]
      have hf1 : 0 ≤ f 1 := by
        dsimp only [f, g, gSubdiag, ellSubdiag]
        have h1 : ¬ k ≤ k - 1 := by omega
        simp only [h1, ↓reduceIte, show k - 1 + 1 = k by omega]
        have hle : (pLin (q + 2) k : ℤ) - (N.card : ℤ) ≤ ((pLin (q + 2) k - N.card : ℕ) : ℤ) := by omega
        have hmax : ((pLin (q + 2) k - N.card : ℕ) : ℤ) ≤
            ((max (pLin (q + 2) k - N.card) (deltaMaxSubdiag q (q + 2) k k N.card (e + 1) (pLin (q + 2)) [d] 1) : ℕ) : ℤ) := by
          exact_mod_cast le_max_left _ _
        rw [Nat.cast_add]; linarith only [hle, hmax]
      have hell_boost : ∀ j, 2 ≤ j → j ≤ k →
          ((pLin (q + 2) (k - j + 1) : ℤ) - (N.card : ℤ)) + (e : ℤ) + 1 ≤
          (ellSubdiag (q + 2) k k N.card (e + 1) (pLin (q + 2)) j : ℤ) := by
        intro j hj2 hjk
        unfold ellSubdiag
        have h1 : ¬ k ≤ k - j := by omega
        have h2 : ¬ k - j = k - 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hstep : pLin (q + 2) (k - j + 2) = pLin (q + 2) (k - j + 1) + (q + 1) := by
          have := pLin_succ (r := q + 2) (s := k - j + 1) (by omega)
          rw [show k - j + 1 + 1 = k - j + 2 by omega] at this
          omega
        rw [hstep]; omega
      have hf_ge_2e : ∀ j, 2 ≤ j → j ≤ k → 2 * ((e : ℤ) + 1) ≤ f j := by
        intro j hj2 hjk
        have hb := hell_boost j hj2 hjk
        dsimp only [f, g, gSubdiag]
        have hmax : (ellSubdiag (q + 2) k k N.card (e + 1) (pLin (q + 2)) j : ℤ) ≤
            ((max (ellSubdiag (q + 2) k k N.card (e + 1) (pLin (q + 2)) j)
                  (deltaMaxSubdiag q (q + 2) k k N.card (e + 1) (pLin (q + 2)) [d] j) : ℕ) : ℤ) := by
          exact_mod_cast le_max_left _ _
        rw [Nat.cast_add]; linarith only [hb, hmax]
      have hNxZ : (N.card : ℤ) - (rp : ℤ) = (e : ℤ) - (x : ℤ) := by
        have : (N.card : ℤ) + (x : ℤ) = (rp : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
        linarith only [this]
      have hx_end : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - (rp : ℤ)) * (x : ℤ) ≤ (x : ℤ) * f k := by
        have hfk := hf_ge_2e k hk2 le_rfl
        have h4 : (0 : ℤ) ≤ (x : ℤ) * (f k - ((x : ℤ) - 1 + 2 * ((N.card : ℤ) - (rp : ℤ)))) :=
          mul_nonneg (Nat.cast_nonneg x) (by linarith only [hfk, hNxZ, (Nat.cast_nonneg x : (0 : ℤ) ≤ x)])
        linarith only [h4]
      have hf_nonneg : ∀ j ∈ Icc 1 k, (0 : ℤ) ≤ f j := by
        intro j hj
        obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
        by_cases hj' : j = 1
        · rw [hj']; exact hf1
        · have := hf_ge_2e j (by omega) hjk; linarith only [this, (Nat.cast_nonneg e : (0 : ℤ) ≤ e)]
      have hS_upper : ∑ j ∈ Icc 1 k, f j ≤ (k : ℤ) * ((rp : ℤ) - 3 + 2 * (e : ℤ)) + 4 := by
        have hle : (rp : ℤ) * (∑ j ∈ Icc 1 k, f j) ≤
            ∑ j ∈ Icc 1 k, ((pLin (q + 2) j : ℤ) - (pLin (q + 2) (j - 1) : ℤ)) * f j := by
          rw [mul_sum]
          refine sum_le_sum fun j hj => ?_
          have hj1 := (mem_Icc.mp hj).1
          have hdj : (rp : ℤ) ≤ (pLin (q + 2) j : ℤ) - (pLin (q + 2) (j - 1) : ℤ) := by
            by_cases hj' : j = 1
            · rw [hj', pLin_one (by omega), pLin_zero]; dsimp only [rp]; omega
            · have hs := pLin_succ (r := q + 2) (s := j - 1) (by omega)
              rw [show j - 1 + 1 = j by omega] at hs
              dsimp only [rp]; omega
          exact mul_le_mul_of_nonneg_right hdj (hf_nonneg j hj)
        have h4rp : 2 * (rp : ℤ) + 2 * (e : ℤ) - 2 ≤ 4 * (rp : ℤ) := by
          have : (e : ℤ) ≤ (rp : ℤ) := by exact_mod_cast he.le
          linarith only [this]
        have hmul : (rp : ℤ) * (∑ j ∈ Icc 1 k, f j) ≤
            (rp : ℤ) * ((k : ℤ) * ((rp : ℤ) - 3 + 2 * (e : ℤ)) + 4) := by
          linarith only [hf_sum, hx_end, hle, h4rp]
        exact le_of_mul_le_mul_left hmul (by positivity)
      have hf_dp : ∀ t, t ≤ k - 2 →
          (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) t : ℤ) + (rp : ℤ) - (pLin (q + 2) (t + 1) : ℤ) -
            ((billSubdiag q (q + 2) (e + 1) N.card d : ℤ) + (x : ℤ) - (e : ℤ)) + ((e : ℤ) + 1) ≤ f (k - t) := by
        intro t ht
        have hj2 : 2 ≤ k - t := by omega
        have hjk : k - t ≤ k := Nat.sub_le k t
        have hb := hell_boost (k - t) hj2 hjk
        have hsub : k - (k - t) = t := by omega
        rw [hsub] at hb
        have hdm : (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) t : ℤ) -
            (billSubdiag q (q + 2) (e + 1) N.card d : ℤ) ≤
            (deltaMaxSubdiag q (q + 2) k k N.card (e + 1) (pLin (q + 2)) [d] (k - t) : ℤ) := by
          simp only [deltaMaxSubdiag, deltaSubdiag, List.foldl_cons, List.foldl_nil, hsub, Nat.zero_max]
          omega
        have hmax : (deltaMaxSubdiag q (q + 2) k k N.card (e + 1) (pLin (q + 2)) [d] (k - t) : ℤ) ≤
            ((max (ellSubdiag (q + 2) k k N.card (e + 1) (pLin (q + 2)) (k - t))
                  (deltaMaxSubdiag q (q + 2) k k N.card (e + 1) (pLin (q + 2)) [d] (k - t)) : ℕ) : ℤ) := by
          exact_mod_cast le_max_right _ _
        dsimp only [f, g, gSubdiag]
        rw [hsub, Nat.cast_add (max _ _)]
        linarith only [hb, hdm, hmax, hNxZ]
      have hbill := billSubdiag_pLin_le (q := q) (r := q + 2) (d := d) (eLo := e) (e := e)
        (nCard := N.card) (x := x) (by omega) (by omega) hd2 hdq le_rfl he hNcard hNpos
      have hbEx_eq : (q + 2 - 1 - q) + (q + 2 - 1 + d - 2 * q) = 1 := by omega
      have hpeel_eq : peelHiLin q (q + 2) = q + 2 := by unfold peelHiLin; omega
      dsimp only at hbill
      rw [hbEx_eq, hpeel_eq, show q + 2 - 1 = rp by dsimp only [rp]; omega] at hbill
      by_cases hcase : d + rp + (q + 2) ≤ d * d - e * e + 1
      · have hed : e < d := by
          by_contra hge
          have : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
          omega
        rw [max_eq_left hcase] at hbill
        have hbillZ : (billSubdiag q (q + 2) (e + 1) N.card d : ℤ) + (x : ℤ) - (e : ℤ) ≤
            (d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1 := by
          have hsq : e * e ≤ d * d := Nat.mul_le_mul hed.le hed.le
          rw [Nat.cast_add, Nat.cast_sub hsq] at hbill; push_cast at hbill; linarith only [hbill]
        have hsp := sum_Icc_split_tail (k := k) (m := t1) f (by omega) hf1
          (fun j hj2 hjm => hf_ge_2e j hj2 (by omega))
        have htail : (∑ i ∈ Finset.range t1,
            ((dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i : ℤ) + (rp : ℤ) - (pLin (q + 2) (i + 1) : ℤ))) -
            (t1 : ℤ) * ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1) + (t1 : ℤ) * ((e : ℤ) + 1) ≤
            ∑ i ∈ Finset.range t1, f (k - i) := by
          have hsum_step : ∑ i ∈ Finset.range t1,
              ((dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i : ℤ) + (rp : ℤ) - (pLin (q + 2) (i + 1) : ℤ) -
                ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1) + ((e : ℤ) + 1)) ≤
              ∑ i ∈ Finset.range t1, f (k - i) := by
            refine sum_le_sum fun i hi => ?_
            have := hf_dp i (by rw [mem_range] at hi; omega)
            linarith only [this, hbillZ]
          simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum_step ⊢
          linarith only [hsum_step]
        have hcond1Z : 4 * (t1 : ℤ) * ((k : ℤ) * ((rp : ℤ) - 5) + 4) + ((t1 : ℤ) + 2) * ((t1 : ℤ) + 2) +
            4 * (t1 : ℤ) * ((t1 : ℤ) * ((d : ℤ) * (d : ℤ) + 1) +
              (∑ i ∈ Finset.range t1, (pLin (q + 2) (i + 1) : ℤ)) + (t1 : ℤ) + 2) <
            4 * (t1 : ℤ) * ∑ i ∈ Finset.range t1,
              ((dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i : ℤ) + (rp : ℤ)) := by
          have hcast : ((4 * t1 * (k * (q + 1 - 5) + 4) + (t1 + 2) * (t1 + 2) +
              4 * t1 * (t1 * (d * d + 1) + (∑ i ∈ Finset.range t1, pLin (q + 2) (i + 1)) + t1 + 2) : ℕ) : ℤ) <
              ((4 * t1 * ∑ i ∈ Finset.range t1,
                (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i + (q + 1)) : ℕ) : ℤ) :=
            Nat.cast_lt.mpr hcond1'
          rw [show q + 1 - 5 = q - 4 by omega] at hcast
          dsimp only [rp]
          push_cast [Nat.cast_sub (show 4 ≤ q by omega)] at hcast ⊢
          linarith only [hcast]
        have hsubk : ((k - 1 - t1 : ℕ) : ℤ) = (k : ℤ) - 1 - (t1 : ℤ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsubk] at hsp; rw [sum_sub_distrib] at htail
        have hcomb : (∑ i ∈ Finset.range t1, ((dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i : ℤ) + (rp : ℤ))) -
            (∑ i ∈ Finset.range t1, (pLin (q + 2) (i + 1) : ℤ)) -
            (t1 : ℤ) * ((d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) + 1) +
            (2 * (k : ℤ) - 2 - (t1 : ℤ)) * ((e : ℤ) + 1) ≤ (k : ℤ) * ((rp : ℤ) - 3 + 2 * (e : ℤ)) + 4 := by
          linarith only [hsp, htail, hS_upper]
        have hmul4 := mul_le_mul_of_nonneg_left hcomb (show (0 : ℤ) ≤ 4 * (t1 : ℤ) by positivity)
        have hsq := sq_nonneg (2 * (t1 : ℤ) * (e : ℤ) - ((t1 : ℤ) + 2))
        linarith only [hmul4, hsq, hcond1Z]
      · rw [max_eq_right (by omega)] at hbill
        have hbillZ : (billSubdiag q (q + 2) (e + 1) N.card d : ℤ) + (x : ℤ) - (e : ℤ) ≤
            (d : ℤ) + (rp : ℤ) + ((q + 2 : ℕ) : ℤ) := by push_cast at hbill ⊢; linarith only [hbill]
        have hsp := sum_Icc_split_tail (k := k) (m := z1) f (by omega) hf1
          (fun j hj2 hjm => hf_ge_2e j hj2 (by omega))
        have htail : (∑ i ∈ Finset.range z1,
            ((dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i : ℤ) + (rp : ℤ) - (pLin (q + 2) (i + 1) : ℤ))) -
            (z1 : ℤ) * ((d : ℤ) + (rp : ℤ) + ((q + 2 : ℕ) : ℤ)) + (z1 : ℤ) * ((e : ℤ) + 1) ≤
            ∑ i ∈ Finset.range z1, f (k - i) := by
          have hsum_step : ∑ i ∈ Finset.range z1,
              ((dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i : ℤ) + (rp : ℤ) - (pLin (q + 2) (i + 1) : ℤ) -
                ((d : ℤ) + (rp : ℤ) + ((q + 2 : ℕ) : ℤ)) + ((e : ℤ) + 1)) ≤
              ∑ i ∈ Finset.range z1, f (k - i) := by
            refine sum_le_sum fun i hi => ?_
            have := hf_dp i (by rw [mem_range] at hi; omega)
            linarith only [this, hbillZ]
          simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum_step ⊢
          linarith only [hsum_step]
        have hcond2Z : (k : ℤ) * ((rp : ℤ) - 5) + 4 + ((z1 : ℤ) + 2) * (q : ℤ) +
            (z1 : ℤ) * ((d : ℤ) + (rp : ℤ) + ((q + 2 : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range z1, (pLin (q + 2) (i + 1) : ℤ)) + (z1 : ℤ) + 2 <
            ∑ i ∈ Finset.range z1, ((dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i : ℤ) + (rp : ℤ)) := by
          have hcast : ((k * (q + 1 - 5) + 4 + (z1 + 2) * q + z1 * (d + (q + 1) + (q + 2)) +
              (∑ i ∈ Finset.range z1, pLin (q + 2) (i + 1)) + z1 + 2 : ℕ) : ℤ) <
              ((∑ i ∈ Finset.range z1,
                (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) i + (q + 1)) : ℕ) : ℤ) :=
            Nat.cast_lt.mpr hcond2'
          rw [show q + 1 - 5 = q - 4 by omega] at hcast
          dsimp only [rp]
          push_cast [Nat.cast_sub (show 4 ≤ q by omega)] at hcast ⊢
          linarith only [hcast]
        have hsubk : ((k - 1 - z1 : ℕ) : ℤ) = (k : ℤ) - 1 - (z1 : ℤ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsubk] at hsp; rw [sum_sub_distrib] at htail
        have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast (show e ≤ q by omega)
        have hecap : ((z1 : ℤ) + 2) * (e : ℤ) ≤ ((z1 : ℤ) + 2) * (q : ℤ) :=
          mul_le_mul_of_nonneg_left heZ (by positivity)
        linarith only [hsp, htail, hS_upper, hcond2Z, hecap]
    · simp [hdq1] at hcert
  · simp [hd2] at hcert

/-! ### 5. Tier 2 Unified 2D Monotone-Rectangle Soundness (`cCheckRectBisect_sound`) -/

private theorem range_map_reverse_cons (f : ℕ → ℕ) (m : ℕ) :
    ((List.range (m + 1)).map f).reverse = f m :: ((List.range m).map f).reverse := by
  rw [List.range_succ, List.map_append, List.reverse_append]; simp

private theorem foldl_dm_eq {q r b nHi lossLo : ℕ} {P : ℕ → ℕ} (t : ℕ) :
    ∀ (ds : List ℕ) (acc : ℕ),
      (ds.map (fun d => (billSubdiag q r lossLo nHi d,
          ((List.range (t + 1)).map (dpMonoSubdiag q r d (q - b) P)).reverse))).foldl
        (fun best pair => match pair.2 with | [] => best | m :: _ => max best (m - pair.1)) acc =
      ds.foldl (fun best d => max best (dpMonoSubdiag q r d (q - b) P t - billSubdiag q r lossLo nHi d)) acc
  | [], _ => rfl
  | d :: rest, acc => by
    rw [List.map_cons, List.foldl_cons, range_map_reverse_cons]
    exact @foldl_dm_eq q r b nHi lossLo P t rest _

private theorem cEvalCornerFwd_eq {mode q r k b nHi lossLo : ℕ} (hq1 : 1 ≤ q)
    (ds : List ℕ) :
    ∀ (rem j acc : ℕ), 1 ≤ j → j + rem = k + 1 → 1 ≤ rem →
      let tbl := ds.map (fun d => (billSubdiag q r lossLo nHi d,
        ((List.range rem).map (dpMonoSubdiag q r d (q - b) (cFloor mode q))).reverse))
      cEvalCornerFwd mode q r k b nHi lossLo rem j tbl acc =
        (acc + ∑ i ∈ Icc j k,
            (cFloor mode q i - cFloor mode q (i - 1)) *
              (max (ellSubdiag r k b nHi lossLo (cFloor mode q) i)
                   (deltaMaxSubdiag q r k b nHi lossLo (cFloor mode q) ds i) +
               ellSubdiag r k b nHi lossLo (cFloor mode q) i),
         max (ellSubdiag r k b nHi lossLo (cFloor mode q) k)
             (deltaMaxSubdiag q r k b nHi lossLo (cFloor mode q) ds k) +
         ellSubdiag r k b nHi lossLo (cFloor mode q) k)
  | 0, _, _, _, _, hrem => by omega
  | rem + 1, j, acc, hj1, hsum, _ => by
    intro tbl
    unfold cEvalCornerFwd
    simp only [cForceNat_eq, cEllSubdiag_eq, cNatMax_eq]
    have hdm : tbl.foldl (fun best pair =>
        match pair.2 with | [] => best | m :: _ => max best (m - pair.1)) 0 =
        deltaMaxSubdiag q r k b nHi lossLo (cFloor mode q) ds j := by
      dsimp only [tbl]
      rw [@foldl_dm_eq q r b nHi lossLo (cFloor mode q) rem ds 0]
      unfold deltaMaxSubdiag deltaSubdiag
      rw [show k - j = rem by omega]
    dsimp only [tbl] at hdm ⊢
    cases rem with
    | zero =>
      erw [hdm]
      have hjk : j = k := by omega
      subst hjk
      simp [Icc_self]
    | succ rem' =>
      dsimp only
      rw [cForceTailTbl_eq]
      erw [hdm]
      have htail : (ds.map (fun d => (billSubdiag q r lossLo nHi d,
          ((List.range (rem' + 2)).map (dpMonoSubdiag q r d (q - b) (cFloor mode q))).reverse))).map
            (fun pair => (pair.1, pair.2.tail)) =
          ds.map (fun d => (billSubdiag q r lossLo nHi d,
            ((List.range (rem' + 1)).map (dpMonoSubdiag q r d (q - b) (cFloor mode q))).reverse)) := by
        rw [List.map_map]
        refine List.map_congr_left fun d _ => ?_
        simp [range_map_reverse_cons]
      rw [htail]
      have ih := cEvalCornerFwd_eq (mode := mode) (r := r) (k := k) (b := b)
        (nHi := nHi) (lossLo := lossLo) hq1 ds (rem' + 1) (j + 1)
        (acc + (cFloor mode q j - cFloor mode q (j - 1)) *
          (max (ellSubdiag r k b nHi lossLo (cFloor mode q) j)
               (deltaMaxSubdiag q r k b nHi lossLo (cFloor mode q) ds j) +
           ellSubdiag r k b nHi lossLo (cFloor mode q) j))
        (by omega) (by omega) (by omega)
      erw [ih]
      have hIcc : Icc j k = insert j (Icc (j + 1) k) := by
        ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
      congr 1; ring

/-- Soundness of `cCheckRectBisect`: for EVERY valid `(e, N)` in `[eLo, eHi] × [nLo, nHi]` with
`N + x = dP1 + e`, EITHER the low-depth budget holds at `dL = q / 2`, OR the Abel lower bound
exceeds `(P k + x)(P k + x - 1)`! -/
theorem cCheckRectBisect_sound {mode q r k b dP1 loff : ℕ} {ds : List ℕ}
    (hq1 : 1 ≤ q) (hk1 : 1 ≤ k) (hds : ∀ d ∈ ds, d ≤ r) (hdL_r : q / 2 ≤ r)
    (hPmono : ∀ s, cFloor mode q s ≤ cFloor mode q (s + 1)) :
    ∀ (fuel eLo eHi nLo nHi : ℕ),
      let dpRevTbl := ds.map (fun d => (d, (cDpMonoList mode q r d (q - b) k).reverse))
      cCheckRectBisect mode q r k b dP1 (cFloor mode q k) loff dpRevTbl fuel eLo eHi nLo nHi = true →
      ∀ (e N x : ℕ), eLo ≤ e → e ≤ eHi → nLo ≤ N → N ≤ nHi → 1 ≤ N → N + x = dP1 + e →
        (cFloor mode q k + x) + billSubdiag q r (e + loff) N (q / 2) ≤ q * (q / 2) ∨
        ((cFloor mode q k + x : ℕ) : ℤ) * (((cFloor mode q k + x : ℕ) : ℤ) - 1) <
          (∑ j ∈ Icc 1 k, ((cFloor mode q j : ℤ) - (cFloor mode q (j - 1) : ℤ)) *
            gSubdiag q r k b N (e + loff) (cFloor mode q) ds j) +
            (x : ℤ) * gSubdiag q r k b N (e + loff) (cFloor mode q) ds k
  | fuel, eLo, eHi, nLo, nHi, hcert, e, N, x, heLo, heHi, hnLo, hnHi, hN1, hNx => by
    unfold cCheckRectBisect at hcert
    rw [blt_eq_decide] at hcert
    by_cases hempty : dP1 + eHi < nLo
    · omega
    · simp only [hempty, decide_false, Bool.false_eq_true, ↓reduceIte, cForceNat_eq, cNatMin_eq] at hcert
      set nHi' := min nHi (dP1 + eHi)
      have hNnHi' : N ≤ nHi' := le_min hnHi (by omega)
      by_cases hcor : cCheckRectCorner mode q r k b dP1 (cFloor mode q k) (eLo + loff) eLo eHi nLo nHi'
          (ds.map (fun d => (d, (cDpMonoList mode q r d (q - b) k).reverse))) = true
      · unfold cCheckRectCorner at hcor
        simp only [cForceNat_eq, cForcePairSpine_eq, ble_eq_decide, blt_eq_decide, cBillSubdiag_eq hq1] at hcor
        set xLo := dP1 + eLo - nHi'
        set xHi := dP1 + eHi - nLo
        have hxLo : xLo ≤ x := by dsimp only [xLo]; omega
        have hxHi : x ≤ xHi := by dsimp only [xHi]; omega
        by_cases hlow : cFloor mode q k + xHi + billSubdiag q r (eLo + loff) nHi' (q / 2) ≤ q * (q / 2)
        · left
          have hbm := billSubdiag_mono_N_anti_loss (q := q) (r := r) (d := q / 2)
            hN1 hNnHi' (by omega : eLo + loff ≤ e + loff) hdL_r
          omega
        · right
          simp only [hlow, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hcor
          have hmap : (ds.map (fun d => (d, (cDpMonoList mode q r d (q - b) k).reverse))).map
              (fun pair => (billSubdiag q r (eLo + loff) nHi' pair.1, pair.2)) =
              ds.map (fun d => (billSubdiag q r (eLo + loff) nHi' d,
                ((List.range k).map (dpMonoSubdiag q r d (q - b) (cFloor mode q))).reverse)) := by
            rw [List.map_map]
            refine List.map_congr_left fun d _ => ?_
            simp [cDpMonoList_eq]
          rw [hmap, cEvalCornerFwd_eq hq1 ds k 1 0 le_rfl (by omega) hk1] at hcor
          dsimp only at hcor
          rw [Nat.zero_add] at hcor
          set sumBase := ∑ i ∈ Icc 1 k, (cFloor mode q i - cFloor mode q (i - 1)) *
            (max (ellSubdiag r k b nHi' (eLo + loff) (cFloor mode q) i)
                 (deltaMaxSubdiag q r k b nHi' (eLo + loff) (cFloor mode q) ds i) +
             ellSubdiag r k b nHi' (eLo + loff) (cFloor mode q) i)
          set gk := max (ellSubdiag r k b nHi' (eLo + loff) (cFloor mode q) k)
                        (deltaMaxSubdiag q r k b nHi' (eLo + loff) (cFloor mode q) ds k) +
                    ellSubdiag r k b nHi' (eLo + loff) (cFloor mode q) k
          -- Cast both endpoint inequalities to `ℤ` and apply `quad_le_max_endpoints`!
          have hloZ : ((cFloor mode q k + xLo : ℕ) : ℤ) * (((cFloor mode q k + xLo : ℕ) : ℤ) - 1) -
              (xLo : ℤ) * (gk : ℤ) < (sumBase : ℤ) := by
            have h1 : (((cFloor mode q k + xLo) * (cFloor mode q k + xLo - 1) : ℕ) : ℤ) <
                ((sumBase + xLo * gk : ℕ) : ℤ) := Nat.cast_lt.mpr hcor.1
            rcases Nat.eq_zero_or_pos (cFloor mode q k + xLo) with hz | hp
            · rw [hz] at h1 ⊢; push_cast at h1 ⊢; linarith only [h1]
            · rw [Nat.cast_mul, Nat.cast_sub hp] at h1; push_cast at h1 ⊢; linarith only [h1]
          have hhiZ : ((cFloor mode q k + xHi : ℕ) : ℤ) * (((cFloor mode q k + xHi : ℕ) : ℤ) - 1) -
              (xHi : ℤ) * (gk : ℤ) < (sumBase : ℤ) := by
            have h1 : (((cFloor mode q k + xHi) * (cFloor mode q k + xHi - 1) : ℕ) : ℤ) <
                ((sumBase + xHi * gk : ℕ) : ℤ) := Nat.cast_lt.mpr hcor.2
            rcases Nat.eq_zero_or_pos (cFloor mode q k + xHi) with hz | hp
            · rw [hz] at h1 ⊢; push_cast at h1 ⊢; linarith only [h1]
            · rw [Nat.cast_mul, Nat.cast_sub hp] at h1; push_cast at h1 ⊢; linarith only [h1]
          have hmid := quad_le_max_endpoints (P := (cFloor mode q k : ℤ)) (g := (gk : ℤ))
            (x := (x : ℤ)) (xLo := (xLo : ℤ)) (xHi := (xHi : ℤ))
            (by exact_mod_cast hxLo) (by exact_mod_cast hxHi)
          have hstrict : ((cFloor mode q k + x : ℕ) : ℤ) * (((cFloor mode q k + x : ℕ) : ℤ) - 1) <
              (sumBase : ℤ) + (x : ℤ) * (gk : ℤ) := by
            push_cast at hloZ hhiZ hmid ⊢
            have hlt : max (((cFloor mode q k : ℤ) + (xLo : ℤ)) * ((cFloor mode q k : ℤ) + (xLo : ℤ) - 1) - (xLo : ℤ) * (gk : ℤ))
                           (((cFloor mode q k : ℤ) + (xHi : ℤ)) * ((cFloor mode q k : ℤ) + (xHi : ℤ) - 1) - (xHi : ℤ) * (gk : ℤ)) <
                (sumBase : ℤ) := max_lt hloZ hhiZ
            linarith only [hmid, hlt]
          -- Lift `sumBase` and `gk` from corner `(eLo + loff, nHi')` to `(e + loff, N)` via `gSubdiag_anti_N_mono_loss`!
          have hg_le : ∀ j, gSubdiag q r k b nHi' (eLo + loff) (cFloor mode q) ds j ≤
              gSubdiag q r k b N (e + loff) (cFloor mode q) ds j := fun j =>
            gSubdiag_anti_N_mono_loss hN1 hNnHi' (by omega) hds
          have hsum_lift : (sumBase : ℤ) ≤ ∑ j ∈ Icc 1 k,
              ((cFloor mode q j : ℤ) - (cFloor mode q (j - 1) : ℤ)) *
                gSubdiag q r k b N (e + loff) (cFloor mode q) ds j := by
            dsimp only [sumBase]
            rw [Nat.cast_sum]
            refine sum_le_sum fun j hj => ?_
            have hj1 := (mem_Icc.mp hj).1
            have hmono_j : cFloor mode q (j - 1) ≤ cFloor mode q j := by
              have := hPmono (j - 1); rwa [show j - 1 + 1 = j by omega] at this
            rw [Nat.cast_mul, Nat.cast_sub hmono_j]
            have hdiff_nn : (0 : ℤ) ≤ (cFloor mode q j : ℤ) - (cFloor mode q (j - 1) : ℤ) := by
              have : (cFloor mode q (j - 1) : ℤ) ≤ (cFloor mode q j : ℤ) := Nat.cast_le.mpr hmono_j
              linarith only [this]
            exact mul_le_mul_of_nonneg_left (hg_le j) hdiff_nn
          have hgk_lift : (x : ℤ) * (gk : ℤ) ≤ (x : ℤ) * gSubdiag q r k b N (e + loff) (cFloor mode q) ds k :=
            mul_le_mul_of_nonneg_left (hg_le k) (Nat.cast_nonneg x)
          linarith only [hstrict, hsum_lift, hgk_lift]
      · simp only [hcor, Bool.false_eq_true, ↓reduceIte] at hcert
        cases fuel with
        | zero => simp at hcert
        | succ fuel' =>
          simp only [ble_eq_decide] at hcert
          by_cases hpt : eLo = eHi ∧ nLo = nHi'
          · simp [hpt] at hcert
          · have hpt_b : ((eLo == eHi) && (nLo == nHi')) = false := by
              rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
              by_cases h1 : eLo = eHi
              · exact Or.inr fun h2 => hpt ⟨h1, h2⟩
              · exact Or.inl h1
            simp only [hpt_b, Bool.false_eq_true, ↓reduceIte] at hcert
            by_cases hdim : nHi' - nLo ≤ eHi - eLo
            · simp only [hdim, decide_true, ↓reduceIte, Bool.and_eq_true] at hcert
              set mid := (eLo + eHi) / 2
              by_cases he_le : e ≤ mid
              · exact cCheckRectBisect_sound hq1 hk1 hds hdL_r hPmono fuel' eLo mid nLo nHi'
                  hcert.1 e N x heLo he_le hnLo hNnHi' hN1 hNx
              · exact cCheckRectBisect_sound hq1 hk1 hds hdL_r hPmono fuel' (mid + 1) eHi nLo nHi'
                  hcert.2 e N x (by omega) heHi hnLo hNnHi' hN1 hNx
            · simp only [hdim, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
              set mid := (nLo + nHi') / 2
              by_cases hN_le : N ≤ mid
              · exact cCheckRectBisect_sound hq1 hk1 hds hdL_r hPmono fuel' eLo eHi nLo mid
                  hcert.1 e N x heLo heHi hnLo hN_le hN1 hNx
              · exact cCheckRectBisect_sound hq1 hk1 hds hdL_r hPmono fuel' eLo eHi (mid + 1) nHi'
                  hcert.2 e N x heLo heHi (by omega) hNnHi' hN1 hNx

/-! ### 6. Per-Step & Per-`q` Dispatchers for Modes 0, 1, 2 -/

private theorem lowDepth_p0_sound {D : CH.Digraph} {V : Finset ℕ} {u q k e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T')
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → (q + 1) * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = (q + 1) * (k + 1) + e)
    (hcert : cCheckLowDepth 0 q k = true) :
    (q + 1) * (k + 2) ≤ (puncture D V u (k + 2)).card := by
  unfold cCheckLowDepth at hcert
  simp only [cForceNat_eq, ble_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨hcap, hmax⟩ := hcert
  change (q + 1) * k + (q / 2) * (q / 2) + 1 ≤ q * (q / 2) at hcap
  have hnxt := puncture_next_card D V u (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega] at hnxt
  by_contra! hfail
  have he : e ≤ q := by
    have : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
    omega
  have hPge := low u hu k (by omega)
  let x := (puncture D V u k).card - (q + 1) * k
  have hUcard : (puncture D V u k).card = (q + 1) * k + x := by dsimp only [x]; omega
  set N := bfs D V u (k + 1)
  have hNcard : N.card + x = (q + 1) + e := by
    have := puncture_next_card D V u k
    have : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
    dsimp only [N]; omega
  have hNpos : 1 ≤ N.card := by
    have h1 : q + 1 ≤ (q + 1) * (k + 1) := Nat.le_mul_of_pos_right (q + 1) (by omega)
    exact layer_next_pos_subdiag (P := fun s => (q + 1) * s) (r := q + 1) free hu hk1 (by omega)
      (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
  have hN2q1 : N.card ≤ 2 * q + 1 := by omega
  have hnq : N.card ≤ q * q := by nlinarith only [hN2q1, hq12]
  have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card = q + 1) := by
    by_cases he0 : e = 0
    · by_cases hNq : N.card ≤ q
      · left; rw [Nat.div_eq_of_lt (by omega)]; omega
      · right; exact ⟨he0, by omega⟩
    · left
      by_cases he1 : e = 1
      · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
      · have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
  set dL := q / 2
  have hshift := billSubdiag_p0_le (d := dL) (by dsimp only [dL]; omega)
    (by dsimp only [dL]; omega) he hNcard hNpos
  have hbill_le : x + billSubdiag q (q + 1) e N.card dL ≤ dL * dL + 1 := by
    have hZ : ((x + billSubdiag q (q + 1) e N.card dL : ℕ) : ℤ) ≤ ((dL * dL + 1 : ℕ) : ℤ) := by
      by_cases hm : dL + q + 2 ≤ dL * dL - e * e + 1
      · rw [max_eq_left hm] at hshift
        by_cases hed : e ≤ dL
        · have hesq : e ≤ e * e := by
            rcases Nat.eq_zero_or_pos e with rfl | hp
            · simp
            · exact Nat.le_mul_of_pos_left e hp
          have hsub : e * e ≤ dL * dL := Nat.mul_le_mul hed hed
          have hcast : ((dL * dL - e * e + 1 : ℕ) : ℤ) + (e : ℤ) ≤ ((dL * dL + 1 : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_sub hsub]
            have : (e : ℤ) ≤ ((e * e : ℕ) : ℤ) := by exact_mod_cast hesq
            push_cast at this ⊢; linarith only [this]
          push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
        · have h0 : dL * dL - e * e = 0 :=
            Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
          rw [h0] at hshift
          have he_le : e ≤ dL * dL := by dsimp only [dL] at hmax ⊢; omega
          have hcast : (1 : ℤ) + (e : ℤ) ≤ ((dL * dL + 1 : ℕ) : ℤ) := by
            push_cast; exact_mod_cast (show 1 + e ≤ dL * dL + 1 by omega)
          push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
      · rw [max_eq_right (by omega)] at hshift
        have hsmall : dL + q + 2 + e ≤ dL * dL + 1 := by dsimp only [dL] at hmax ⊢; omega
        have hcast : ((dL + q + 2 : ℕ) : ℤ) + (e : ℤ) ≤ ((dL * dL + 1 : ℕ) : ℤ) := by exact_mod_cast hsmall
        push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
    exact_mod_cast hZ
  have hbud : (puncture D V u k).card + billSubdiag q (q + 1) e N.card dL ≤ q * dL := by
    rw [hUcard]; dsimp only [dL] at hbill_le hcap ⊢; omega
  have hok := low_depth_noFan_step free (by omega) hu (fun v hv => (reg v hv).ge) noFan
    (by dsimp only [dL]; omega) (by dsimp only [dL]; omega) (by omega) hNpos hnq hsafe_or hbud
  have : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
  omega

private theorem lowDepth_pAlt_sound {D : CH.Digraph} {V : Finset ℕ} {u q k e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pAlt q j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pAlt q (k + 1) + e)
    (hcert : cCheckLowDepth 1 q k = true) :
    pAlt q (k + 2) ≤ (puncture D V u (k + 2)).card := by
  unfold cCheckLowDepth at hcert
  simp only [cForceNat_eq, ble_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨hcap, hmax⟩ := hcert
  change pAlt q k + (q / 2) * (q / 2) ≤ q * (q / 2) at hcap
  have hnxt := puncture_next_card D V u (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega] at hnxt
  by_contra! hfail
  let dP1 := pAlt q (k + 1) - pAlt q k
  let dP2 := pAlt q (k + 2) - pAlt q (k + 1)
  have hdP_cases : (dP1 = q + 1 ∧ dP2 = q) ∨ (dP1 = q ∧ dP2 = q + 1) := by
    dsimp only [dP1, dP2]; rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      exact ⟨by rw [show k = 2 * m by omega, pAlt_diff_even],
             by rw [show k + 2 = 2 * (m + 1) by omega, show k + 1 = 2 * m + 1 by omega, pAlt_diff_odd]⟩
    · right
      exact ⟨by rw [show k + 1 = 2 * (m + 1) by omega, show k = 2 * m + 1 by omega, pAlt_diff_odd],
             by rw [show k + 2 = 2 * (m + 1) + 1 by omega, show k + 1 = 2 * (m + 1) by omega, pAlt_diff_even]⟩
  have he : e < dP2 := by dsimp only [dP2]; omega
  let loss := e + ((q + 1) - dP2)
  have hPge := low u hu k (by omega)
  let x := (puncture D V u k).card - pAlt q k
  have hUcard : (puncture D V u k).card = pAlt q k + x := by dsimp only [x]; omega
  set N := bfs D V u (k + 1)
  have hNcard : N.card + x = dP1 + e := by
    have := puncture_next_card D V u k; dsimp only [N, dP1]; omega
  have hP2_le : 2 * q + 1 ≤ pAlt q (k + 1) := by
    have := Nat.rec (motive := fun n => pAlt q 2 ≤ pAlt q (2 + n)) le_rfl
      (fun n ih => ih.trans (pAlt_mono q (2 + n))) (k - 1)
    rw [show 2 + (k - 1) = k + 1 by omega, pAlt_two] at this; exact this
  have hNpos : 1 ≤ N.card :=
    layer_next_pos_subdiag (P := pAlt q) (r := q + 1) free hu hk1 (by omega)
      (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
  have hN2q : N.card ≤ 2 * q := by omega
  have hnq : N.card ≤ q * q := by nlinarith only [hN2q, hq12]
  have hsafe : (N.card - 1) / q ≤ loss := pAlt_safe (by omega) he hNcard
  set dL := q / 2
  have hshift := billSubdiag_pAlt_le (q := q) (k := k) (d := dL) (eLo := e) (e := e)
    (nCard := N.card) (x := x) (by dsimp only [dL]; omega) (by dsimp only [dL]; omega)
    le_rfl he hNcard hNpos
  have hbill_le : x + billSubdiag q (q + 1) loss N.card dL ≤ dL * dL := by
    dsimp only [loss, dP2] at hshift ⊢
    have hZ : ((x + billSubdiag q (q + 1) (e + (q + 1 - (pAlt q (k + 2) - pAlt q (k + 1)))) N.card dL : ℕ) : ℤ) ≤
        ((dL * dL : ℕ) : ℤ) := by
      by_cases hm : dL + (q + 1) ≤ dL * dL - e * e
      · rw [max_eq_left hm] at hshift
        have hesq : e ≤ e * e := by
          rcases Nat.eq_zero_or_pos e with rfl | hp
          · simp
          · exact Nat.le_mul_of_pos_left e hp
        have hsub : e * e ≤ dL * dL := by
          by_contra hgt
          have : dL * dL - e * e = 0 := Nat.sub_eq_zero_of_le (by omega)
          omega
        have hcast : ((dL * dL - e * e : ℕ) : ℤ) + (e : ℤ) ≤ ((dL * dL : ℕ) : ℤ) := by
          rw [Nat.cast_sub hsub]; have : (e : ℤ) ≤ ((e * e : ℕ) : ℤ) := by exact_mod_cast hesq
          linarith only [this]
        push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
      · rw [max_eq_right (by omega)] at hshift
        have hsmall : dL + (q + 1) + e ≤ dL * dL := by dsimp only [dL] at hmax ⊢; omega
        have hcast : ((dL + (q + 1) : ℕ) : ℤ) + (e : ℤ) ≤ ((dL * dL : ℕ) : ℤ) := by exact_mod_cast hsmall
        push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
    exact_mod_cast hZ
  have hbud : (puncture D V u k).card + billSubdiag q (q + 1) loss N.card dL ≤ q * dL := by
    rw [hUcard]; dsimp only [dL] at hbill_le hcap ⊢; omega
  have hok := low_depth_subdiag_step free (by omega) hu (fun v hv => (reg v hv).ge)
    (by dsimp only [dL]; omega) (by dsimp only [dL]; omega) (by dsimp only [dL]; omega)
    (by omega) hNpos hnq hsafe hbud
  dsimp only [loss, dP2] at hok; omega

private theorem lowDepth_pLin_sound {D : CH.Digraph} {V : Finset ℕ} {u q k e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLin (q + 2) j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pLin (q + 2) (k + 1) + e)
    (hcert : cCheckLowDepth 2 q k = true) :
    pLin (q + 2) (k + 2) ≤ (puncture D V u (k + 2)).card := by
  unfold cCheckLowDepth at hcert
  simp only [cForceNat_eq, ble_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨hcap, hcap2⟩ := hcert
  have hfl : cFloor 2 q k = pLin (q + 2) k := cFloor_two_eq q k
  rw [hfl] at hcap hcap2
  apply low_depth_pLin_step (by omega) (by omega) hq12 free hu reg hk1 hkq low prev
  · have : q + 2 - 1 - q + (q + 2 - 1 + q / 2 - 2 * q) = 1 := by omega
    rw [this]; exact hcap
  · have hpeel : peelHiLin q (q + 2) = q + 2 := by unfold peelHiLin; omega
    rw [hpeel, show q + 2 - 1 = q + 1 by omega]; exact hcap2

/-- Ideal floor with odd-`q` allowance closes `|V| ≤ q * (q + 1)` via `TightPair.tight_pair_host`! -/
theorem subdiag1_order_of_ideal_floor_allow {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq1 : 1 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (floors : ∀ j ≤ q - q / 2, ∀ u ∈ V,
      (q + 1) * j ≤ (puncture D V u j).card + allowance q j) :
    q * (q + 1) < V.card := by
  by_contra! hV
  let m := q / 2
  have hinner : ∀ v ∈ V, (q + 1) * m + 1 ≤ (ball D V v m).card := by
    intro v hv
    have f := floors m (by dsimp only [m]; omega) v hv
    have al : allowance q m = 0 := by unfold allowance; split_ifs <;> omega
    rw [ball_card_puncture hv]; omega
  have houter : ∀ v ∈ V, (q + 1) * (q - m) + (1 - allowance q (q - m)) ≤ (ball D V v (q - m)).card := by
    intro v hv
    have f := floors (q - m) (by dsimp only [m]; omega) v hv
    have al : allowance q (q - m) ≤ 1 := by unfold allowance; split_ifs <;> omega
    rw [ball_card_puncture hv]; omega
  have hsmall : ∀ v ∈ V, (q + 1) * (q - 2 * m) + 1 ≤ (ball D V v (q - 2 * m)).card := by
    intro v hv
    by_cases hodd : q % 2 = 1
    · rw [show q - 2 * m = 1 by dsimp only [m]; omega, Nat.mul_one, ball_card_puncture hv,
          puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free hq1 hv, reg v hv]
    · rw [show q - 2 * m = 0 by dsimp only [m]; omega, Nat.mul_zero, Nat.zero_add,
          ball_card_puncture hv, puncture_zero, card_empty]
  apply LeanCH.BR.TightPair.tight_pair_host free (by dsimp only [m]; omega) ne hV hinner houter hsmall
  have hmul : q * (q + 1) = (q + 1) * m + (q + 1) * (q - m) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by dsimp only [m]; omega), Nat.mul_comm]
  omega

/-- Tier 2 soundness for `P₀` (with odd-top allowance), `P_alt`, and `P_lin (q + 2)`. -/
private theorem checkTier2P0_sound {D : CH.Digraph} {V : Finset ℕ} {u q k b e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T')
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → (q + 1) * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = (q + 1) * (k + 1) + e)
    (hcert : cCheckTier2WithB 0 q (q + 1) k b
      (if q % 2 == 1 && k + 2 == q - q / 2 then q else q + 1)
      (q + 1 - (if q % 2 == 1 && k + 2 == q - q / 2 then q else q + 1)) = true) :
    (q + 1) * (k + 2) ≤ (puncture D V u (k + 2)).card + allowance q (k + 2) := by
  classical
  set dP2 := if q % 2 == 1 && k + 2 == q - q / 2 then q else q + 1
  set loff := q + 1 - dP2
  have hallow : loff = allowance q (k + 2) := by
    unfold allowance; dsimp only [loff, dP2]
    by_cases h1 : q % 2 = 1 <;> by_cases h2 : k + 2 = q - q / 2 <;> simp [h1, h2]
  have hdP2_eq : dP2 + loff = q + 1 := by
    dsimp only [loff, dP2]; split_ifs <;> omega
  unfold cCheckTier2WithB at hcert
  simp only [ble_eq_decide, cForceTbl_eq, cForceNat_eq] at hcert
  by_cases hb_ok : 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q
  · obtain ⟨hb1, hbk, h2b⟩ := hb_ok
    simp only [hb1, hbk, h2b, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcert
    have hnxt := puncture_next_card D V u (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega] at hnxt
    by_contra! hfail
    have he_lt : e < dP2 := by
      have : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
      omega
    have hshort : (bfs D V u (k + 2)).card + (e + loff) < q + 1 := by
      have : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
      omega
    have hPge := low u hu k (by omega)
    let x := (puncture D V u k).card - (q + 1) * k
    have hUcard : (puncture D V u k).card = (q + 1) * k + x := by dsimp only [x]; omega
    set N := bfs D V u (k + 1)
    have hNcard : N.card + x = (q + 1) + e := by
      have := puncture_next_card D V u k
      have : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
      dsimp only [N]; omega
    have hNpos : 1 ≤ N.card := by
      have h1 : q + 1 ≤ (q + 1) * (k + 1) := Nat.le_mul_of_pos_right (q + 1) (by omega)
      exact layer_next_pos_subdiag (P := fun s => (q + 1) * s) (r := q + 1) free hu hk1 (by omega)
        (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
    have hN2q1 : N.card ≤ 2 * q + 1 := by omega
    have hnq : N.card ≤ q * q := by nlinarith only [hN2q1, hq12]
    have hsafe_or : (N.card - 1) / q ≤ e + loff ∨ (e + loff = 0 ∧ N.card = q + 1) := by
      by_cases hl0 : e + loff = 0
      · by_cases hNq : N.card ≤ q
        · left; rw [Nat.div_eq_of_lt (by omega)]; omega
        · right; exact ⟨hl0, by omega⟩
      · left
        by_cases hl1 : e + loff = 1
        · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
        · have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
    set ds := (cRectDs q).filter (fun d => decide (2 ≤ d) && decide (d ≤ q))
    have hds_bd : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q := by
      intro d hd
      have := (List.mem_filter.mp hd).2
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
      exact this
    have hdP1_eq : cFloor 0 q (k + 1) - cFloor 0 q k = q + 1 := by
      change (q + 1) * (k + 1) - (q + 1) * k = q + 1
      have : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
      omega
    have hP0_mono : ∀ s, cFloor 0 q s ≤ cFloor 0 q (s + 1) := fun s => Nat.mul_le_mul_left _ (Nat.le_succ s)
    rw [hdP1_eq] at hcert
    rcases cCheckRectBisect_sound (mode := 0) (q := q) (r := q + 1) (k := k) (b := b) (dP1 := q + 1)
        (loff := loff) (ds := ds) (by omega) hk1 (fun d hd => by have := (hds_bd d hd).2; omega)
        (by omega) hP0_mono 18 0 (dP2 - 1) 1 ((q + 1) + dP2 - 1) hcert e N.card x
        (Nat.zero_le e) (by omega) hNpos (by omega) hNpos hNcard with hlow_bud | hstrict
    · have hbud : (puncture D V u k).card + billSubdiag q (q + 1) (e + loff) N.card (q / 2) ≤ q * (q / 2) := by
        rw [hUcard]; exact hlow_bud
      have hok := low_depth_noFan_step free (by omega) hu (fun v hv => (reg v hv).ge) noFan
        (by omega) (by omega) (by omega) hNpos hnq hsafe_or hbud
      omega
    · have hrel := closed_layer_relV_sum_noFan (L := bfs D V u) (q := q) (k := k)
        (b := b) (loss := e + loff) (P := fun s => (q + 1) * s) (ds := ds) free (by omega) hk1
        hb1 hbk h2b (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
        (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
          (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
        (fun v hv => (reg v hv).ge) noFan hP0_mono (fun v hv s hs => low v hv s (by omega))
        hshort hNpos hnq hsafe_or hds_bd
      have habel := abel_antitone_lower (L := bfs D V u) (P := fun s => (q + 1) * s)
        (g := gSubdiag q (q + 1) k b N.card (e + loff) (fun s => (q + 1) * s) ds) (k := k) (x := x)
        hk1 (by simp) (fun a _ b _ hne => bfs_disj a b hne)
        (fun j _ hjk => low u hu j (by omega)) hUcard
        (fun j _ hjk => gSubdiag_antitone_j hP0_mono (by omega) (by omega))
      dsimp only at hrel
      have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = (((q + 1) * k + x : ℕ) : ℤ) := by
        exact_mod_cast hUcard
      rw [hUZ] at hrel
      have hfl0 : cFloor 0 q = fun s => (q + 1) * s := rfl
      rw [hfl0] at hstrict
      linarith only [hrel, habel, hstrict]
  · have hfalse : (!(decide (1 ≤ b)) || !(decide (b ≤ k)) || !(decide (2 * b ≤ q))) = true := by
      by_cases h1 : 1 ≤ b
      · by_cases h2 : b ≤ k
        · have h3 : ¬ 2 * b ≤ q := fun h3 => hb_ok ⟨h1, h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    simp [hfalse] at hcert

private theorem checkTier2PAlt_sound {D : CH.Digraph} {V : Finset ℕ} {u q k b e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pAlt q j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pAlt q (k + 1) + e)
    (hcert : cCheckTier2WithB 1 q (q + 1) k b (cPAlt q (k + 2) - cPAlt q (k + 1))
      ((q + 1) - (cPAlt q (k + 2) - cPAlt q (k + 1))) = true) :
    pAlt q (k + 2) ≤ (puncture D V u (k + 2)).card := by
  classical
  set dP1 := pAlt q (k + 1) - pAlt q k
  set dP2 := pAlt q (k + 2) - pAlt q (k + 1)
  set loff := (q + 1) - dP2
  have hdP_cases : (dP1 = q + 1 ∧ dP2 = q) ∨ (dP1 = q ∧ dP2 = q + 1) := by
    dsimp only [dP1, dP2]; rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      exact ⟨by rw [show k = 2 * m by omega, pAlt_diff_even],
             by rw [show k + 2 = 2 * (m + 1) by omega, show k + 1 = 2 * m + 1 by omega, pAlt_diff_odd]⟩
    · right
      exact ⟨by rw [show k + 1 = 2 * (m + 1) by omega, show k = 2 * m + 1 by omega, pAlt_diff_odd],
             by rw [show k + 2 = 2 * (m + 1) + 1 by omega, show k + 1 = 2 * (m + 1) by omega, pAlt_diff_even]⟩
  unfold cCheckTier2WithB at hcert
  simp only [ble_eq_decide, cForceTbl_eq, cForceNat_eq] at hcert
  by_cases hb_ok : 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q
  · obtain ⟨hb1, hbk, h2b⟩ := hb_ok
    simp only [hb1, hbk, h2b, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcert
    have hnxt := puncture_next_card D V u (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega] at hnxt
    by_contra! hfail
    have he : e < dP2 := by dsimp only [dP2]; omega
    have hshort : (bfs D V u (k + 2)).card + (e + loff) < q + 1 := by dsimp only [loff, dP2]; omega
    have hPge := low u hu k (by omega)
    let x := (puncture D V u k).card - pAlt q k
    have hUcard : (puncture D V u k).card = pAlt q k + x := by dsimp only [x]; omega
    set N := bfs D V u (k + 1)
    have hNcard : N.card + x = dP1 + e := by
      have := puncture_next_card D V u k; dsimp only [N, dP1]; omega
    have hP2_le : 2 * q + 1 ≤ pAlt q (k + 1) := by
      have := Nat.rec (motive := fun n => pAlt q 2 ≤ pAlt q (2 + n)) le_rfl
        (fun n ih => ih.trans (pAlt_mono q (2 + n))) (k - 1)
      rw [show 2 + (k - 1) = k + 1 by omega, pAlt_two] at this; exact this
    have hNpos : 1 ≤ N.card :=
      layer_next_pos_subdiag (P := pAlt q) (r := q + 1) free hu hk1 (by omega)
        (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
    have hN2q : N.card ≤ 2 * q := by omega
    have hnq : N.card ≤ q * q := by nlinarith only [hN2q, hq12]
    have hsafe : (N.card - 1) / q ≤ e + loff := pAlt_safe (by omega) he hNcard
    set ds := (cRectDs q).filter (fun d => decide (2 ≤ d) && decide (d ≤ q))
    have hds_bd : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q := by
      intro d hd; have := (List.mem_filter.mp hd).2
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this; exact this
    rcases cCheckRectBisect_sound (mode := 1) (q := q) (r := q + 1) (k := k) (b := b) (dP1 := dP1)
        (loff := loff) (ds := ds) (by omega) hk1 (fun d hd => by have := (hds_bd d hd).2; omega)
        (by omega) (pAlt_mono q) 18 0 (dP2 - 1) 1 (dP1 + dP2 - 1) hcert e N.card x
        (Nat.zero_le e) (by omega) hNpos (by omega) hNpos hNcard with hlow_bud | hstrict
    · have hbud : (puncture D V u k).card + billSubdiag q (q + 1) (e + loff) N.card (q / 2) ≤ q * (q / 2) := by
        rw [hUcard]; exact hlow_bud
      have hok := low_depth_subdiag_step free (by omega) hu (fun v hv => (reg v hv).ge)
        (by omega) (by omega) (by omega) (by omega) hNpos hnq hsafe hbud
      omega
    · have hrel := closed_layer_relV_sum_subdiag (L := bfs D V u) (q := q) (r := q + 1) (k := k)
        (b := b) (loss := e + loff) (P := pAlt q) (ds := ds) free (by omega) hk1
        hb1 hbk h2b (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
        (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
          (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
        (fun v hv => (reg v hv).ge) (pAlt_mono q) (fun v hv s hs => low v hv s (by omega))
        hshort hNpos hnq hsafe (fun d hd => ⟨(hds_bd d hd).1, (hds_bd d hd).2, by have := (hds_bd d hd).2; omega⟩)
      have habel := abel_antitone_lower (L := bfs D V u) (P := pAlt q)
        (g := gSubdiag q (q + 1) k b N.card (e + loff) (pAlt q) ds) (k := k) (x := x)
        hk1 (pAlt_zero q) (fun a _ b _ hne => bfs_disj a b hne)
        (fun j _ hjk => low u hu j (by omega)) hUcard
        (fun j _ hjk => gSubdiag_antitone_j (pAlt_mono q) (by omega) (by omega))
      dsimp only at hrel
      have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = ((pAlt q k + x : ℕ) : ℤ) := by
        exact_mod_cast hUcard
      rw [hUZ] at hrel
      have hfl1 : cFloor 1 q = pAlt q := rfl
      rw [hfl1] at hstrict
      linarith only [hrel, habel, hstrict]
  · have hfalse : (!(decide (1 ≤ b)) || !(decide (b ≤ k)) || !(decide (2 * b ≤ q))) = true := by
      by_cases h1 : 1 ≤ b
      · by_cases h2 : b ≤ k
        · have h3 : ¬ 2 * b ≤ q := fun h3 => hb_ok ⟨h1, h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    simp [hfalse] at hcert

private theorem checkTier2PLin_sound {D : CH.Digraph} {V : Finset ℕ} {u q k b e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLin (q + 2) j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pLin (q + 2) (k + 1) + e)
    (hcert : cCheckTier2WithB 2 q (q + 2) k b (q + 1) 1 = true) :
    pLin (q + 2) (k + 2) ≤ (puncture D V u (k + 2)).card := by
  classical
  unfold cCheckTier2WithB at hcert
  simp only [ble_eq_decide, cForceTbl_eq, cForceNat_eq] at hcert
  by_cases hb_ok : 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q
  · obtain ⟨hb1, hbk, h2b⟩ := hb_ok
    simp only [hb1, hbk, h2b, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcert
    have hnxt := puncture_next_card D V u (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega] at hnxt
    by_contra! hfail
    have hp_step1 : pLin (q + 2) (k + 1) = pLin (q + 2) k + (q + 1) := by
      have := pLin_succ (r := q + 2) (s := k) hk1; omega
    have hp_step2 : pLin (q + 2) (k + 2) = pLin (q + 2) (k + 1) + (q + 1) := by
      have := pLin_succ (r := q + 2) (s := k + 1) (by omega)
      rw [show k + 1 + 1 = k + 2 by omega] at this
      omega
    have he : e < q + 1 := by omega
    have hshort : (bfs D V u (k + 2)).card + (e + 1) < q + 2 := by omega
    have hPge := low u hu k (by omega)
    let x := (puncture D V u k).card - pLin (q + 2) k
    have hUcard : (puncture D V u k).card = pLin (q + 2) k + x := by dsimp only [x]; omega
    set N := bfs D V u (k + 1)
    have hNcard : N.card + x = (q + 1) + e := by
      have := puncture_next_card D V u k; dsimp only [N]; omega
    have hP2_le : 2 * (q + 2) - 1 ≤ pLin (q + 2) (k + 1) := by
      have := Nat.rec (motive := fun n => pLin (q + 2) 2 ≤ pLin (q + 2) (2 + n)) le_rfl
        (fun n ih => ih.trans (pLin_mono (q + 2) (2 + n))) (k - 1)
      rw [show 2 + (k - 1) = k + 1 by omega, pLin_two (by omega)] at this; exact this
    have hNpos : 1 ≤ N.card :=
      layer_next_pos_subdiag (P := pLin (q + 2)) (r := q + 2) free hu hk1 (by omega)
        (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
    have hN4q : N.card ≤ 4 * q := by omega
    have hnq : N.card ≤ q * q := by nlinarith only [hN4q, hq12]
    have hsafe : (N.card - 1) / q ≤ e + 1 := pLin_safe (r := q + 2) (by omega) (by omega) he hNcard
    set ds := (cRectDs q).filter (fun d => decide (2 ≤ d) && decide (d ≤ q))
    have hds_bd : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q := by
      intro d hd; have := (List.mem_filter.mp hd).2
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this; exact this
    have hfl : cFloor 2 q = pLin (q + 2) := funext (cFloor_two_eq q)
    have hdP1_eq : cFloor 2 q (k + 1) - cFloor 2 q k = q + 1 := by rw [hfl]; omega
    rw [hdP1_eq] at hcert
    have hmono2 : ∀ s, cFloor 2 q s ≤ cFloor 2 q (s + 1) := by rw [hfl]; exact pLin_mono (q + 2)
    rcases cCheckRectBisect_sound (mode := 2) (q := q) (r := q + 2) (k := k) (b := b) (dP1 := q + 1)
        (loff := 1) (ds := ds) (by omega) hk1 (fun d hd => by have := (hds_bd d hd).2; omega)
        (by omega) hmono2 18 0 q 1 ((q + 1) + (q + 1) - 1) hcert e N.card x
        (Nat.zero_le e) (by omega) hNpos (by omega) hNpos hNcard with hlow_bud | hstrict
    · have hbud : (puncture D V u k).card + billSubdiag q (q + 2) (e + 1) N.card (q / 2) ≤ q * (q / 2) := by
        rw [hUcard]; rw [hfl] at hlow_bud; exact hlow_bud
      have hok := low_depth_subdiag_step free (by omega) hu (fun v hv => (reg v hv).ge)
        (by omega) (by omega) (by omega) (by omega) hNpos hnq hsafe hbud
      omega
    · have hrel := closed_layer_relV_sum_subdiag (L := bfs D V u) (q := q) (r := q + 2) (k := k)
        (b := b) (loss := e + 1) (P := pLin (q + 2)) (ds := ds) free (by omega) hk1
        hb1 hbk h2b (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
        (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
          (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
        (fun v hv => (reg v hv).ge) (pLin_mono (q + 2)) (fun v hv s hs => low v hv s (by omega))
        hshort hNpos hnq hsafe (fun d hd => ⟨(hds_bd d hd).1, (hds_bd d hd).2, by have := (hds_bd d hd).2; omega⟩)
      have habel := abel_antitone_lower (L := bfs D V u) (P := pLin (q + 2))
        (g := gSubdiag q (q + 2) k b N.card (e + 1) (pLin (q + 2)) ds) (k := k) (x := x)
        hk1 (pLin_zero (q + 2)) (fun a _ b _ hne => bfs_disj a b hne)
        (fun j _ hjk => low u hu j (by omega)) hUcard
        (fun j _ hjk => gSubdiag_antitone_j (pLin_mono (q + 2)) (by omega) (by omega))
      dsimp only at hrel
      have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = ((pLin (q + 2) k + x : ℕ) : ℤ) := by
        exact_mod_cast hUcard
      rw [hUZ] at hrel
      rw [hfl] at hstrict
      linarith only [hrel, habel, hstrict]
  · have hfalse : (!(decide (1 ≤ b)) || !(decide (b ≤ k)) || !(decide (2 * b ≤ q))) = true := by
      by_cases h1 : 1 ≤ b
      · by_cases h2 : b ≤ k
        · have h3 : ¬ 2 * b ≤ q := fun h3 => hb_ok ⟨h1, h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    simp [hfalse] at hcert

/-! ### 7. Range Extractors & Final All-`q` Headline Theorems -/

private theorem mem_range_all {n : ℕ} {f : ℕ → Bool} (h : (List.range n).all f = true) :
    ∀ i < n, f i = true := by
  intro i hi
  exact (List.all_eq_true.mp h) i (List.mem_range.mpr hi)

private theorem cCheckStepP0_sound {D : CH.Digraph} {V : Finset ℕ} {u q k e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T')
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → (q + 1) * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = (q + 1) * (k + 1) + e)
    (hcert : cCheckStep 0 q k = true) :
    (q + 1) * (k + 2) ≤ (puncture D V u (k + 2)).card + allowance q (k + 2) := by
  unfold cCheckStep at hcert
  by_cases hld : cCheckLowDepth 0 q k = true
  · exact (lowDepth_p0_sound hq12 free hu reg noFan hk1 hkq low prev hld).trans (Nat.le_add_right _ _)
  · simp only [hld] at hcert
    by_cases ho1 : cCheckO1 0 q k = true
    · unfold cCheckO1 at ho1
      rw [Bool.and_eq_true, ble_eq_decide, decide_eq_true_eq, List.any_eq_true] at ho1
      obtain ⟨hk2, d, _, hd⟩ := ho1
      rw [cNatMin_eq] at hd
      exact (checkO1P0_sound hq12 free hu reg noFan hk2 le_rfl hkq (by omega) low prev hd).trans
        (Nat.le_add_right _ _)
    · simp only [ho1, show ((0 : ℕ) == 2) = false by decide] at hcert
      obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hcert
      exact checkTier2P0_sound hq12 free hu reg noFan hk1 hkq low prev hb

private theorem cCheckQP0_or_Fast_floor {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T')
    (hcert : cCheckQ 0 q = true ∨ ∃ useLin, cCheckQFast useLin 0 q = true) :
    ∀ j ≤ q - q / 2, ∀ u ∈ V, (q + 1) * j ≤ (puncture D V u j).card + allowance q j := by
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
      have low : ∀ v ∈ V, ∀ s, s < k + 2 → (q + 1) * s ≤ (puncture D V v s).card := by
        intro v hv s hs
        have h1 := ih s hs (by omega) v hv
        have ha : allowance q s = 0 := by unfold allowance; split_ifs <;> omega
        omega
      obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
      rcases hcert with hQ | ⟨useLin, hFast⟩
      · unfold cCheckQ at hQ
        have hstep := mem_range_all hQ (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at hstep
        exact cCheckStepP0_sound hq12 free hu reg noFan (by omega) hj low prev hstep
      · unfold cCheckQFast at hFast
        simp only [cForceNat_eq] at hFast
        rw [Bool.and_eq_true, ble_eq_decide, decide_eq_true_eq] at hFast
        obtain ⟨hkLo2, hd⟩ := hFast
        by_cases hklt : k < cLowDepthEnd 0 q
        · exact (lowDepth_p0_sound hq12 free hu reg noFan (by omega) hj low prev
            (cLowDepthEnd_sound 0 q k (by omega) hklt)).trans (Nat.le_add_right _ _)
        · exact (checkO1P0_sound hq12 free hu reg noFan (by omega) (by omega) (by omega)
            (by omega) low prev hd).trans (Nat.le_add_right _ _)

private theorem cCheckStepPAlt_sound {D : CH.Digraph} {V : Finset ℕ} {u q k e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pAlt q j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pAlt q (k + 1) + e)
    (hcert : cCheckStep 1 q k = true) :
    pAlt q (k + 2) ≤ (puncture D V u (k + 2)).card := by
  unfold cCheckStep at hcert
  by_cases hld : cCheckLowDepth 1 q k = true
  · exact lowDepth_pAlt_sound hq12 free hu reg hk1 hkq low prev hld
  · simp only [hld] at hcert
    by_cases ho1 : cCheckO1 1 q k = true
    · unfold cCheckO1 at ho1
      rw [Bool.and_eq_true, ble_eq_decide, decide_eq_true_eq, List.any_eq_true] at ho1
      obtain ⟨hk2, d, _, hd⟩ := ho1
      rw [cNatMin_eq] at hd
      exact checkO1PAlt_sound hq12 free hu reg hk2 le_rfl hkq (by omega) low prev hd
    · simp only [ho1, show ((1 : ℕ) == 2) = false by decide] at hcert
      obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hcert
      exact checkTier2PAlt_sound hq12 free hu reg hk1 hkq low prev hb

private theorem cCheckQPAlt_or_Fast_floor {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hcert : cCheckQ 1 q = true ∨ ∃ useLin, cCheckQFast useLin 1 q = true) :
    ∀ j ≤ q - q / 2, ∀ u ∈ V, pAlt q j ≤ (puncture D V u j).card := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u hu
    by_cases hj2 : j ≤ 2
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [pAlt_zero, puncture_zero]
      · rw [pAlt_one, puncture_card, Icc_self, sum_singleton,
            bfs_one_eq_outN free (by omega) hu, reg u hu]
      · have h1 : (bfs D V u 1).card = q + 1 := by
          rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
        have h2 := bfs_layer2_ge_subdiag free (by omega) (by omega) (by omega) hu reg
        rw [pAlt_two, puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have low : ∀ v ∈ V, ∀ s, s < k + 2 → pAlt q s ≤ (puncture D V v s).card :=
        fun v hv s hs => ih s hs (by omega) v hv
      obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
      rcases hcert with hQ | ⟨useLin, hFast⟩
      · unfold cCheckQ at hQ
        have hstep := mem_range_all hQ (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at hstep
        exact cCheckStepPAlt_sound hq12 free hu reg (by omega) hj low prev hstep
      · unfold cCheckQFast at hFast
        simp only [cForceNat_eq] at hFast
        rw [Bool.and_eq_true, ble_eq_decide, decide_eq_true_eq] at hFast
        obtain ⟨hkLo2, hd⟩ := hFast
        by_cases hklt : k < cLowDepthEnd 1 q
        · exact lowDepth_pAlt_sound hq12 free hu reg (by omega) hj low prev
            (cLowDepthEnd_sound 1 q k (by omega) hklt)
        · exact checkO1PAlt_sound hq12 free hu reg (by omega) (by omega) (by omega)
            (by omega) low prev hd

private theorem cCheckStepPLin_sound {D : CH.Digraph} {V : Finset ℕ} {u q k e : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pLin (q + 2) j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pLin (q + 2) (k + 1) + e)
    (hcert : cCheckStep 2 q k = true) :
    pLin (q + 2) (k + 2) ≤ (puncture D V u (k + 2)).card := by
  unfold cCheckStep at hcert
  by_cases hld : cCheckLowDepth 2 q k = true
  · exact lowDepth_pLin_sound hq12 free hu reg hk1 hkq low prev hld
  · simp only [hld] at hcert
    by_cases ho1 : cCheckO1 2 q k = true
    · unfold cCheckO1 at ho1
      rw [Bool.and_eq_true, ble_eq_decide, decide_eq_true_eq, List.any_eq_true] at ho1
      obtain ⟨hk2, d, _, hd⟩ := ho1
      rw [cNatMin_eq] at hd
      exact checkO1PLin_sound hq12 free hu reg hk2 le_rfl hkq (by omega) low prev hd
    · simp only [ho1, ↓reduceIte, beq_self_eq_true] at hcert
      obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hcert
      rw [show q + 2 - (q + 1) = 1 by omega] at hb
      exact checkTier2PLin_sound hq12 free hu reg hk1 hkq low prev hb

private theorem cCheckQPLin_or_Fast_floor {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq12 : 12 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hcert : cCheckQ 2 q = true ∨ ∃ useLin, cCheckQFast useLin 2 q = true) :
    ∀ j ≤ q - q / 2, ∀ u ∈ V, pLin (q + 2) j ≤ (puncture D V u j).card := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u hu
    by_cases hj2 : j ≤ 2
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [pLin_zero, puncture_zero]
      · rw [pLin_one (by omega), puncture_card, Icc_self, sum_singleton,
            bfs_one_eq_outN free (by omega) hu, reg u hu]
      · have h1 : (bfs D V u 1).card = q + 2 := by
          rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
        have h2 := bfs_layer2_ge_subdiag free (by omega) (by omega) (by omega) hu reg
        rw [pLin_two (by omega), puncture_card, show Icc 1 2 = {1, 2} by decide,
            sum_pair (by decide : (1 : ℕ) ≠ 2)]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have low : ∀ v ∈ V, ∀ s, s < k + 2 → pLin (q + 2) s ≤ (puncture D V v s).card :=
        fun v hv s hs => ih s hs (by omega) v hv
      obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
      rcases hcert with hQ | ⟨useLin, hFast⟩
      · unfold cCheckQ at hQ
        have hstep := mem_range_all hQ (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at hstep
        exact cCheckStepPLin_sound hq12 free hu reg (by omega) hj low prev hstep
      · unfold cCheckQFast at hFast
        simp only [cForceNat_eq] at hFast
        rw [Bool.and_eq_true, ble_eq_decide, decide_eq_true_eq] at hFast
        obtain ⟨hkLo2, hd⟩ := hFast
        by_cases hklt : k < cLowDepthEnd 2 q
        · exact lowDepth_pLin_sound hq12 free hu reg (by omega) hj low prev
            (cLowDepthEnd_sound 2 q k (by omega) hklt)
        · exact checkO1PLin_sound hq12 free hu reg (by omega) (by omega) (by omega)
            (by omega) low prev hd

/-! ### 8. Unconditional All-`q` Subdiagonal Headline Theorems -/

/-- **Theorem 1 (Sharp All-Root `r = q + 1` Collar Floor, ALL `46 ≤ q`):**
In EVERY `q`-free `(q + 1)`-out-regular digraph (`46 ≤ q`) of arbitrary order,
`|puncture(u, j)| ≥ (q + 1) * j - j / 2` for every `u ∈ V` and every `j ≤ q - q / 2`! -/
theorem subdiag1_collar_floor_ge_46 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq46 : 46 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    ∀ j ≤ q - q / 2, ∀ u ∈ V, (q + 1) * j - j / 2 ≤ (puncture D V u j).card := by
  by_cases h236 : 236 ≤ q
  · exact subdiag1_collar_floor_ge_236 h236 free reg
  · apply cCheckQPAlt_or_Fast_floor (by omega) free reg
    by_cases h66 : q < 66
    · left
      have h := mem_range_all pAlt_box_46_65 (q - 46) (by omega)
      rwa [show 46 + (q - 46) = q by omega] at h
    · by_cases h84 : q < 84
      · right; refine ⟨false, ?_⟩
        have h := mem_range_all pAlt_box_66_83 (q - 66) (by omega)
        rwa [show 66 + (q - 66) = q by omega] at h
      · right; refine ⟨true, ?_⟩
        have h := mem_range_all pAlt_box_84_235 (q - 84) (by omega)
        rwa [show 84 + (q - 84) = q by omega] at h

/-- **Theorem 2A (Sharp All-Root `r = q + 2` Linear Collar Floor, ALL `38 ≤ q`):**
In EVERY `q`-free `(q + 2)`-out-regular digraph (`38 ≤ q`) of arbitrary order,
`|puncture(u, j)| ≥ (q + 1) * j + 1` for every `u ∈ V` and every `1 ≤ j ≤ q - q / 2`! -/
theorem subdiag_lin_collar_floor_q2_ge_38 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq38 : 38 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2) :
    ∀ j, 1 ≤ j → j ≤ q - q / 2 → ∀ u ∈ V, (q + 1) * j + 1 ≤ (puncture D V u j).card := by
  by_cases h232 : 232 ≤ q
  · exact subdiag_lin_collar_floor_q2_ge_232 h232 free reg
  · have hgen : ∀ j ≤ q - q / 2, ∀ u ∈ V, pLin (q + 2) j ≤ (puncture D V u j).card := by
      apply cCheckQPLin_or_Fast_floor (by omega) free reg
      by_cases h66 : q < 66
      · left
        have h := mem_range_all pLin_box_38_65 (q - 38) (by omega)
        rwa [show 38 + (q - 38) = q by omega] at h
      · by_cases h82 : q < 82
        · right; refine ⟨false, ?_⟩
          have h := mem_range_all pLin_box_66_81 (q - 66) (by omega)
          rwa [show 66 + (q - 66) = q by omega] at h
        · right; refine ⟨true, ?_⟩
          have h := mem_range_all pLin_box_82_231 (q - 82) (by omega)
          rwa [show 82 + (q - 82) = q by omega] at h
    intro j hj1 hj u hu
    have h := hgen j hj u hu
    unfold pLin at h; simp only [show j ≠ 0 by omega, ↓reduceIte, show q + 2 - 1 = q + 1 by omega] at h
    exact h

/-- **Theorem 3 (Complete-Fan Dichotomy, ALL `45 ≤ q`):**
Every nonempty `q`-free `(q + 1)`-out-regular digraph (`45 ≤ q`) with `|V| ≤ q * (q + 1)`
MUST contain a `C_{q+1}` complete fan `(N, T)`! -/
theorem subdiag1_forces_complete_fan_ge_45 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq45 : 45 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hV : V.card ≤ q * (q + 1)) :
    ∃ N T, IsCompleteFan D V q N T := by
  by_cases h236 : 236 ≤ q
  · exact subdiag1_forces_complete_fan_ge_236 h236 ne free reg hV
  · by_contra! noFan
    have hfloors : ∀ j ≤ q - q / 2, ∀ u ∈ V,
        (q + 1) * j ≤ (puncture D V u j).card + allowance q j := by
      apply cCheckQP0_or_Fast_floor (by omega) free reg noFan
      by_cases h60 : q < 60
      · left
        have h := mem_range_all p0_box_45_59 (q - 45) (by omega)
        rwa [show 45 + (q - 45) = q by omega] at h
      · by_cases h78 : q < 78
        · right; refine ⟨false, ?_⟩
          have h := mem_range_all p0_box_60_77 (q - 60) (by omega)
          rwa [show 60 + (q - 60) = q by omega] at h
        · right; refine ⟨true, ?_⟩
          have h := mem_range_all p0_box_78_235 (q - 78) (by omega)
          rwa [show 78 + (q - 78) = q by omega] at h
    have hgt := subdiag1_order_of_ideal_floor_allow (by omega) ne free reg hfloors
    omega

/-- **Unconditional All-`q` Bi-Regular Subdiagonal CH (`r = q + 1`, ALL `45 ≤ q`):**
Every nonempty `q`-free `(q + 1)`-bi-regular digraph (`45 ≤ q`) has strictly more than
`q * (q + 1)` vertices! -/
theorem biregular_subdiag1_ch_ge_45 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq45 : 45 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (outReg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (inReg : ∀ v ∈ V, (inN D V v).card = q + 1) :
    q * (q + 1) < V.card := by
  by_contra! hV
  obtain ⟨N, T, fan⟩ := subdiag1_forces_complete_fan_ge_45 hq45 ne free outReg hV
  have hge := subdiag1_biregular_complete_fan_order (by omega) free outReg inReg fan
  omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.subdiag1_collar_floor_ge_46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag1_collar_floor_ge_46
/-- info: 'LeanCH.Subdiagonal.subdiag_lin_collar_floor_q2_ge_38' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag_lin_collar_floor_q2_ge_38
/-- info: 'LeanCH.Subdiagonal.subdiag1_forces_complete_fan_ge_45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag1_forces_complete_fan_ge_45
/-- info: 'LeanCH.Subdiagonal.biregular_subdiag1_ch_ge_45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.biregular_subdiag1_ch_ge_45
