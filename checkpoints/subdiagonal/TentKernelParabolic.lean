import checkpoints.subdiagonal.TentKernelRedistWalk
import checkpoints.subdiagonal.ParabolicBackwardJump
import checkpoints.subdiagonal.UniformSubdiagDelta

/-!
# Unconditional Tent-Kernel Parabolic Cones (`checkpoints/subdiagonal/TentKernelParabolic.lean`)

Combines the log-free depth-weighted tilted walk (`TentKernelRedistWalk`) with the backward-jumping
minimal-fan collision engine (`ParabolicBackwardJump`) and uniform subdiagonal floor
(`UniformSubdiagDelta`), eliminating `Route1BConservation`, `Real.log`, Padé bounds, and `q ≥ 2001`:

1. **Section 1 — Parity-Free Sink-SCC Peeling & Fixed-Cutoff Antitone-Abel Dip-Kill (`304 ≤ q`):**
   - `TentHasClosedSinkSCC`, `tent_closed_shell_retained_budget`
   - `no_sinkSCC_nonfan_dip_contra_gen`: works uniformly for **both even and odd `q`** and ALL
     layers `1 ≤ t ≤ q / 2 + 1` (covering both reach `b + 1` and reach `b + 2`!) under
     `DipKillRegime q Δ` (`(304 ≤ q ∧ 60 * Δ ≤ q) ∨ (322 ≤ q ∧ 50 * Δ ≤ q)`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 0. Shared Private Primitives & Cone Parameter Bounds -/

private theorem tk_low_pLinC_70 {D : CH.Digraph} {V : Finset ℕ} {q Δ : ℕ}
    (hΔ2 : 2 ≤ Δ) (hΔq : Δ ≤ q) (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ) :
    ∀ v ∈ V, ∀ s, s ≤ q / 2 → pLinC (q + Δ) 1 s ≤ (puncture D V v s).card := by
  have hraw := subdiag_pLin_collar_floor_70 (by omega) (by omega) hwedge free reg
  intro v hv s hs
  cases s with
  | zero => simp [pLinC_zero]
  | succ s' =>
    have h := hraw (s' + 1) (by omega) (by omega) v hv
    unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte]; exact h

private theorem tk_walk_in_layers {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j y x, 1 ≤ j → j + m ≤ k + 1 →
      y ∈ (Icc 1 j).biUnion L → Walk D V y x m →
      x ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k → Walk D ((Icc 1 (j + m)).biUnion L) y x m)
  | 0, j, y, _, _, _, hy, .refl _ => ⟨hy, fun _ => .refl y⟩
  | m + 1, j, y, x, hj1, hjm, hy, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have ⟨hx, hw⟩ := tk_walk_in_layers stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem tk_walk_into_US {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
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
      exact .step hvU hvy (tk_walk_into_US stepL (by omega) (by omega) hv_in hx w)

private theorem tk_lift_walk {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (tk_lift_walk he harc w)

private theorem tk_proj_walk {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (tk_proj_walk hp harc w)

private def tk_triBudget (q m : ℕ) : ℕ :=
  (m - q) * (m - q + 1) / 2

private theorem tk_triBudget_mono {q m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    tk_triBudget q m₁ ≤ tk_triBudget q m₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private theorem tk_dpIter_linear_step {q d step : ℕ}
    (hstep1 : 1 ≤ step) (hstepd : step ≤ d) :
    ∀ s M_prev M_curr,
      M_prev + step ≤ M_curr → M_curr ≤ M_prev + d →
      (s = 0 ∨ M_curr + (s - 1) * d + (d - 1) * d ≤ q * d) →
      M_curr + s * step ≤ dpIter q d s M_prev M_curr false
  | 0, _, _, _, _, _ => by simp [dpIter]
  | s + 1, M_prev, M_curr, hlo, hhi, hcap => by
    unfold dpIter
    have hMpos : M_curr ≠ 0 := by omega
    have hcap' : M_curr + s * d + (d - 1) * d ≤ q * d := by
      rcases hcap with h0 | h1
      · omega
      · simpa only [Nat.add_sub_cancel] using h1
    have hMle : M_curr ≤ q * d := by omega
    rw [ite_eq_right (by omega : ¬ (0 < q ∧ q * d < M_curr))]
    set dM := M_curr - M_prev
    have hdM_lo : step ≤ dM := by dsimp only [dM]; omega
    have hdM_hi : dM ≤ d := by dsimp only [dM]; omega
    have hdiv_ge : d - 1 ≤ (q * d - M_curr) / dM := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < dM)]
      have hmul : (d - 1) * dM ≤ (d - 1) * d := Nat.mul_le_mul_left (d - 1) hdM_hi
      omega
    have hs2_ge : step ≤ (if M_curr ≤ q * d ∧ 0 < dM then
        min d (min dM (1 + (q * d - M_curr) / dM)) else 0) := by
      rw [ite_eq_left ⟨hMle, by omega⟩]
      omega
    have hstep_ge : step ≤ dpStep q d M_prev M_curr false := by
      unfold dpStep
      rw [ite_eq_right hMpos]
      exact hs2_ge.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    have hstep_le : dpStep q d M_prev M_curr false ≤ d := dpStep_le_d q d M_prev M_curr false
    set st := dpStep q d M_prev M_curr false
    have hcap_next : s = 0 ∨ M_curr + st + (s - 1) * d + (d - 1) * d ≤ q * d := by
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · exact Or.inl rfl
      · right
        have hmul : d + (s - 1) * d = s * d := by
          cases s with
          | zero => omega
          | succ s' => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
        dsimp only [st]
        omega
    have ih := tk_dpIter_linear_step hstep1 hstepd s M_curr (M_curr + st)
      (by omega) (by omega) hcap_next
    have hmul_step : step + s * step = (s + 1) * step := by rw [Nat.add_mul, one_mul]; omega
    omega

private theorem tk_triBudget_step {q m : ℕ} (hqm : q < m) :
    tk_triBudget q (m - 1) + (m - q) = tk_triBudget q m := by
  unfold tk_triBudget
  set j := m - q
  have hj1 : 1 ≤ j := by dsimp only [j]; omega
  have hm1 : m - 1 - q = j - 1 := by dsimp only [j]; omega
  rw [hm1, show j - 1 + 1 = j by omega]
  have hid : (j - 1) * j + 2 * j = j * (j + 1) := by
    cases j with
    | zero => omega
    | succ j' => simp only [Nat.add_sub_cancel]; ring
  rw [← hid, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Combined dip-kill parameter regime covering both `TENT-A`/`TENT-B` (`304 ≤ q ∧ 60 * Δ ≤ q`)
and `TENT-C` (`322 ≤ q ∧ 50 * Δ ≤ q`). -/
def DipKillRegime (q Δ : ℕ) : Prop :=
  3 ≤ Δ ∧ ((304 ≤ q ∧ 60 * Δ ≤ q) ∨ (322 ≤ q ∧ 50 * Δ ≤ q)) ∧ (3 * Δ + 1) * (3 * Δ + 2) ≤ 2 * q

theorem dipKillRegime_basic {q Δ : ℕ} (hreg : DipKillRegime q Δ) :
    3 ≤ Δ ∧ 304 ≤ q ∧ 50 * Δ ≤ q ∧ 65 ≤ q ∧ 57 + 4 * Δ ≤ q ∧ 25 * Δ ≤ q ∧
    70 * (q + Δ) ^ 2 < q ^ 3 := by
  obtain ⟨hΔ3, hcases, _⟩ := hreg
  have hq304 : 304 ≤ q := by rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h50Δ : 50 * Δ ≤ q := by rcases hcases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hwedge : 70 * (q + Δ) ^ 2 < q ^ 3 := by
    have h1 : 50 * (q + Δ) ≤ 51 * q := by omega
    have h2 : 2500 * (q + Δ) ^ 2 ≤ 2601 * q ^ 2 := by nlinarith only [h1]
    have h3 : 70 * (q + Δ) ^ 2 < 73 * q ^ 2 := by nlinarith only [h2, hq304]
    nlinarith only [h3, hq304]
  exact ⟨hΔ3, hq304, h50Δ, by omega, by omega, by omega, hwedge⟩

/-! ### 1. Sink-SCC Greedy Peeling & Parity-Free Fixed-Cutoff Antitone-Abel Dip-Kill -/

/-- Layer `N` hosts a nonempty closed sink SCC facing `T`: `∃ K ⊆ N, K.Nonempty ∧ outN(K) ⊆ K ∪ T`. -/
def TentHasClosedSinkSCC (D : CH.Digraph) (V N T : Finset ℕ) : Prop :=
  ∃ K ⊆ N, K.Nonempty ∧ ∀ z ∈ K, outN D V z ⊆ K ∪ T

theorem tentHasClosedSinkSCC_of_hasMinFanDelta {D : CH.Digraph} {V N T : Finset ℕ} {q Δ : ℕ}
    (hfan : HasMinFanDelta D V q Δ N T) : TentHasClosedSinkSCC D V N T := by
  obtain ⟨N', hN'N, hN'fan⟩ := hfan
  exact ⟨N', hN'N, card_pos.mp (by have := hN'fan.2.2.2.1; omega), hN'fan.2.2.2.2.2.2.2⟩

/-- **Generalized Sink-SCC Greedy Peeling Under `¬ TentHasClosedSinkSCC` (Arbitrary `|N| ≤ 2 * q`):**
Replaces `¬ HasMinFanDelta` and `N.card ≤ q + Δ` at `loss = 0` with `¬ TentHasClosedSinkSCC D V N T`
and ANY `N.card ≤ 2 * q`, giving cross-arc budget `≤ tk_triBudget q N.card`. -/
theorem tent_closed_shell_retained_budget
    {D : CH.Digraph} {V U N T : Finset ℕ} {q Δ d h loss : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hΔq : Δ ≤ q)
    (nv : N ⊆ V) (un : Disjoint U N)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + Δ ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + Δ ≤ (outN D V z).card)
    (noSCC : ¬ TentHasClosedSinkSCC D V N T)
    (nq : N.card ≤ q * q) (hsize : h ≤ N.card) (width : N.card - h + d ≤ q + Δ)
    (hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card ≤ 2 * q))
    (d1 : 1 ≤ d) (short : T.card + loss < q + Δ) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) +
          (if loss = 0 ∧ q < N.card then tk_triBudget q N.card
           else peelCap q N.card - peelCap q (N.card - h)) := by
  classical
  have hsafe_branch : (N.card - 1) / q ≤ loss →
      ∃ S ⊆ N, S.card = h ∧
        (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
        (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
          U.card + h + h * (d - (loss + 1)) +
            (if loss = 0 ∧ q < N.card then tk_triBudget q N.card
             else peelCap q N.card - peelCap q (N.card - h)) := by
    intro hsafe
    have hnot0 : ¬ (loss = 0 ∧ q < N.card) := by
      rintro ⟨h0, hqN⟩
      have hdiv1 : 1 ≤ (N.card - 1) / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    rw [ite_eq_right hnot0]
    exact closed_shell_retained_budget_le_sq free (by omega) nv un closedU closedN degU degN
      nq hsize (by omega) hsafe d1 short
  rcases hsafe_or with hsafe | ⟨hloss0, hNle⟩
  · exact hsafe_branch hsafe
  · by_cases hNq : N.card ≤ q
    · refine hsafe_branch ?_
      rw [Nat.div_eq_of_lt (by omega)]; omega
    · subst hloss0
      have hqN : q < N.card := by omega
      have hTle : T.card ≤ q + Δ - 1 := by omega
      have hgreedy : ∀ i ≤ N.card,
          ∃ S ⊆ N, S.card = i ∧
            (∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card) ∧
            (∑ z ∈ S, (outN D (N \ S) z).card) ≤ tk_triBudget q N.card - tk_triBudget q (N.card - i) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨∅, empty_subset N, card_empty, fun _ hm => absurd hm (notMem_empty _), ?_⟩
          simp
        | succ i ih =>
          intro hiN
          obtain ⟨S, hSN, hScard, hSpos, hScross⟩ := ih (by omega)
          let M := N \ S
          have hMsub : M ⊆ N := sdiff_subset
          have hMV : M ⊆ V := hMsub.trans nv
          have hMcard : M.card = N.card - i := by
            have := card_sdiff_add_card_eq_card hSN; dsimp only [M]; omega
          have hMne : M.Nonempty := card_pos.mp (by omega)
          let fam := M.powerset.filter (fun A => A.Nonempty ∧ ∀ z ∈ A, outN D M z ⊆ A)
          have hMfam : M ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hMne, fun _ _ => outN_subset⟩
          obtain ⟨K, hKfam, hKmin⟩ := exists_min_image fam Finset.card ⟨M, hMfam⟩
          obtain ⟨hKpow, hKne, hKcl⟩ := mem_filter.mp hKfam
          have hKsub : K ⊆ M := mem_powerset.mp hKpow
          have hKV : K ⊆ V := hKsub.trans hMV
          have hKcard_le : K.card ≤ M.card := card_le_card hKsub
          have hstep : ∃ w ∈ M, 1 ≤ (outN D (U ∪ S) w).card ∧
              (outN D (M.erase w) w).card ≤ (if q < M.card then M.card - q else 0) := by
            by_cases hKq : K.card ≤ q
            · obtain ⟨w, hwK, hwsink⟩ := exists_sink (free.mono_set hKV) hKne hKq
              have hwM : w ∈ M := hKsub hwK
              have hwM0 : (outN D M w).card = 0 := by
                by_contra hpos
                obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (outN D M w).card)
                exact hwsink y (hKcl w hwK hy) (mem_outN.mp hy).2
              have hw_to_US : 1 ≤ (outN D (U ∪ S) w).card := by
                have hsplit : outN D V w ⊆ outN D (U ∪ S) w ∪ (outN D M w ∪ T) := by
                  intro y hy
                  rcases mem_union.mp (closedN w (hMsub hwM) hy) with hun | hyT
                  · rcases mem_union.mp hun with hyU | hyN
                    · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩)
                    · by_cases hyS : y ∈ S
                      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩)
                      · exact mem_union_right _ (mem_union_left _
                          (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyN, hyS⟩, (mem_outN.mp hy).2⟩))
                  · exact mem_union_right _ (mem_union_right _ hyT)
                have hc1 := (degN w (hMsub hwM)).trans ((card_le_card hsplit).trans (card_union_le _ _))
                have hc2 := card_union_le (outN D M w) T
                omega
              have hrem0 : (outN D (M.erase w) w).card = 0 := by
                have hsub : outN D (M.erase w) w ⊆ outN D M w := fun y hy =>
                  mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
                have := card_le_card hsub; omega
              exact ⟨w, hwM, hw_to_US, by omega⟩
            · have hKgtq : q < K.card := by omega
              have hMgtq : q < M.card := by omega
              have hKsc : ∀ x ∈ K, ∀ y ∈ K, ∃ m, Walk D K x y m := by
                intro x hx
                let R := K.filter (fun y => ∃ m, Walk D K x y m)
                have hRsub : R ⊆ K := filter_subset _ _
                have hRne : R.Nonempty := ⟨x, mem_filter.mpr ⟨hx, 0, .refl x⟩⟩
                have hRcl : ∀ z ∈ R, outN D M z ⊆ R := by
                  intro z hz y hy
                  obtain ⟨hzK, m, wk⟩ := mem_filter.mp hz
                  have hyK : y ∈ K := hKcl z hzK hy
                  exact mem_filter.mpr ⟨hyK, m + 1, wk.snoc hyK (mem_outN.mp hy).2⟩
                have hRfam : R ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr (hRsub.trans hKsub), hRne, hRcl⟩
                have hReq : R = K := eq_of_subset_of_card_le hRsub (hKmin R hRfam)
                intro y hy; rw [← hReq] at hy; exact (mem_filter.mp hy).2
              have htoUS : ∃ w ∈ K, 1 ≤ (outN D (U ∪ S) w).card := by
                by_contra! hall0
                have hclK : ∀ z ∈ K, outN D V z ⊆ K ∪ T := by
                  intro z hz y hy
                  rcases mem_union.mp (closedN z (hMsub (hKsub hz)) hy) with hun | hyT
                  · rcases mem_union.mp hun with hyU | hyN
                    · have : y ∈ outN D (U ∪ S) z := mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩
                      have := card_pos.mpr ⟨y, this⟩; have := hall0 z hz; omega
                    · by_cases hyS : y ∈ S
                      · have : y ∈ outN D (U ∪ S) z := mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩
                        have := card_pos.mpr ⟨y, this⟩; have := hall0 z hz; omega
                      · exact mem_union_left _ (hKcl z hz (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyN, hyS⟩, (mem_outN.mp hy).2⟩))
                  · exact mem_union_right _ hyT
                exact noSCC ⟨K, hKsub.trans hMsub, hKne, hclK⟩
              obtain ⟨w, hwK, hwUS⟩ := htoUS
              have hwM : w ∈ M := hKsub hwK
              have hdegK := sc_qfree_outdeg_le_delta (q := q) (Δ := K.card - q) (by omega)
                (free.mono_set hKV) (by omega) (by omega) hKsc hwK
              have hrem : (outN D (M.erase w) w).card ≤ K.card - q := by
                have hsub : outN D (M.erase w) w ⊆ outN D K w := fun y hy =>
                  mem_outN.mpr ⟨hKcl w hwK (mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩),
                    (mem_outN.mp hy).2⟩
                exact (card_le_card hsub).trans hdegK
              refine ⟨w, hwM, hwUS, ?_⟩
              rw [ite_eq_left hMgtq]; omega
          obtain ⟨w, hwM, hwUS, hwRem⟩ := hstep
          have hwN : w ∈ N := hMsub hwM
          have hwNotS : w ∉ S := (mem_sdiff.mp hwM).2
          let S' := insert w S
          have hS'N : S' ⊆ N := insert_subset hwN hSN
          have hS'card : S'.card = i + 1 := by rw [card_insert_of_notMem hwNotS, hScard]
          have hS'pos : ∀ z ∈ S', 1 ≤ (outN D (U ∪ S') z).card := by
            intro z hz
            have hsub : outN D (U ∪ S) z ⊆ outN D (U ∪ S') z := fun y hy =>
              mem_outN.mpr ⟨by
                rcases mem_union.mp (mem_outN.mp hy).1 with hyU | hyS
                · exact mem_union_left _ hyU
                · exact mem_union_right _ (mem_insert_of_mem hyS), (mem_outN.mp hy).2⟩
            rcases mem_insert.mp hz with rfl | hzS
            · exact hwUS.trans (card_le_card hsub)
            · exact (hSpos z hzS).trans (card_le_card hsub)
          have hrem_eq : N \ S' = M.erase w := by
            ext y; simp only [S', M, mem_sdiff, mem_insert, mem_erase]; tauto
          have hS'cross : (∑ z ∈ S', (outN D (N \ S') z).card) ≤
              tk_triBudget q N.card - tk_triBudget q (N.card - (i + 1)) := by
            change (∑ z ∈ insert w S, (outN D (N \ S') z).card) ≤ _
            rw [sum_insert hwNotS, hrem_eq]
            have hmono_S : ∑ z ∈ S, (outN D (M.erase w) z).card ≤ ∑ z ∈ S, (outN D (N \ S) z).card :=
              sum_le_sum fun z _ => card_le_card fun y hy =>
                mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            have htri_le : tk_triBudget q (N.card - i) ≤ tk_triBudget q N.card := tk_triBudget_mono (Nat.sub_le _ _)
            by_cases hMgtq : q < M.card
            · rw [ite_eq_left hMgtq] at hwRem
              have hstep_tri := tk_triBudget_step (q := q) (m := N.card - i) (by omega)
              rw [show N.card - i - 1 = N.card - (i + 1) by omega] at hstep_tri
              omega
            · rw [ite_eq_right hMgtq] at hwRem
              have htri_mono2 : tk_triBudget q (N.card - (i + 1)) ≤ tk_triBudget q (N.card - i) :=
                tk_triBudget_mono (by omega)
              omega
          exact ⟨S', hS'N, hS'card, hS'pos, hS'cross⟩
      obtain ⟨S, hSN, hScard, hSpos, hScross⟩ := hgreedy h hsize
      have ds : Disjoint U S := un.mono_right hSN
      have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
        intro v vu
        have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
          intro x hx
          obtain ⟨xa, xmiss⟩ := mem_sdiff.mp hx
          refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
          rcases mem_union.mp (closedU v vu xa) with xu | xn
          · exact mem_union_left _ xu
          · by_cases xs : x ∈ S
            · exact mem_union_right _ xs
            · exact (xmiss (mem_sdiff.mpr ⟨xn, xs⟩)).elim
        have h1 := card_le_card hsub
        have h2 := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
        have h3 := card_sdiff_add_card_eq_card hSN
        have hNS : (N \ S).card = N.card - h := Nat.eq_sub_of_add_eq (hScard ▸ h3)
        have h4 := degU v vu
        linarith only [width, h4, h2, h1, hNS]
      have keep : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
        intro z hz
        have hsplit : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
          intro y hy
          rcases mem_union.mp (closedN z (hSN hz) hy) with hun | hyT
          · refine mem_union_left _ ?_
            rcases mem_union.mp hun with hyU | hyN
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩)
            · by_cases hyS : y ∈ S
              · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩)
              · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyN, hyS⟩, (mem_outN.mp hy).2⟩)
          · exact mem_union_right _ hyT
        have hc1 := (degN z (hSN hz)).trans ((card_le_card hsplit).trans (card_union_le _ _))
        have hc2 := card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)
        omega
      refine ⟨S, hSN, hScard, fun v hv => ?_, ?_⟩
      · rcases mem_union.mp hv with hvU | hvS
        · exact d1.trans (core v hvU)
        · exact hSpos v hvS
      · rw [ite_eq_left ⟨rfl, hqN⟩, card_union_of_disjoint ds, hScard, sum_union ds]
        have hzeroU : ∑ v ∈ U, (d - (outN D (U ∪ S) v).card) = 0 :=
          sum_eq_zero fun v hv => Nat.sub_eq_zero_of_le (core v hv)
        have hsumS : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤
            h * (d - 1) + ∑ z ∈ S, (outN D (N \ S) z).card := by
          calc ∑ z ∈ S, (d - (outN D (U ∪ S) z).card)
              ≤ ∑ z ∈ S, ((d - 1) + (outN D (N \ S) z).card) :=
                sum_le_sum fun z hz => by have := keep z hz; omega
            _ = (∑ _z ∈ S, (d - 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := sum_add_distrib
            _ = h * (d - 1) + ∑ z ∈ S, (outN D (N \ S) z).card := by
                  rw [sum_const, smul_eq_mul, hScard]
        rw [hzeroU, zero_add, Nat.zero_add]; omega

/-- Discrete Abel summation in `ℤ` for an antitone kernel `H(k - j)`. -/
private theorem tk_abel_antitone_Icc (U H : ℕ → ℤ) (hU0 : U 0 = 0) :
    ∀ k, 1 ≤ k →
      ∑ j ∈ Icc 1 k, (U j - U (j - 1)) * H (k - j) =
        U k * H 0 + ∑ s ∈ Icc 1 (k - 1), U s * (H (k - s) - H (k - s - 1)) := by
  have hgen : ∀ (f : ℕ → ℤ) (N : ℕ), 1 ≤ N →
      ∑ j ∈ Icc 1 N, (U j - U (j - 1)) * f j =
        U N * f N + ∑ s ∈ Icc 1 (N - 1), U s * (f s - f (s + 1)) := by
    intro f N
    induction N with
    | zero => intro h; omega
    | succ M ihM =>
      intro _
      by_cases hM0 : M = 0
      · subst hM0; simp [hU0]
      · rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), ihM (by omega),
          show M + 1 - 1 = M by omega,
          show Icc 1 M = Icc 1 ((M - 1) + 1) by congr 1; omega,
          sum_Icc_succ_top (by omega : 1 ≤ (M - 1) + 1),
          show M - 1 + 1 = M by omega]
        ring
  intro k hk1
  have h1 := hgen (fun j => H (k - j)) k hk1
  rw [Nat.sub_self] at h1
  exact h1

/-- Linear Abel identity: `∑_{s=1}^{k-1} s * (H (k - s) - H (k - s - 1)) = ∑_{j=1}^{k-1} (H j - H 0)`. -/
private theorem tk_abel_linear_Icc (H : ℕ → ℤ) :
    ∀ (k : ℕ), 1 ≤ k →
      ∑ s ∈ Icc 1 (k - 1), (s : ℤ) * (H (k - s) - H (k - s - 1)) =
        ∑ j ∈ Icc 1 (k - 1), (H j - H 0) := by
  intro k hk1
  have h1 := tk_abel_antitone_Icc (fun j => (j : ℤ)) H rfl k hk1
  have hrew : ∑ j ∈ Icc 1 k, ((j : ℤ) - ((j - 1 : ℕ) : ℤ)) * H (k - j) =
      ∑ j ∈ Icc 1 k, H (k - j) := by
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [Nat.cast_sub hj1]; push_cast; ring
  rw [hrew] at h1
  have hbij : ∑ j ∈ Icc 1 k, H (k - j) = H 0 + ∑ j ∈ Icc 1 (k - 1), H j := by
    have hsplit : Icc 1 k = insert k (Icc 1 (k - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega), Nat.sub_self]
    congr 1
    exact sum_bij (fun j _ => k - j)
      (fun j hj => mem_Icc.mpr (by have := mem_Icc.mp hj; omega))
      (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
      (fun j hj => ⟨k - j, mem_Icc.mpr (by have := mem_Icc.mp hj; omega), by have := mem_Icc.mp hj; omega⟩)
      (fun _ _ => rfl)
  have hconst : ∑ _j ∈ Icc 1 (k - 1), H 0 = ((k - 1 : ℕ) : ℤ) * H 0 := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show k - 1 + 1 - 1 = k - 1 by omega]
  rw [hbij] at h1
  rw [sum_sub_distrib, hconst, Nat.cast_sub hk1]
  push_cast; linarith only [h1]

/-- Telescoping identity: `∑_{s=1}^{k-1} (H (k - s) - H (k - s - 1)) = H (k - 1) - H 0`. -/
private theorem tk_abel_const_Icc (H : ℕ → ℤ) :
    ∀ (k : ℕ), 1 ≤ k →
      ∑ s ∈ Icc 1 (k - 1), (H (k - s) - H (k - s - 1)) = H (k - 1) - H 0 := by
  intro k hk1
  have hrew : ∑ s ∈ Icc 1 (k - 1), (H (k - s) - H (k - s - 1)) =
      ∑ j ∈ Icc 1 (k - 1), (H j - H (j - 1)) :=
    sum_bij (fun s _ => k - s)
      (fun s hs => mem_Icc.mpr (by have := mem_Icc.mp hs; omega))
      (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
      (fun j hj => ⟨k - j, mem_Icc.mpr (by have := mem_Icc.mp hj; omega), by have := mem_Icc.mp hj; omega⟩)
      (fun s hs => by have := mem_Icc.mp hs; congr 1)
  rw [hrew]
  generalize k - 1 = n
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ihm, Nat.add_sub_cancel]; ring

/-- Uniform degree-4 `ℤ`-polynomial positivity helper under `DipKillRegime q Δ`.
Clears the exact ratio `Q * K^2 * (q^4)` without any per-`q` computation. -/
private theorem dipKill_poly4_pos {q Δ : ℕ}
    (hcases : (304 ≤ q ∧ 60 * Δ ≤ q) ∨ (322 ≤ q ∧ 50 * Δ ≤ q))
    {a4 a3 b3 a2 b2 c2 a1 b1 c1 a0 b0 c0 : ℤ}
    (h2 : 0 ≤ a3) (h3 : 0 ≤ b3) (h4 : 0 ≤ a2) (h5 : 0 ≤ b2) (h6 : 0 ≤ c2)
    (h7 : 0 ≤ a1) (h8 : 0 ≤ b1) (h9 : 0 ≤ c1) (h10 : 0 ≤ a0) (h11 : 0 ≤ b0) (h12 : 0 ≤ c0)
    (h60 : 304 ^ 3 * 3600 * (a3 * 3600 + b3 * 60 * 304 + c2 * 304) +
           304 ^ 2 * 3600 * (a2 * 3600 + b2 * 60 * 304 + c1 * 304) +
           304 * 3600 * (a1 * 3600 + b1 * 60 * 304 + c0 * 304) +
           3600 * (a0 * 3600 + b0 * 60 * 304) < a4 * 304 ^ 4 * 3600 * 3600)
    (h50 : 322 ^ 3 * 2500 * (a3 * 2500 + b3 * 50 * 322 + c2 * 322) +
           322 ^ 2 * 2500 * (a2 * 2500 + b2 * 50 * 322 + c1 * 322) +
           322 * 2500 * (a1 * 2500 + b1 * 50 * 322 + c0 * 322) +
           2500 * (a0 * 2500 + b0 * 50 * 322) < a4 * 322 ^ 4 * 2500 * 2500) :
    0 < a4 * (q : ℤ) ^ 4 - a3 * (q : ℤ) ^ 3 - b3 * (Δ : ℤ) * (q : ℤ) ^ 3 -
        a2 * (q : ℤ) ^ 2 - b2 * (Δ : ℤ) * (q : ℤ) ^ 2 - c2 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
        a1 * (q : ℤ) - b1 * (Δ : ℤ) * (q : ℤ) - c1 * (Δ : ℤ) ^ 2 * (q : ℤ) -
        a0 - b0 * (Δ : ℤ) - c0 * (Δ : ℤ) ^ 2 := by
  have hcheck : ∀ (Q K : ℤ), 1 ≤ Q → 1 ≤ K → Q ≤ (q : ℤ) → K * (Δ : ℤ) ≤ (q : ℤ) →
      Q ^ 3 * K ^ 2 * (a3 * K ^ 2 + b3 * K * Q + c2 * Q) +
      Q ^ 2 * K ^ 2 * (a2 * K ^ 2 + b2 * K * Q + c1 * Q) +
      Q * K ^ 2 * (a1 * K ^ 2 + b1 * K * Q + c0 * Q) +
      K ^ 2 * (a0 * K ^ 2 + b0 * K * Q) < a4 * Q ^ 4 * K ^ 2 * K ^ 2 →
      0 < a4 * (q : ℤ) ^ 4 - a3 * (q : ℤ) ^ 3 - b3 * (Δ : ℤ) * (q : ℤ) ^ 3 -
          a2 * (q : ℤ) ^ 2 - b2 * (Δ : ℤ) * (q : ℤ) ^ 2 - c2 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
          a1 * (q : ℤ) - b1 * (Δ : ℤ) * (q : ℤ) - c1 * (Δ : ℤ) ^ 2 * (q : ℤ) -
          a0 - b0 * (Δ : ℤ) - c0 * (Δ : ℤ) ^ 2 := by
    intro Q K hQ1 hK1 hqQ hKD hnum
    have hq0 : (0 : ℤ) < (q : ℤ) := by linarith only [hQ1, hqQ]
    have hΔ0 : (0 : ℤ) ≤ (Δ : ℤ) := Nat.cast_nonneg Δ
    have hq2 : Q * (q : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith only [hqQ, hq0]
    have hq3 : Q * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by nlinarith only [hqQ, hq2, hq0]
    have hq4_1 : Q * (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 4 := by nlinarith only [hqQ, hq3, hq0]
    have hq4_2 : Q ^ 2 * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by nlinarith only [hQ1, hqQ, hq2, hq4_1]
    have hq4_3 : Q ^ 3 * (q : ℤ) ≤ (q : ℤ) ^ 4 := by nlinarith only [hQ1, hqQ, hq3, hq4_2]
    have hq4_4 : Q ^ 4 ≤ (q : ℤ) ^ 4 := pow_le_pow_left₀ (by linarith only [hQ1]) hqQ 4
    have hKD2 : K ^ 2 * (Δ : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by
      have h := pow_le_pow_left₀ (mul_nonneg (by linarith only [hK1]) hΔ0) hKD 2
      linarith only [h]
    have hM_pos : 0 < Q ^ 4 * K ^ 2 * K ^ 2 := by positivity
    have hq2_nn : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
    have hq3_nn : (0 : ℤ) ≤ (q : ℤ) ^ 3 := by positivity
    have hQ0 : (0 : ℤ) ≤ Q := by linarith only [hQ1]
    have hK0 : (0 : ℤ) ≤ K := by linarith only [hK1]
    have b_a3 : (Q ^ 4 * K ^ 2 * K ^ 2) * (a3 * (q : ℤ) ^ 3) ≤ (Q ^ 3 * K ^ 2 * (a3 * K ^ 2)) * (q : ℤ) ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hq4_1 (by positivity : 0 ≤ a3 * Q ^ 3 * K ^ 4)
      linarith only [h]
    have b_b3 : (Q ^ 4 * K ^ 2 * K ^ 2) * (b3 * (Δ : ℤ) * (q : ℤ) ^ 3) ≤
        (Q ^ 3 * K ^ 2 * (b3 * K * Q)) * (q : ℤ) ^ 4 := by
      have h1 : K * (Δ : ℤ) * (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 4 := by nlinarith only [hKD, hq3_nn]
      have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b3 * Q ^ 4 * K ^ 3)
      linarith only [h]
    have b_c2 : (Q ^ 4 * K ^ 2 * K ^ 2) * (c2 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2) ≤
        (Q ^ 3 * K ^ 2 * (c2 * Q)) * (q : ℤ) ^ 4 := by
      have h1 : K ^ 2 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by nlinarith only [hKD2, hq2_nn]
      have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c2 * Q ^ 4 * K ^ 2)
      linarith only [h]
    have b_a2 : (Q ^ 4 * K ^ 2 * K ^ 2) * (a2 * (q : ℤ) ^ 2) ≤ (Q ^ 2 * K ^ 2 * (a2 * K ^ 2)) * (q : ℤ) ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hq4_2 (by positivity : 0 ≤ a2 * Q ^ 2 * K ^ 4)
      linarith only [h]
    have b_b2 : (Q ^ 4 * K ^ 2 * K ^ 2) * (b2 * (Δ : ℤ) * (q : ℤ) ^ 2) ≤
        (Q ^ 2 * K ^ 2 * (b2 * K * Q)) * (q : ℤ) ^ 4 := by
      have h' : K * (Δ : ℤ) * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by nlinarith only [hKD, hq2_nn]
      have h1 : Q * K * (Δ : ℤ) * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by nlinarith only [h', hq4_1, hQ0]
      have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b2 * Q ^ 3 * K ^ 3)
      linarith only [h]
    have b_c1 : (Q ^ 4 * K ^ 2 * K ^ 2) * (c1 * (Δ : ℤ) ^ 2 * (q : ℤ)) ≤
        (Q ^ 2 * K ^ 2 * (c1 * Q)) * (q : ℤ) ^ 4 := by
      have h' : K ^ 2 * (Δ : ℤ) ^ 2 * (q : ℤ) ≤ (q : ℤ) ^ 3 := by nlinarith only [hKD2, hq0]
      have h1 : Q * K ^ 2 * (Δ : ℤ) ^ 2 * (q : ℤ) ≤ (q : ℤ) ^ 4 := by nlinarith only [h', hq4_1, hQ0]
      have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c1 * Q ^ 3 * K ^ 2)
      linarith only [h]
    have b_a1 : (Q ^ 4 * K ^ 2 * K ^ 2) * (a1 * (q : ℤ)) ≤ (Q * K ^ 2 * (a1 * K ^ 2)) * (q : ℤ) ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hq4_3 (by positivity : 0 ≤ a1 * Q * K ^ 4)
      linarith only [h]
    have b_b1 : (Q ^ 4 * K ^ 2 * K ^ 2) * (b1 * (Δ : ℤ) * (q : ℤ)) ≤
        (Q * K ^ 2 * (b1 * K * Q)) * (q : ℤ) ^ 4 := by
      have h' : K * (Δ : ℤ) * (q : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith only [hKD, hq0]
      have h1 : Q ^ 2 * K * (Δ : ℤ) * (q : ℤ) ≤ (q : ℤ) ^ 4 := by
        have hQ2 : (0 : ℤ) ≤ Q ^ 2 := by positivity
        nlinarith only [h', hq4_2, hQ2]
      have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b1 * Q ^ 2 * K ^ 3)
      linarith only [h]
    have b_c0 : (Q ^ 4 * K ^ 2 * K ^ 2) * (c0 * (Δ : ℤ) ^ 2) ≤
        (Q * K ^ 2 * (c0 * Q)) * (q : ℤ) ^ 4 := by
      have h1 : Q ^ 2 * K ^ 2 * (Δ : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by
        have hQ2 : (0 : ℤ) ≤ Q ^ 2 := by positivity
        nlinarith only [hKD2, hq4_2, hQ2]
      have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c0 * Q ^ 2 * K ^ 2)
      linarith only [h]
    have b_a0 : (Q ^ 4 * K ^ 2 * K ^ 2) * a0 ≤ (K ^ 2 * (a0 * K ^ 2)) * (q : ℤ) ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hq4_4 (by positivity : 0 ≤ a0 * K ^ 4)
      linarith only [h]
    have b_b0 : (Q ^ 4 * K ^ 2 * K ^ 2) * (b0 * (Δ : ℤ)) ≤ (K ^ 2 * (b0 * K * Q)) * (q : ℤ) ^ 4 := by
      have h1 : Q ^ 3 * K * (Δ : ℤ) ≤ (q : ℤ) ^ 4 := by
        have hQ3 : (0 : ℤ) ≤ Q ^ 3 := by positivity
        nlinarith only [hKD, hq4_3, hQ3]
      have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b0 * Q * K ^ 3)
      linarith only [h]
    have hq4_pos : (0 : ℤ) < (q : ℤ) ^ 4 := by positivity
    have hmul := mul_lt_mul_of_pos_right hnum hq4_pos
    have htot : (Q ^ 4 * K ^ 2 * K ^ 2) * (a3 * (q : ℤ) ^ 3 + b3 * (Δ : ℤ) * (q : ℤ) ^ 3 +
        a2 * (q : ℤ) ^ 2 + b2 * (Δ : ℤ) * (q : ℤ) ^ 2 + c2 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2 +
        a1 * (q : ℤ) + b1 * (Δ : ℤ) * (q : ℤ) + c1 * (Δ : ℤ) ^ 2 * (q : ℤ) +
        a0 + b0 * (Δ : ℤ) + c0 * (Δ : ℤ) ^ 2) <
        (Q ^ 4 * K ^ 2 * K ^ 2) * (a4 * (q : ℤ) ^ 4) := by
      linarith only [b_a3, b_b3, b_c2, b_a2, b_b2, b_c1, b_a1, b_b1, b_c0, b_a0, b_b0, hmul]
    nlinarith only [htot, hM_pos]
  rcases hcases with ⟨hq, hD⟩ | ⟨hq, hD⟩
  · exact hcheck 304 60 (by norm_num) (by norm_num) (by exact_mod_cast hq) (by exact_mod_cast hD) h60
  · exact hcheck 322 50 (by norm_num) (by norm_num) (by exact_mod_cast hq) (by exact_mod_cast hD) h50

set_option maxHeartbeats 1200000 in
/-- Standalone Range-C 4-corner concave certificate in `ℚ` (small context for instant elaboration). -/
private theorem dipKill_rangeC_fQ_pos {q Δ k c : ℕ}
    (hcases : (304 ≤ q ∧ 60 * Δ ≤ q) ∨ (322 ≤ q ∧ 50 * Δ ≤ q))
    (hq304 : 304 ≤ q) (hc_br : 9 * c ≤ q ∧ q ≤ 9 * c + 8)
    (hkc2 : c + 2 ≤ k) (hk_q : 2 * k ≤ q) :
    let qQ : ℚ := (q : ℚ)
    let ΔQ : ℚ := (Δ : ℚ)
    let rQ : ℚ := qQ + ΔQ
    let Ux : ℚ := (k : ℚ) * (rQ + 2) + 4 * ΔQ + 10
    0 < 2 * (Ux - ((k : ℚ) - 1 - (c : ℚ)) * (rQ - 1)) * (qQ ^ 2 - 8 * ΔQ * qQ - 30 * qQ - 9) +
        16 * ((rQ - 1) * ((3 * qQ + 4 * ΔQ) / 4) * ((qQ - 12) / 13) * (2 * (c : ℚ) - qQ / 13 + 1) +
              (rQ - 1) ^ 2 * ((k : ℚ) * ((k : ℚ) - 1) - (c : ℚ) * ((c : ℚ) + 1)) -
              2 * ΔQ * (k : ℚ) * (rQ - 1) - Ux ^ 2) := by
  intro qQ ΔQ rQ
  let fQ : ℚ → ℚ → ℚ := fun x cv =>
    let Ux := x * (rQ + 2) + 4 * ΔQ + 10
    2 * (Ux - (x - 1 - cv) * (rQ - 1)) * (qQ ^ 2 - 8 * ΔQ * qQ - 30 * qQ - 9) +
    16 * ((rQ - 1) * ((3 * qQ + 4 * ΔQ) / 4) * ((qQ - 12) / 13) * (2 * cv - qQ / 13 + 1) +
          (rQ - 1) ^ 2 * (x * (x - 1) - cv * (cv + 1)) -
          2 * ΔQ * x * (rQ - 1) - Ux ^ 2)
  change 0 < fQ (k : ℚ) (c : ℚ)
  have hconc_x : ∀ cv xLo xHi x : ℚ, xLo ≤ x → x ≤ xHi → xLo < xHi →
      0 < fQ xLo cv → 0 < fQ xHi cv → 0 < fQ x cv := by
    intro cv xLo xHi x hlo hhi hlt h1 h2
    have hid : (xHi - xLo) * fQ x cv =
        (xHi - x) * fQ xLo cv + (x - xLo) * fQ xHi cv +
        16 * (6 * rQ + 3) * (xHi - xLo) * (x - xLo) * (xHi - x) := by
      dsimp only [fQ]; ring
    have hr3 : (0 : ℚ) < 6 * rQ + 3 := by dsimp only [rQ, qQ, ΔQ]; positivity
    have ht3 : 0 ≤ 16 * (6 * rQ + 3) * (xHi - xLo) * (x - xLo) * (xHi - x) := by
      have hA : 0 ≤ (xHi - xLo) * (x - xLo) := mul_nonneg (by linarith only [hlt]) (by linarith only [hlo])
      have hB : 0 ≤ 16 * (6 * rQ + 3) * ((xHi - xLo) * (x - xLo)) * (xHi - x) :=
        mul_nonneg (mul_nonneg (by linarith only [hr3]) hA) (by linarith only [hhi])
      linarith only [hB]
    have hpos : 0 < (xHi - xLo) * fQ x cv := by
      rw [hid]
      by_cases heq : x = xLo
      · rw [heq, sub_self, zero_mul, add_zero]
        have h' : 0 < (xHi - xLo) * fQ xLo cv := mul_pos (by linarith only [hlt]) h1
        linarith only [h', ht3]
      · have hgt : 0 < x - xLo := lt_of_le_of_ne (by linarith only [hlo]) (Ne.symm (sub_ne_zero.mpr heq))
        have t1 : 0 ≤ (xHi - x) * fQ xLo cv := mul_nonneg (by linarith only [hhi]) h1.le
        have t2 : 0 < (x - xLo) * fQ xHi cv := mul_pos hgt h2
        linarith only [t1, t2, ht3]
    exact pos_of_mul_pos_right hpos (by linarith only [hlt])
  have hconc_c_lo : ∀ cLo cHi cv : ℚ, cLo ≤ cv → cv ≤ cHi → cLo < cHi →
      0 < fQ (cLo + 2) cLo → 0 < fQ (cHi + 2) cHi → 0 < fQ (cv + 2) cv := by
    intro cLo cHi cv hlo hhi hlt h1 h2
    have hid : (cHi - cLo) * fQ (cv + 2) cv =
        (cHi - cv) * fQ (cLo + 2) cLo + (cv - cLo) * fQ (cHi + 2) cHi +
        16 * (rQ + 2) ^ 2 * (cHi - cLo) * (cv - cLo) * (cHi - cv) := by
      dsimp only [fQ]; ring
    have ht3 : 0 ≤ 16 * (rQ + 2) ^ 2 * (cHi - cLo) * (cv - cLo) * (cHi - cv) := by
      have hA : 0 ≤ (cHi - cLo) * (cv - cLo) := mul_nonneg (by linarith only [hlt]) (by linarith only [hlo])
      have hB : 0 ≤ 16 * (rQ + 2) ^ 2 * ((cHi - cLo) * (cv - cLo)) * (cHi - cv) :=
        mul_nonneg (mul_nonneg (by positivity) hA) (by linarith only [hhi])
      linarith only [hB]
    have hpos : 0 < (cHi - cLo) * fQ (cv + 2) cv := by
      rw [hid]
      by_cases heq : cv = cLo
      · rw [heq, sub_self, zero_mul, add_zero]
        have h' : 0 < (cHi - cLo) * fQ (cLo + 2) cLo := mul_pos (by linarith only [hlt]) h1
        linarith only [h', ht3]
      · have hgt : 0 < cv - cLo := lt_of_le_of_ne (by linarith only [hlo]) (Ne.symm (sub_ne_zero.mpr heq))
        have t1 : 0 ≤ (cHi - cv) * fQ (cLo + 2) cLo := mul_nonneg (by linarith only [hhi]) h1.le
        have t2 : 0 < (cv - cLo) * fQ (cHi + 2) cHi := mul_pos hgt h2
        linarith only [t1, t2, ht3]
    exact pos_of_mul_pos_right hpos (by linarith only [hlt])
  have hconc_c_hi : ∀ cLo cHi cv : ℚ, cLo ≤ cv → cv ≤ cHi → cLo < cHi →
      0 < fQ (qQ / 2) cLo → 0 < fQ (qQ / 2) cHi → 0 < fQ (qQ / 2) cv := by
    intro cLo cHi cv hlo hhi hlt h1 h2
    have hid : (cHi - cLo) * fQ (qQ / 2) cv =
        (cHi - cv) * fQ (qQ / 2) cLo + (cv - cLo) * fQ (qQ / 2) cHi +
        16 * (rQ - 1) ^ 2 * (cHi - cLo) * (cv - cLo) * (cHi - cv) := by
      dsimp only [fQ]; ring
    have ht3 : 0 ≤ 16 * (rQ - 1) ^ 2 * (cHi - cLo) * (cv - cLo) * (cHi - cv) := by
      have hA : 0 ≤ (cHi - cLo) * (cv - cLo) := mul_nonneg (by linarith only [hlt]) (by linarith only [hlo])
      have hB : 0 ≤ 16 * (rQ - 1) ^ 2 * ((cHi - cLo) * (cv - cLo)) * (cHi - cv) :=
        mul_nonneg (mul_nonneg (by positivity) hA) (by linarith only [hhi])
      linarith only [hB]
    have hpos : 0 < (cHi - cLo) * fQ (qQ / 2) cv := by
      rw [hid]
      by_cases heq : cv = cLo
      · rw [heq, sub_self, zero_mul, add_zero]
        have h' : 0 < (cHi - cLo) * fQ (qQ / 2) cLo := mul_pos (by linarith only [hlt]) h1
        linarith only [h', ht3]
      · have hgt : 0 < cv - cLo := lt_of_le_of_ne (by linarith only [hlo]) (Ne.symm (sub_ne_zero.mpr heq))
        have t1 : 0 ≤ (cHi - cv) * fQ (qQ / 2) cLo := mul_nonneg (by linarith only [hhi]) h1.le
        have t2 : 0 < (cv - cLo) * fQ (qQ / 2) cHi := mul_pos hgt h2
        linarith only [t1, t2, ht3]
    exact pos_of_mul_pos_right hpos (by linarith only [hlt])
  have hc1 : 0 < fQ ((qQ - 8) / 9 + 2) ((qQ - 8) / 9) := by
    have hZ : (0 : ℤ) < 2174 * (q : ℤ) ^ 4 - 132054 * (q : ℤ) ^ 3 - 22418 * (Δ : ℤ) * (q : ℤ) ^ 3 -
        822292 * (q : ℤ) ^ 2 - 393494 * (Δ : ℤ) * (q : ℤ) ^ 2 - 24592 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
        18247242 * (q : ℤ) - 10000462 * (Δ : ℤ) * (q : ℤ) - 1191680 * (Δ : ℤ) ^ 2 * (q : ℤ) -
        35927710 - 28145338 * (Δ : ℤ) - 6002464 * (Δ : ℤ) ^ 2 :=
      dipKill_poly4_pos hcases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hQ : (0 : ℚ) < 13689 * fQ ((qQ - 8) / 9 + 2) ((qQ - 8) / 9) := by
      have hEq : 13689 * fQ ((qQ - 8) / 9 + 2) ((qQ - 8) / 9) =
          2174 * qQ ^ 4 - 132054 * qQ ^ 3 - 22418 * ΔQ * qQ ^ 3 -
          822292 * qQ ^ 2 - 393494 * ΔQ * qQ ^ 2 - 24592 * ΔQ ^ 2 * qQ ^ 2 -
          18247242 * qQ - 10000462 * ΔQ * qQ - 1191680 * ΔQ ^ 2 * qQ -
          35927710 - 28145338 * ΔQ - 6002464 * ΔQ ^ 2 := by
        dsimp only [fQ, rQ]; ring
      rw [hEq]; dsimp only [qQ, ΔQ]; exact_mod_cast hZ
    linarith only [hQ]
  have hc2 : 0 < fQ (qQ / 9 + 2) (qQ / 9) := by
    have hZ : (0 : ℤ) < 2174 * (q : ℤ) ^ 4 - 128518 * (q : ℤ) ^ 3 - 22418 * (Δ : ℤ) * (q : ℤ) ^ 3 -
        2185108 * (q : ℤ) ^ 2 - 597958 * (Δ : ℤ) * (q : ℤ) ^ 2 - 24592 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
        26925210 * (q : ℤ) - 14331438 * (Δ : ℤ) * (q : ℤ) - 1399680 * (Δ : ℤ) ^ 2 * (q : ℤ) -
        46186686 - 37825866 * (Δ : ℤ) - 8525088 * (Δ : ℤ) ^ 2 :=
      dipKill_poly4_pos hcases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hQ : (0 : ℚ) < 13689 * fQ (qQ / 9 + 2) (qQ / 9) := by
      have hEq : 13689 * fQ (qQ / 9 + 2) (qQ / 9) =
          2174 * qQ ^ 4 - 128518 * qQ ^ 3 - 22418 * ΔQ * qQ ^ 3 -
          2185108 * qQ ^ 2 - 597958 * ΔQ * qQ ^ 2 - 24592 * ΔQ ^ 2 * qQ ^ 2 -
          26925210 * qQ - 14331438 * ΔQ * qQ - 1399680 * ΔQ ^ 2 * qQ -
          46186686 - 37825866 * ΔQ - 8525088 * ΔQ ^ 2 := by
        dsimp only [fQ, rQ]; ring
      rw [hEq]; dsimp only [qQ, ΔQ]; exact_mod_cast hZ
    linarith only [hQ]
  have hc3 : 0 < fQ (qQ / 2) ((qQ - 8) / 9) := by
    have hZ : (0 : ℤ) < 2174 * (q : ℤ) ^ 4 - 497601 * (q : ℤ) ^ 3 - 22418 * (Δ : ℤ) * (q : ℤ) ^ 3 -
        2993266 * (q : ℤ) ^ 2 - 1983446 * (Δ : ℤ) * (q : ℤ) ^ 2 - 24592 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
        13124007 * (q : ℤ) - 8751214 * (Δ : ℤ) * (q : ℤ) - 2128616 * (Δ : ℤ) ^ 2 * (q : ℤ) -
        24317410 - 18735418 * (Δ : ℤ) - 3325504 * (Δ : ℤ) ^ 2 :=
      dipKill_poly4_pos hcases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hQ : (0 : ℚ) < 13689 * fQ (qQ / 2) ((qQ - 8) / 9) := by
      have hEq : 13689 * fQ (qQ / 2) ((qQ - 8) / 9) =
          2174 * qQ ^ 4 - 497601 * qQ ^ 3 - 22418 * ΔQ * qQ ^ 3 -
          2993266 * qQ ^ 2 - 1983446 * ΔQ * qQ ^ 2 - 24592 * ΔQ ^ 2 * qQ ^ 2 -
          13124007 * qQ - 8751214 * ΔQ * qQ - 2128616 * ΔQ ^ 2 * qQ -
          24317410 - 18735418 * ΔQ - 3325504 * ΔQ ^ 2 := by
        dsimp only [fQ, rQ]; ring
      rw [hEq]; dsimp only [qQ, ΔQ]; exact_mod_cast hZ
    linarith only [hQ]
  have hc4 : 0 < fQ (qQ / 2) (qQ / 9) := by
    have hZ : (0 : ℤ) < 2174 * (q : ℤ) ^ 4 - 494065 * (q : ℤ) ^ 3 - 22418 * (Δ : ℤ) * (q : ℤ) ^ 3 -
        3974818 * (q : ℤ) ^ 2 - 2187910 * (Δ : ℤ) * (q : ℤ) ^ 2 - 24592 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
        12343383 * (q : ℤ) - 9902286 * (Δ : ℤ) * (q : ℤ) - 2336616 * (Δ : ℤ) ^ 2 * (q : ℤ) -
        24120018 - 18551754 * (Δ : ℤ) - 3706560 * (Δ : ℤ) ^ 2 :=
      dipKill_poly4_pos hcases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hQ : (0 : ℚ) < 13689 * fQ (qQ / 2) (qQ / 9) := by
      have hEq : 13689 * fQ (qQ / 2) (qQ / 9) =
          2174 * qQ ^ 4 - 494065 * qQ ^ 3 - 22418 * ΔQ * qQ ^ 3 -
          3974818 * qQ ^ 2 - 2187910 * ΔQ * qQ ^ 2 - 24592 * ΔQ ^ 2 * qQ ^ 2 -
          12343383 * qQ - 9902286 * ΔQ * qQ - 2336616 * ΔQ ^ 2 * qQ -
          24120018 - 18551754 * ΔQ - 3706560 * ΔQ ^ 2 := by
        dsimp only [fQ, rQ]; ring
      rw [hEq]; dsimp only [qQ, ΔQ]; exact_mod_cast hZ
    linarith only [hQ]
  have hc_lo_Q : (qQ - 8) / 9 ≤ (c : ℚ) := by
    have : (q : ℚ) ≤ 9 * (c : ℚ) + 8 := by exact_mod_cast hc_br.2
    dsimp only [qQ]; linarith only [this]
  have hc_hi_Q : (c : ℚ) ≤ qQ / 9 := by
    have : 9 * (c : ℚ) ≤ (q : ℚ) := by exact_mod_cast hc_br.1
    dsimp only [qQ]; linarith only [this]
  have hf_lo : 0 < fQ ((c : ℚ) + 2) (c : ℚ) :=
    hconc_c_lo ((qQ - 8) / 9) (qQ / 9) (c : ℚ) hc_lo_Q hc_hi_Q (by linarith only []) hc1 hc2
  have hf_hi : 0 < fQ (qQ / 2) (c : ℚ) :=
    hconc_c_hi ((qQ - 8) / 9) (qQ / 9) (c : ℚ) hc_lo_Q hc_hi_Q (by linarith only []) hc3 hc4
  have hk_lo_Q : (c : ℚ) + 2 ≤ (k : ℚ) := by exact_mod_cast hkc2
  have hk_hi_Q : (k : ℚ) ≤ qQ / 2 := by
    have : 2 * (k : ℚ) ≤ (q : ℚ) := by exact_mod_cast hk_q
    dsimp only [qQ]; linarith only [this]
  have hq304Q : (304 : ℚ) ≤ qQ := by dsimp only [qQ]; exact_mod_cast hq304
  exact hconc_x (c : ℚ) ((c : ℚ) + 2) (qQ / 2) (k : ℚ) hk_lo_Q hk_hi_Q
    (by linarith only [hc_hi_Q, hq304Q]) hf_lo hf_hi

set_option maxHeartbeats 1200000 in
/-- **Parity-Free Fixed-Cutoff Antitone-Abel Dip-Kill (`no_sinkSCC_nonfan_dip_contra_gen`):**
Works uniformly for **BOTH even and odd `q`**, ALL layers `1 ≤ t ≤ q / 2 + 1` (covering both
reach `b + 1` and reach `b + 2`!), under `DipKillRegime q Δ` (`(304 ≤ q ∧ 60 * Δ ≤ q)` or
`(322 ≤ q ∧ 50 * Δ ≤ q)`). Uses fixed `d_use = q / 4`, `m₀ = q / 13`, `c = q / 9`, exact linear
Abel summation `∑_{s=1}^{k-1} s * (H (k - s) - H (k - s - 1)) = ∑_{j=1}^{k-1} (H j - H 0)`,
and the 4-corner concave certificate (`den = 13689`, leading `+2174 * q^4`)! -/
theorem no_sinkSCC_nonfan_dip_contra_gen
    {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q Δ shift t : ℕ}
    (hreg : DipKillRegime q Δ)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hshift : shift ≤ Δ)
    (sub : ∀ i, 1 ≤ i → i ≤ t + 1 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ t + 1 → 1 ≤ j → j ≤ t + 1 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ t → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfloor : ∀ s, 1 ≤ s → s ≤ max 1 (t - 1) →
      (q + Δ) * s - shift - layerFanDeltaCount D V q Δ L s ≤ ((Icc 1 s).biUnion L).card)
    (ht1 : 1 ≤ t) (htb : t ≤ q / 2 + 1)
    (hdip : (L (t + 1)).card ≤ q + Δ - 1)
    (hE_le : ((Icc 1 (t + 1)).biUnion L).card ≤
      (q + Δ) * (t + 1) - shift - layerFanDeltaCount D V q Δ L (t + 1) + 2 * Δ)
    (noSCC : ¬ TentHasClosedSinkSCC D V (L t) (L (t + 1))) :
    False := by
  classical
  obtain ⟨hΔ3, hq304, h50Δ, hq65, hlin, h25Δ, hwedge⟩ := dipKillRegime_basic hreg
  have htri_le_q : (3 * Δ + 1) * (3 * Δ + 2) ≤ 2 * q := hreg.2.2
  have hcases := hreg.2.1
  set b₁ := q / 2
  set r := q + Δ
  have hb1_br : 2 * b₁ ≤ q ∧ q ≤ 2 * b₁ + 1 := by dsimp only [b₁]; omega
  -- Case 1: `t = 1` → `L 1` itself is a nonempty closed sink SCC facing `L 2`!
  by_cases ht_eq1 : t = 1
  · subst ht_eq1
    have hL1_ge : r - shift ≤ (L 1).card := by
      have h1 := hfloor 1 le_rfl (by omega)
      rw [Icc_self, singleton_biUnion, layerFanDeltaCount_one, Nat.mul_one, Nat.sub_zero] at h1
      exact h1
    have hL1_ne : (L 1).Nonempty := card_pos.mp (by omega)
    have hL1_cl : ∀ z ∈ L 1, outN D V z ⊆ L 1 ∪ L 2 := fun z hz y hy => by
      have hst := stepL 1 le_rfl le_rfl z hz hy
      rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at hst
      exact hst
    exact noSCC ⟨L 1, Subset.rfl, hL1_ne, hL1_cl⟩
  -- Hence `2 ≤ t ≤ b₁ + 1`; put `k := t - 1 ∈ [1, b₁]`.
  set k := t - 1
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hkb : k ≤ b₁ := by dsimp only [k, b₁]; omega
  have hkt : k + 1 = t := by dsimp only [k]; omega
  set U := (Icc 1 k).biUnion L
  set Ut := (Icc 1 t).biUnion L
  set N := L t
  set T := L (t + 1)
  have hdisj_all : ∀ s, s ≤ t + 1 → Set.PairwiseDisjoint (Icc 1 s : Set ℕ) L := fun s hs i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hUV : U ⊆ V := biUnion_subset.mpr fun i hi => sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
  have hUtV : Ut ⊆ V := biUnion_subset.mpr fun i hi => sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
  have hNV : N ⊆ V := sub t ht1 (by omega)
  have hTV : T ⊆ V := sub (t + 1) (by omega) le_rfl
  have hUN : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i t (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      ht1 (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hUtT : Disjoint Ut T := disjoint_left.mpr fun x hxU hxT => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (t + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega)) hxi hxT
  have hUt_eq : Ut = U ∪ N := by
    ext x; simp only [Ut, U, N, mem_biUnion, mem_union, mem_Icc]
    constructor
    · rintro ⟨i, ⟨hi1, hit⟩, hxi⟩
      by_cases hik : i ≤ k
      · exact Or.inl ⟨i, ⟨hi1, hik⟩, hxi⟩
      · exact Or.inr ((show i = t by omega) ▸ hxi)
    · rintro (⟨i, ⟨hi1, hik⟩, hxi⟩ | hxt)
      · exact ⟨i, ⟨hi1, by omega⟩, hxi⟩
      · exact ⟨t, ⟨ht1, le_rfl⟩, hxt⟩
  have hUt1_card : ((Icc 1 (t + 1)).biUnion L).card = Ut.card + T.card := by
    have hun : (Icc 1 (t + 1)).biUnion L = Ut ∪ T := by
      ext x; simp only [Ut, T, mem_biUnion, mem_union, mem_Icc]
      constructor
      · rintro ⟨i, ⟨hi1, hit⟩, hxi⟩
        by_cases hi : i ≤ t
        · exact Or.inl ⟨i, ⟨hi1, hi⟩, hxi⟩
        · exact Or.inr ((show i = t + 1 by omega) ▸ hxi)
      · rintro (⟨i, ⟨hi1, hi⟩, hxi⟩ | hxt)
        · exact ⟨i, ⟨hi1, by omega⟩, hxi⟩
        · exact ⟨t + 1, ⟨by omega, le_rfl⟩, hxt⟩
    rw [hun, card_union_of_disjoint hUtT]
  have hUt_card : Ut.card = U.card + N.card := by rw [hUt_eq, card_union_of_disjoint hUN]
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv y hy => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    have hst := stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hst
    have hat : a ≤ t := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
    rw [← hUt_eq]; exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hat⟩, hya⟩
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
    have hst := stepL t ht1 le_rfl z hz hy
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hst
    by_cases hat : a ≤ t
    · exact mem_union_left _ (by rw [← hUt_eq]; exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hat⟩, hya⟩)
    · exact mem_union_right _ (by change y ∈ L (t + 1); exact (show a = t + 1 by have := (mem_Icc.mp ha).2; omega) ▸ hya)
  have hU_ne : U.Nonempty := by
    have h1 := hfloor k hk1 (by omega)
    have hfc := layerFanDeltaCount_le_pred D V q Δ L k
    have : 0 < U.card := by
      have : r * k ≥ r := Nat.le_mul_of_pos_right r (by omega)
      dsimp only [U, r] at h1 this ⊢; omega
    exact card_pos.mp this
  have hUt_ne : Ut.Nonempty := hU_ne.mono (by rw [hUt_eq]; exact subset_union_left)
  -- Step 1: Bound `d_dip := r - T.card` and `δ_t := r - N.card` via `above_diagonal_all` on `Ut` and `U`!
  set d_dip := r - T.card
  have hd_dip1 : 1 ≤ d_dip := by dsimp only [d_dip]; omega
  have hUt_le_ddip : Ut.card ≤ t * r + d_dip + 2 * Δ := by
    have h1 : Ut.card + (r - d_dip) ≤ r * (t + 1) + 2 * Δ := by
      have : T.card = r - d_dip := by dsimp only [d_dip]; omega
      omega
    have hmul : r * (t + 1) = t * r + r := by ring
    omega
  have hddip_bound : d_dip * (q - 1) ≤ t * r + 2 * Δ := by
    by_contra hgt
    have hdeg_Ut : ∀ v ∈ Ut, min q d_dip ≤ (outN D Ut v).card := by
      intro v hv
      have hsplit : outN D V v ⊆ outN D Ut v ∪ T := fun y hy => by
        have hcl : outN D V v ⊆ Ut ∪ T := by
          rw [hUt_eq] at hv ⊢
          rcases mem_union.mp hv with hvU | hvN
          · exact (hclosedU v hvU).trans subset_union_left
          · exact hclosedN v hvN
        rcases mem_union.mp (hcl hy) with hyU | hyT
        · exact mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩)
        · exact mem_union_right _ hyT
      have hc := (reg v (hUtV hv)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
      dsimp only [d_dip, r] at hc ⊢; omega
    have hbig := above_diagonal_all (q := q) (r := min q d_dip) (min_le_left _ _) D Ut hUt_ne hdeg_Ut
      (free.mono_set hUtV)
    by_cases hq_le : q ≤ d_dip
    · rw [min_eq_left hq_le] at hbig
      have hUt_lt : Ut.card ≤ (b₁ + 2) * r + 2 * Δ := by
        have : t * r + d_dip ≤ (b₁ + 2) * r := by
          have : d_dip ≤ r := by dsimp only [d_dip]; omega
          dsimp only [b₁] at htb ⊢; nlinarith only [htb, this]
        omega
      dsimp only [b₁, r] at *; nlinarith only [hbig, hUt_lt, hb1_br.1, h50Δ, hq304]
    · rw [min_eq_right (by omega)] at hbig
      have hmul : d_dip * (q - 1) + d_dip = q * d_dip := by
        cases q with | zero => omega | succ q' => simp; ring
      omega
  have hddip_le_k3 : d_dip ≤ k + Δ + 2 := by
    have h1 : t * r + 2 * Δ ≤ (k + Δ + 2) * (q - 1) := by
      have ht_eq : t = k + 1 := by omega
      have hq1 : q - 1 + 1 = q := by omega
      have hkb' : 2 * k ≤ q := by dsimp only [b₁] at hkb; omega
      dsimp only [r]
      have h2 : 2 * (t * (q + Δ) + 2 * Δ) ≤ 2 * ((k + Δ + 2) * (q - 1)) := by
        nlinarith only [ht_eq, hkb', h50Δ, hq304, hΔ3, hq1]
      omega
    exact Nat.le_of_mul_le_mul_right (hddip_bound.trans h1) (by omega : 0 < q - 1)
  have hN_le_max : N.card ≤ r + d_dip + 2 * Δ := by
    have hU_fl := hfloor k hk1 (by omega)
    have hfc_m : layerFanDeltaCount D V q Δ L k ≤ layerFanDeltaCount D V q Δ L (t + 1) :=
      layerFanDeltaCount_mono D V q Δ L (by omega)
    have hsub_le : shift + layerFanDeltaCount D V q Δ L (t + 1) ≤ r * (t + 1) := by
      have hfc1 := layerFanDeltaCount_le_pred D V q Δ L (t + 1)
      have hmul2 : (q + Δ) * (t + 1) ≥ (Δ + 2) * (t + 1) := Nat.mul_le_mul_right (t + 1) (by omega)
      have hmul3 : (Δ + 2) * (t + 1) = Δ * (t + 1) + 2 * (t + 1) := by ring
      have hΔ1 : Δ ≤ Δ * (t + 1) := Nat.le_mul_of_pos_right Δ (by omega)
      dsimp only [r]; omega
    have hmul : r * (t + 1) = r * k + 2 * r := by
      have : t + 1 = k + 2 := by omega
      rw [this]; ring
    have hT_eq : T.card = r - d_dip := by dsimp only [d_dip]; omega
    dsimp only [U] at hUt_card; omega
  set δ_t := r - N.card
  have hU_le_dt : U.card ≤ k * r + δ_t + d_dip + 2 * Δ := by
    have h1 : U.card + (r - δ_t) ≤ t * r + d_dip + 2 * Δ := by
      have : r - δ_t ≤ N.card := by dsimp only [δ_t]; omega
      omega
    have hmul : t * r = k * r + r := by rw [← hkt]; ring
    omega
  have hdt_bound : δ_t * (q - 1) ≤ k * r + d_dip + 2 * Δ := by
    by_contra hgt
    have hdeg_U : ∀ v ∈ U, min q δ_t ≤ (outN D U v).card := by
      intro v hv
      have hsplit : outN D V v ⊆ outN D U v ∪ N := fun y hy => by
        rcases mem_union.mp (hclosedU v hv hy) with hyU | hyN
        · exact mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩)
        · exact mem_union_right _ hyN
      have hc := (reg v (hUV hv)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
      dsimp only [δ_t, r] at hc ⊢; omega
    have hbig := above_diagonal_all (q := q) (r := min q δ_t) (min_le_left _ _) D U hU_ne hdeg_U
      (free.mono_set hUV)
    by_cases hq_le : q ≤ δ_t
    · rw [min_eq_left hq_le] at hbig
      have hU_lt : U.card ≤ (b₁ + 2) * r + 2 * Δ := by
        have : Ut.card ≤ (b₁ + 2) * r + 2 * Δ := by
          have : d_dip ≤ r := by dsimp only [d_dip]; omega
          dsimp only [b₁] at htb ⊢; nlinarith only [hUt_le_ddip, htb, this]
        omega
      dsimp only [b₁, r] at *; nlinarith only [hbig, hU_lt, hb1_br.1, h50Δ, hq304]
    · rw [min_eq_right (by omega)] at hbig
      have hmul : δ_t * (q - 1) + δ_t = q * δ_t := by
        cases q with | zero => omega | succ q' => simp; ring
      omega
  have hdt_le_k3 : δ_t ≤ k + Δ + 2 := by
    have h1 : k * r + d_dip + 2 * Δ ≤ (k + Δ + 2) * (q - 1) := by
      have hq1 : q - 1 + 1 = q := by omega
      have hkb' : 2 * k ≤ q := by dsimp only [b₁] at hkb; omega
      dsimp only [r]
      have h2 : 2 * (k * (q + Δ) + d_dip + 2 * Δ) ≤ 2 * ((k + Δ + 2) * (q - 1)) := by
        nlinarith only [hkb', hddip_le_k3, h50Δ, hq304, hΔ3, hq1]
      omega
    exact Nat.le_of_mul_le_mul_right (hdt_bound.trans h1) (by omega : 0 < q - 1)
  have hU_le_simple : U.card ≤ k * (r + 2) + 4 * Δ + 10 := by
    have hmul : k * (r + 2) = k * r + 2 * k := by ring
    omega
  -- Step 2: Peel `S ⊆ N` with fixed `d_use := q / 4`, `m₀ := q / 13`, `c := q / 9`,
  -- and sharp `bill := d_use^2 + (2 * Δ + 1) * d_use + q`!
  set d_use := q / 4
  set m₀ := q / 13
  set c := q / 9
  set bill := d_use * d_use + (2 * Δ + 1) * d_use + q
  have hd_br : 4 * d_use ≤ q ∧ q ≤ 4 * d_use + 3 := by dsimp only [d_use]; omega
  have hm0_br : 13 * m₀ ≤ q ∧ q ≤ 13 * m₀ + 12 := by dsimp only [m₀]; omega
  have hc_br : 9 * c ≤ q ∧ q ≤ 9 * c + 8 := by dsimp only [c]; omega
  have hdu_ge : 76 ≤ d_use := by omega
  have hm0_ge : 23 ≤ m₀ := by omega
  have hm0_le_c : m₀ ≤ c := by omega
  have hN_le_2q : N.card ≤ 2 * q := by
    dsimp only [r] at hN_le_max; omega
  have hN_le_q2 : N.card ≤ q * q := by nlinarith only [hN_le_2q, hq304]
  have hex_S : ∃ S ⊆ N,
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d_use - (outN D (U ∪ S) v).card) ≤ U.card + bill ∧
      (N \ S).card ≤ r - d_use := by
    by_cases hsmall : N.card + d_use ≤ r
    · refine ⟨∅, empty_subset N, ?_, ?_, by simp; omega⟩
      · intro v hv
        rw [union_empty] at hv ⊢
        have hsplit : outN D V v ⊆ outN D U v ∪ N := fun y hy => by
          rcases mem_union.mp (hclosedU v hv hy) with hyU | hyN
          · exact mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩)
          · exact mem_union_right _ hyN
        have hc := (reg v (hUV hv)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
        omega
      · rw [union_empty]
        have hzero : ∑ v ∈ U, (d_use - (outN D U v).card) = 0 := sum_eq_zero fun v hv => by
          have hsplit : outN D V v ⊆ outN D U v ∪ N := fun y hy => by
            rcases mem_union.mp (hclosedU v hv hy) with hyU | hyN
            · exact mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩)
            · exact mem_union_right _ hyN
          have hc := (reg v (hUV hv)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
          omega
        rw [hzero, add_zero]; exact Nat.le_add_right _ _
    · set h := N.card + d_use - r
      set loss := d_dip - 1
      have hh_le_N : h ≤ N.card := by dsimp only [h]; omega
      have hwidth : N.card - h + d_use ≤ r := by dsimp only [h]; omega
      have hshort : T.card + loss < r := by dsimp only [loss, d_dip]; omega
      have hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card ≤ 2 * q) := by
        by_cases hl0 : loss = 0
        · exact Or.inr ⟨hl0, hN_le_2q⟩
        · left
          have hdiv1 : (N.card - 1) / q ≤ 1 := by
            rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < q)]; omega
          omega
      obtain ⟨S, hSN, hScard, hUSpos, hcost⟩ :=
        tent_closed_shell_retained_budget free (by omega) (by omega) hNV hUN
          hclosedU hclosedN (fun v hv => (reg v (hUV hv)).ge) (fun z hz => (reg z (hNV hz)).ge)
          noSCC hN_le_q2 hh_le_N hwidth hsafe_or (by omega) hshort
      have hNS : (N \ S).card ≤ r - d_use := by
        have := card_sdiff_add_card_eq_card hSN; omega
      have hcost_le : h + h * (d_use - (loss + 1)) +
          (if loss = 0 ∧ q < N.card then tk_triBudget q N.card
           else peelCap q N.card - peelCap q (N.card - h)) ≤ bill := by
        have hh_le : h ≤ d_use + d_dip + 2 * Δ := by dsimp only [h]; omega
        by_cases hcond : loss = 0 ∧ q < N.card
        · rw [ite_eq_left hcond]
          have hd1 : d_dip = 1 := by dsimp only [loss] at hcond; omega
          have htri : tk_triBudget q N.card ≤ q := by
            have h1 : tk_triBudget q N.card ≤ tk_triBudget q (q + 3 * Δ + 1) :=
              tk_triBudget_mono (by dsimp only [r] at hN_le_max; omega)
            have h2 : tk_triBudget q (q + 3 * Δ + 1) = (3 * Δ + 1) * (3 * Δ + 2) / 2 := by
              unfold tk_triBudget; rw [show q + 3 * Δ + 1 - q = 3 * Δ + 1 by omega]
            omega
          have hprod : h + h * (d_use - 1) = h * d_use := by
            have hd1' : d_use - 1 + 1 = d_use := by omega
            nlinarith only [hd1']
          have hmul : h * d_use ≤ (d_use + 2 * Δ + 1) * d_use := Nat.mul_le_mul_right d_use (by omega)
          have hexp : (d_use + 2 * Δ + 1) * d_use = d_use * d_use + (2 * Δ + 1) * d_use := by ring
          have hl1 : loss + 1 = 1 := by dsimp only [loss] at hcond; omega
          rw [hl1]; dsimp only [bill]; omega
        · rw [ite_eq_right hcond]
          have hpeel : peelCap q N.card ≤ q := by
            have h1 : peelCap q N.card ≤ peelCap q (2 * q) := peelCap_mono hN_le_2q
            rw [peelCap_le_of_le_two_q le_rfl] at h1; omega
          have hloss1 : loss + 1 = d_dip := by dsimp only [loss]; omega
          rw [hloss1]
          by_cases hdd_ge : d_use ≤ d_dip
          · rw [Nat.sub_eq_zero_of_le hdd_ge, Nat.mul_zero, add_zero]
            have hh_lt : h ≤ q := by dsimp only [h]; omega
            have hq_sq : q ≤ d_use * d_use := by nlinarith only [hd_br.2, hdu_ge]
            dsimp only [bill]; omega
          · by_cases hd1 : d_dip = 1
            · have hNgt : N.card ≤ q := by
                by_contra hgt; exact hcond ⟨by dsimp only [loss]; omega, by omega⟩
              have hh0 : h ≤ d_use := by dsimp only [h, r]; omega
              have h1 : h + h * (d_use - d_dip) = h * d_use := by
                rw [hd1]
                calc h + h * (d_use - 1) = h * (d_use - 1 + 1) := by ring
                  _ = h * d_use := by rw [show d_use - 1 + 1 = d_use by omega]
              have h2 : h * d_use ≤ d_use * d_use := Nat.mul_le_mul_right d_use hh0
              dsimp only [bill]; omega
            · have hd2 : 2 ≤ d_dip := by omega
              have hprod : h + h * (d_use - d_dip) = h * (d_use - d_dip + 1) := by ring
              have hmul : h * (d_use - d_dip + 1) ≤ (d_use + d_dip + 2 * Δ) * (d_use - d_dip + 1) :=
                Nat.mul_le_mul_right _ hh_le
              have hpoly : (d_use + d_dip + 2 * Δ) * (d_use - d_dip + 1) ≤ d_use * d_use + (2 * Δ + 1) * d_use := by
                zify [show d_dip ≤ d_use by omega]
                have h1 : (0 : ℤ) ≤ (d_use : ℤ) := Nat.cast_nonneg _
                have h2 : (2 : ℤ) ≤ (d_dip : ℤ) := by exact_mod_cast hd2
                have h3 : (0 : ℤ) ≤ (Δ : ℤ) := Nat.cast_nonneg _
                nlinarith only [h1, h2, h3]
              dsimp only [bill]; omega
      exact ⟨S, hSN, hUSpos, by omega, hNS⟩
  obtain ⟨S, hSN, hUSpos, hUScost, hNS_le⟩ := hex_S
  have hUSV : U ∪ S ⊆ V := union_subset hUV (hSN.trans hNV)
  obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
    exists_deficiency_completion_proj (d := d_use) (free.mono_set hUSV) hUSpos
  have hUc_le : Uc.card ≤ U.card + bill := by omega
  have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
  have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
  -- Step 3: Monotone nondecreasing `RelV` lower bound `H_lb(s)` (NO `m₁` division!)!
  have hlow_70 := tk_low_pLinC_70 (by omega) (by omega) hwedge free reg
  have hlow_rs : ∀ v ∈ V, ∀ s, s ≤ b₁ → (if s = 0 then 0 else s * (r - 1) + 1) ≤ (puncture D V v s).card := by
    intro v hv s hs
    have h1 := hlow_70 v hv s hs
    cases s with
    | zero => simp
    | succ s' =>
      unfold pLinC at h1
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h1 ⊢
      rw [Nat.mul_comm] at h1
      exact h1
  have hqZ : (304 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq304
  have hΔZ : (3 : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hΔ3
  have h50Z : 50 * (Δ : ℤ) ≤ (q : ℤ) := by exact_mod_cast h50Δ
  have hb1Z1 : 2 * (b₁ : ℤ) ≤ (q : ℤ) := by exact_mod_cast hb1_br.1
  have hb1Z2 : (q : ℤ) ≤ 2 * (b₁ : ℤ) + 1 := by exact_mod_cast hb1_br.2
  have hduZ1 : 4 * (d_use : ℤ) ≤ (q : ℤ) := by exact_mod_cast hd_br.1
  have hduZ2 : (q : ℤ) ≤ 4 * (d_use : ℤ) + 3 := by exact_mod_cast hd_br.2
  have hm0Z1 : 13 * (m₀ : ℤ) ≤ (q : ℤ) := by exact_mod_cast hm0_br.1
  have hm0Z2 : (q : ℤ) ≤ 13 * (m₀ : ℤ) + 12 := by exact_mod_cast hm0_br.2
  have hcZ1 : 9 * (c : ℤ) ≤ (q : ℤ) := by exact_mod_cast hc_br.1
  have hcZ2 : (q : ℤ) ≤ 9 * (c : ℤ) + 8 := by exact_mod_cast hc_br.2
  -- Feasibility of `dpIter_linear_step_general` at `m₀ = q / 13` (holds for ALL `q ≥ 304, 50 * Δ ≤ q`!):
  have hm0_feas : m₀ * (r - 1) + 1 + (d_use - 1) + (b₁ - (m₀ + 1)) * d_use + (d_use - 1) * d_use ≤ q * d_use := by
    dsimp only [r]
    zify [show 1 ≤ q + Δ by omega, show 1 ≤ d_use by omega, show m₀ + 1 ≤ b₁ by omega]
    nlinarith only [hduZ1, hduZ2, hm0Z1, hm0Z2, hb1Z1, hb1Z2, h50Z, hqZ, hΔZ]
  set H0N := b₁ * (d_use - 1) - bill
  set Hm0N := m₀ * (r - 1) + (b₁ - m₀) * (d_use - 1) - bill
  have hbill_le_H0 : bill ≤ b₁ * (d_use - 1) := by
    dsimp only [bill]
    zify [show 1 ≤ d_use by omega]
    nlinarith only [hduZ1, hduZ2, hb1Z1, hb1Z2, h50Z, hqZ, hΔZ]
  have hH0_lb : (q : ℤ) ^ 2 - 8 * (Δ : ℤ) * (q : ℤ) - 30 * (q : ℤ) - 9 ≤ 16 * (H0N : ℤ) := by
    dsimp only [H0N]
    rw [Nat.cast_sub hbill_le_H0, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d_use)]
    dsimp only [bill]; push_cast
    set r2 : ℤ := (q : ℤ) - 2 * (b₁ : ℤ)
    set r4 : ℤ := (q : ℤ) - 4 * (d_use : ℤ)
    have hr2 : 0 ≤ r2 ∧ r2 ≤ 1 := by dsimp only [r2]; omega
    have hr4 : 0 ≤ r4 ∧ r4 ≤ 3 := by dsimp only [r4]; omega
    have hid : 16 * (b₁ : ℤ) * (d_use : ℤ) - 16 * (d_use : ℤ) ^ 2 =
        (q : ℤ) ^ 2 - 2 * r2 * (q : ℤ) + r4 * (2 * r2 - r4) := by
      have h1 : 2 * (b₁ : ℤ) = (q : ℤ) - r2 := by dsimp only [r2]; ring
      have h2 : 4 * (d_use : ℤ) = (q : ℤ) - r4 := by dsimp only [r4]; ring
      nlinarith only [h1, h2]
    nlinarith only [hid, hr2.1, hr2.2, hr4.1, hr4.2, hb1Z1, hduZ1, hqZ, hΔZ]
  have hH0_ub : 16 * (H0N : ℤ) ≤ (q : ℤ) ^ 2 := by
    dsimp only [H0N]
    rw [Nat.cast_sub hbill_le_H0, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d_use)]
    dsimp only [bill]; push_cast
    nlinarith only [hduZ1, hduZ2, hb1Z1, hb1Z2, hqZ, hΔZ]
  let H_lb : ℕ → ℕ := fun s =>
    max (s * (r - 1)) (if s ≤ m₀ then s * (r - 1) + (b₁ - s) * (d_use - 1) - bill else Hm0N)
  have hH_mono : ∀ s, H_lb s ≤ H_lb (s + 1) := by
    intro s
    dsimp only [H_lb]
    refine max_le_max (Nat.mul_le_mul_right _ (by omega)) ?_
    by_cases hs0 : s < m₀
    · rw [ite_eq_left (by omega : s ≤ m₀), ite_eq_left (by omega : s + 1 ≤ m₀)]
      have h1 : (b₁ - s) * (d_use - 1) = (b₁ - (s + 1)) * (d_use - 1) + (d_use - 1) := by
        rw [← Nat.add_one_mul]; congr 1; omega
      have h2 : (s + 1) * (r - 1) = s * (r - 1) + (r - 1) := by ring
      omega
    · by_cases hseq : s = m₀
      · subst hseq; rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ m₀ + 1 ≤ m₀)]
      · rw [ite_eq_right (by omega : ¬ s ≤ m₀), ite_eq_right (by omega : ¬ s + 1 ≤ m₀)]
  have hH0_eq : H_lb 0 = H0N := by
    dsimp only [H_lb, H0N]; simp
  -- Pointwise `RelV D V b₁ z x` lower bound `H_lb (k - j)` for EVERY `z ∈ L j` (`1 ≤ j ≤ k`):
  have houtR_ge : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      H_lb (k - j) ≤ (U.filter (fun x => RelV D V b₁ z x)).card := by
    intro j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hzV : z ∈ V := hUV hzU
    have hez : eMap z ∈ Uc := heMem z (mem_union_left _ hzU)
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set s := k - j
    have hs_lt_b1 : s ≤ b₁ - 1 := by dsimp only [s]; omega
    have hpure : ∀ m ≤ s, (if m = 0 then 0 else m * (r - 1) + 1) ≤ (puncture F Uc (eMap z) m).card := by
      intro m hm
      have hsub : (puncture D V z m).image eMap ⊆ puncture F Uc (eMap z) m := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨l, hl, hwl⟩ := mem_biUnion.mp hw
        obtain ⟨hl1, hlm⟩ := mem_Icc.mp hl
        have hwkD := bfs_depth l w hwl
        have ⟨hw_in, hwk_in⟩ := tk_walk_in_layers (k := k) (fun i hi1 hik => stepL i hi1 (by omega))
          l j z w hj1 (by omega) hz_in hwkD
        have hwU : w ∈ U := by
          obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw_in
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hwa⟩
        have hwkUS : Walk D (U ∪ S) z w l :=
          (hwk_in (by omega)).mono fun u hu => by
            obtain ⟨a, ha, hua⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
              by have := (mem_Icc.mp ha).2; omega⟩, hua⟩)
        have hwkF := tk_lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
        have hball : eMap w ∈ ball F Uc (eMap z) m :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), l, hlm, hwkF⟩
        rw [ball_eq_insert_puncture hez m, mem_insert] at hball
        exact hball.resolve_left hne
      have hc := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc
      exact (hlow_rs z hzV m (by omega)).trans hc
    have hpure_rel : s * (r - 1) ≤ (U.filter (fun x => RelV D V b₁ z x)).card := by
      have hsub : puncture D V z s ⊆ U.filter (fun x => RelV D V b₁ z x) := by
        intro x hx
        obtain ⟨l, hl, hxl⟩ := mem_biUnion.mp hx
        obtain ⟨hl1, hls⟩ := mem_Icc.mp hl
        have hwkD := bfs_depth l x hxl
        have hx_in := (tk_walk_in_layers (k := k) (fun i hi1 hik => stepL i hi1 (by omega))
          l j z x hj1 (by omega) hz_in hwkD).1
        have hxU : x ∈ U := by
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx_in
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
        have hne : z ≠ x := fun h => root_not_mem_puncture (h ▸ hx)
        exact mem_filter.mpr ⟨hxU, hne, l, by omega, hwkD⟩
      have h1 := hlow_rs z hzV s (by omega)
      have h2 := card_le_card hsub
      by_cases hs0 : s = 0
      · rw [hs0]; simp
      · rw [ite_eq_right hs0] at h1; omega
    have hproj : (puncture F Uc (eMap z) b₁).card - bill ≤ (U.filter (fun x => RelV D V b₁ z x)).card := by
      let A := U.filter (fun x => RelV D V b₁ z x)
      have hsub_Uc : puncture F Uc (eMap z) b₁ ⊆ A.image eMap ∪ (Uc \ U.image eMap) := by
        intro w hw
        have hwUc : w ∈ Uc := puncture_sub hez hw
        by_cases hwU : w ∈ U.image eMap
        · obtain ⟨x, hxU, rfl⟩ := mem_image.mp hwU
          have hne : z ≠ x := fun h => root_not_mem_puncture (h ▸ hw)
          obtain ⟨l, hl, hwl⟩ := mem_biUnion.mp hw
          obtain ⟨hl1, hlb⟩ := mem_Icc.mp hl
          have hwkD := tk_proj_walk hpV hFarc (bfs_depth l (eMap x) hwl)
          rw [hpe z, hpe x] at hwkD
          exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxU, hne, l, hlb, hwkD⟩, rfl⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwUc, hwU⟩)
      have heU_sub : U.image eMap ⊆ Uc := fun w hw => by
        obtain ⟨x, hxU, rfl⟩ := mem_image.mp hw; exact heMem x (mem_union_left _ hxU)
      have hc_part := card_sdiff_add_card_eq_card heU_sub
      rw [card_image_of_injective _ heInj] at hc_part
      have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
      rw [card_image_of_injective _ heInj] at hc_sub
      dsimp only [A] at hc_sub
      omega
    have hdp_at : ∀ s0, s0 ≤ s → s0 ≤ m₀ →
        s0 * (r - 1) + (b₁ - s0) * (d_use - 1) ≤ (puncture F Uc (eMap z) b₁).card := by
      intro s0 hs0s hs0m0
      by_cases hs00 : s0 = 0
      · subst hs00
        have hstep0 : d_use ≤ (puncture F Uc (eMap z) 1).card := by
          have h1 := dpStep_sound_le_q hFfree hez hFdeg (by omega) (by omega) (j := 0) (by omega)
            (fun h => absurd h (by omega)) (Nat.zero_le _) le_rfl
          have hst0 : dpStep q d_use 0 0 false = d_use := by simp [dpStep]
          simpa [hst0] using h1
        have hiter := dpIter_sound_le_q hFfree hez hFdeg (by omega) (by omega) (b₁ - 1) 1 0 d_use
          (by omega) (fun _ => Nat.zero_le _) hstep0 (Nat.zero_le d_use)
        have hlin_dp := tk_dpIter_linear_step (q := q) (d := d_use) (step := d_use - 1)
          (by omega) (by omega) (b₁ - 1) 0 d_use (by omega) (by omega) (by
            right
            have h1 : m₀ * d_use ≤ m₀ * (r - 1) := Nat.mul_le_mul_left m₀ (by dsimp only [r]; omega)
            have h2 : (b₁ - (m₀ + 1)) * d_use + m₀ * d_use = (b₁ - 1) * d_use := by
              rw [← Nat.add_mul]; congr 1; omega
            have h3 : (b₁ - 1 - 1) * d_use ≤ (b₁ - 1) * d_use := Nat.mul_le_mul_right d_use (Nat.sub_le _ _)
            omega)
        have hsum_d : d_use + (b₁ - 1) * (d_use - 1) = b₁ * (d_use - 1) + 1 := by
          zify [show 1 ≤ b₁ by omega, show 1 ≤ d_use by omega]; ring
        rw [show 1 + (b₁ - 1) = b₁ by omega] at hiter
        have := hlin_dp.trans hiter
        simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_add]
        omega
      · have hMc : s0 * (r - 1) + 1 ≤ (puncture F Uc (eMap z) s0).card := by
          have := hpure s0 hs0s; rwa [ite_eq_right hs00] at this
        have hjump_s0 : s0 * (r - 1) + 1 + (d_use - 1) ≤ (puncture F Uc (eMap z) (s0 + 1)).card := by
          have hsub_j : (puncture D V z (s0 + 1) \ (N \ S)).image eMap ⊆
              puncture F Uc (eMap z) (s0 + 1) := by
            intro x hx
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
            obtain ⟨hwp, hwNS⟩ := mem_sdiff.mp hw
            obtain ⟨l, hl, hwl⟩ := mem_biUnion.mp hwp
            obtain ⟨hl1, hls⟩ := mem_Icc.mp hl
            have hwkD := bfs_depth l w hwl
            have hw_in := (tk_walk_in_layers (k := k) (fun i hi1 hik => stepL i hi1 (by omega))
              l j z w hj1 (by omega) hz_in hwkD).1
            have hwUS : w ∈ U ∪ S := by
              obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw_in
              by_cases hak : a ≤ k
              · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hwa⟩)
              · have haeq : a = t := by have := (mem_Icc.mp ha).2; omega
                have hwN : w ∈ N := by dsimp only [N]; exact haeq ▸ hwa
                by_cases hwS : w ∈ S
                · exact mem_union_right _ hwS
                · exact (hwNS (mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
            have hwkUS := tk_walk_into_US (k := k) (fun i hi1 hik => stepL i hi1 (by omega))
              hj1 (by omega) hz_in hwUS hwkD
            have hwkF := tk_lift_walk heMem hFarc_e hwkUS
            have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
            have hball : eMap w ∈ ball F Uc (eMap z) (s0 + 1) :=
              mem_ball.mpr ⟨heMem w hwUS, l, hls, hwkF⟩
            rw [ball_eq_insert_puncture hez (s0 + 1), mem_insert] at hball
            exact hball.resolve_left hne
          have h1 := hlow_rs z hzV (s0 + 1) (by omega)
          rw [ite_eq_right (by omega : s0 + 1 ≠ 0)] at h1
          have h2 := card_le_card_sdiff_add_card (s := puncture D V z (s0 + 1)) (t := N \ S)
          have h3 := card_le_card hsub_j
          rw [card_image_of_injective _ heInj] at h3
          have hmul : (s0 + 1) * (r - 1) = s0 * (r - 1) + (r - 1) := by ring
          omega
        have hiter := dpIter_sound_le_q hFfree hez hFdeg (by omega) (by omega) (b₁ - (s0 + 1)) (s0 + 1)
          (s0 * (r - 1) + 1) (s0 * (r - 1) + 1 + (d_use - 1)) (by omega)
          (fun _ => by simpa only [Nat.add_sub_cancel] using hMc) hjump_s0 (Nat.le_add_right _ _)
        have hlin_dp := tk_dpIter_linear_step (q := q) (d := d_use) (step := d_use - 1)
          (by omega) (by omega) (b₁ - (s0 + 1)) (s0 * (r - 1) + 1) (s0 * (r - 1) + 1 + (d_use - 1))
          le_rfl (by omega) (by
            rcases Nat.eq_zero_or_pos (b₁ - (s0 + 1)) with h0 | hpos
            · exact Or.inl h0
            · right
              have h1 : s0 * (r - 1) + (b₁ - (s0 + 1)) * d_use ≤ m₀ * (r - 1) + (b₁ - (m₀ + 1)) * d_use := by
                have hmd : (m₀ - s0) * d_use ≤ (m₀ - s0) * (r - 1) := Nat.mul_le_mul_left _ (by dsimp only [r]; omega)
                have ha1 : s0 * (r - 1) + (m₀ - s0) * (r - 1) = m₀ * (r - 1) := by
                  rw [← Nat.add_mul, Nat.add_sub_of_le hs0m0]
                have ha2 : (b₁ - (m₀ + 1)) * d_use + (m₀ - s0) * d_use = (b₁ - (s0 + 1)) * d_use := by
                  rw [← Nat.add_mul]; congr 1; omega
                omega
              have h2 : (b₁ - (s0 + 1) - 1) * d_use ≤ (b₁ - (s0 + 1)) * d_use :=
                Nat.mul_le_mul_right d_use (Nat.sub_le _ _)
              omega)
        rw [show s0 + 1 + (b₁ - (s0 + 1)) = b₁ by omega] at hiter
        have hmul_b : (d_use - 1) + (b₁ - (s0 + 1)) * (d_use - 1) = (b₁ - s0) * (d_use - 1) := by
          conv_rhs => rw [show b₁ - s0 = 1 + (b₁ - (s0 + 1)) by omega]
          rw [Nat.add_mul, one_mul]
        have := hlin_dp.trans hiter; omega
    dsimp only [H_lb]
    refine max_le hpure_rel ?_
    by_cases hs0 : s ≤ m₀
    · rw [ite_eq_left hs0]; have := hdp_at s le_rfl hs0; omega
    · rw [ite_eq_right hs0]; have := hdp_at m₀ (by omega) le_rfl; dsimp only [Hm0N]; omega
  -- Step 4: Symmetric `(b₁, b₁)` `RelV` double-counting (`2 * b₁ ≤ q` for BOTH parities!) + Abel summation!
  have hpt_pair : ∀ z ∈ U,
      (U.filter (fun y => RelV D V b₁ y z)).card + (U.filter (fun x => RelV D V b₁ z x)).card + 1 ≤ U.card := by
    intro z hzU
    let inB := U.filter (fun y => RelV D V b₁ y z)
    let outB := U.filter (fun x => RelV D V b₁ z x)
    have hdisj_io : Disjoint inB outB := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨h1ne, l1, hl1b, wk1⟩ := (mem_filter.mp h1).2
      obtain ⟨h2ne, l2, hl2b, wk2⟩ := (mem_filter.mp h2).2
      have hm1 : 1 ≤ l1 := by cases wk1 with | refl => exact (h1ne rfl).elim | step _ _ _ => omega
      have hm2 : 1 ≤ l2 := by cases wk2 with | refl => exact (h2ne rfl).elim | step _ _ _ => omega
      exact free w (l1 + l2) (by omega) (by omega) (wk1.append wk2)
    have hnotin1 : z ∉ inB := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outB := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inB ∪ outB) ⊆ U :=
      insert_subset hzU (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj_io] at hc
    dsimp only [inB, outB] at hc; omega
  have hsum_in_out : ∑ z ∈ U, (U.filter (fun y => RelV D V b₁ y z)).card =
      ∑ z ∈ U, (U.filter (fun x => RelV D V b₁ z x)).card := by
    simp_rw [card_filter]; exact sum_comm
  have hsum_upper : 2 * ∑ j ∈ Icc 1 k, (L j).card * H_lb (k - j) ≤ U.card * U.card := by
    have h1 : ∑ z ∈ U, ((U.filter (fun y => RelV D V b₁ y z)).card +
          (U.filter (fun x => RelV D V b₁ z x)).card + 1) ≤ ∑ _z ∈ U, U.card :=
      sum_le_sum fun z hz => hpt_pair z hz
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul,
      hsum_in_out] at h1
    have h2 : ∑ j ∈ Icc 1 k, (L j).card * H_lb (k - j) ≤
        ∑ z ∈ U, (U.filter (fun x => RelV D V b₁ z x)).card := by
      change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
      rw [sum_biUnion (hdisj_all k (by omega))]
      refine sum_le_sum fun j hj => ?_
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun z hz => houtR_ge j hj z hz
    omega
  let Upref : ℕ → ℤ := fun s => (((Icc 1 s).biUnion L).card : ℤ)
  have hUpref0 : Upref 0 = 0 := by simp [Upref]
  have hUpref_diff : ∀ j ∈ Icc 1 k, ((L j).card : ℤ) = Upref j - Upref (j - 1) := fun j hj => by
    have hj1 := (mem_Icc.mp hj).1; have hjk := (mem_Icc.mp hj).2
    have h1 : ((Icc 1 j).biUnion L).card = ((Icc 1 (j - 1)).biUnion L).card + (L j).card := by
      rw [card_biUnion (hdisj_all j (by omega)), card_biUnion (hdisj_all (j - 1) (by omega))]
      have : Icc 1 j = insert j (Icc 1 (j - 1)) := by ext a; simp only [mem_Icc, mem_insert]; omega
      rw [this, sum_insert (by simp only [mem_Icc]; omega)]; omega
    dsimp only [Upref]; omega
  have habel_Z : 2 * (Upref k * (H0N : ℤ) +
      ∑ s ∈ Icc 1 (k - 1), Upref s * ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ))) ≤
      Upref k * Upref k := by
    have hcast : ((2 * ∑ j ∈ Icc 1 k, (L j).card * H_lb (k - j) : ℕ) : ℤ) ≤ ((U.card * U.card : ℕ) : ℤ) := by
      exact_mod_cast hsum_upper
    push_cast at hcast
    have hrew : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * (H_lb (k - j) : ℤ) =
        ∑ j ∈ Icc 1 k, (Upref j - Upref (j - 1)) * (H_lb (k - j) : ℤ) :=
      sum_congr rfl fun j hj => by rw [hUpref_diff j hj]
    rw [hrew, tk_abel_antitone_Icc Upref (fun s => (H_lb s : ℤ)) hUpref0 k hk1, hH0_eq] at hcast
    exact hcast
  have hUpref_lb : ∀ s ∈ Icc 1 k, (s : ℤ) * ((r : ℤ) - 1) - (Δ : ℤ) ≤ Upref s := by
    intro s hs
    have hs1 := (mem_Icc.mp hs).1; have hsk := (mem_Icc.mp hs).2
    have hfl := hfloor s hs1 (by omega)
    have hfc := layerFanDeltaCount_le_pred D V q Δ L s
    have hflZ : (((r * s - shift - layerFanDeltaCount D V q Δ L s : ℕ) : ℤ)) ≤ Upref s := by
      dsimp only [Upref, r]; exact_mod_cast hfl
    have hsub1 : shift + layerFanDeltaCount D V q Δ L s ≤ r * s := by
      have h1 : r * s = q * s + Δ * s := by dsimp only [r]; ring
      have h2 : Δ ≤ Δ * s := Nat.le_mul_of_pos_right Δ hs1
      have h3 : s ≤ q * s := Nat.le_mul_of_pos_left s (by omega)
      omega
    have hZ : (s : ℤ) * ((r : ℤ) - 1) - (Δ : ℤ) ≤ ((r * s - shift - layerFanDeltaCount D V q Δ L s : ℕ) : ℤ) := by
      have hsub2 : layerFanDeltaCount D V q Δ L s ≤ r * s - shift := by omega
      rw [Nat.cast_sub hsub2, Nat.cast_sub (by omega : shift ≤ r * s), Nat.cast_mul]
      have hshZ : (shift : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hshift
      have hfcZ : (layerFanDeltaCount D V q Δ L s : ℤ) ≤ (s : ℤ) - 1 := by
        have : layerFanDeltaCount D V q Δ L s + 1 ≤ s := by omega
        have : ((layerFanDeltaCount D V q Δ L s + 1 : ℕ) : ℤ) ≤ (s : ℤ) := by exact_mod_cast this
        push_cast at this; linarith only [this]
      linarith only [hshZ, hfcZ]
    exact hZ.trans hflZ
  have hUk_pos : (0 : ℤ) < Upref k := by
    have : 0 < U.card := card_pos.mpr hU_ne; dsimp only [Upref, U]; exact_mod_cast this
  set Umax : ℤ := (k : ℤ) * ((r : ℤ) + 2) + 4 * (Δ : ℤ) + 10
  have hUk_le : Upref k ≤ Umax := by
    have h1 : ((U.card : ℕ) : ℤ) ≤ ((k * (r + 2) + 4 * Δ + 10 : ℕ) : ℤ) := by exact_mod_cast hU_le_simple
    push_cast at h1; exact h1
  have hdiff_nn : ∀ s ∈ Icc 1 (k - 1), 0 ≤ (H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ) := fun s hs => by
    have h1 := hH_mono (k - s - 1)
    rw [show k - s - 1 + 1 = k - s by have := (mem_Icc.mp hs).2; omega] at h1
    exact sub_nonneg.mpr (by exact_mod_cast h1)
  -- Helper: `H_lb j - H0N` lower bounds for `j ≤ m₀`, `m₀ < j ≤ c`, and `j > c`!
  have hH_ge_m0 : ∀ j, j ≤ m₀ → (j : ℤ) * ((r : ℤ) - (d_use : ℤ)) ≤ (H_lb j : ℤ) - (H0N : ℤ) := by
    intro j hj
    have h1 : j * (r - 1) + (b₁ - j) * (d_use - 1) - bill ≤ H_lb j := by
      dsimp only [H_lb]; rw [ite_eq_left hj]; exact le_max_right _ _
    have h2 : H0N + j * (r - d_use) = j * (r - 1) + (b₁ - j) * (d_use - 1) - bill := by
      dsimp only [H0N]
      have hstep : j * (r - d_use) + b₁ * (d_use - 1) = j * (r - 1) + (b₁ - j) * (d_use - 1) := by
        zify [show d_use ≤ r by dsimp only [r]; omega, show 1 ≤ d_use by omega,
              show 1 ≤ r by dsimp only [r]; omega, show j ≤ b₁ by omega]; ring
      omega
    have h3 : (H0N : ℤ) + (j : ℤ) * ((r : ℤ) - (d_use : ℤ)) ≤ (H_lb j : ℤ) := by
      have hN : H0N + j * (r - d_use) ≤ H_lb j := h2 ▸ h1
      have hcast : ((H0N + j * (r - d_use) : ℕ) : ℤ) ≤ (H_lb j : ℤ) := by exact_mod_cast hN
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by dsimp only [r]; omega : d_use ≤ r)] at hcast
      exact hcast
    linarith only [h3]
  have hH_ge_mid : ∀ j, m₀ ≤ j → (m₀ : ℤ) * ((r : ℤ) - (d_use : ℤ)) ≤ (H_lb j : ℤ) - (H0N : ℤ) := by
    intro j hj
    have hmono_j : H_lb m₀ ≤ H_lb j := by
      obtain ⟨d, rfl⟩ : ∃ d, j = m₀ + d := ⟨j - m₀, by omega⟩
      clear hj
      induction d with
      | zero => exact le_rfl
      | succ d ih => exact ih.trans (hH_mono (m₀ + d))
    have h1 := hH_ge_m0 m₀ le_rfl
    have h2 : (H_lb m₀ : ℤ) ≤ (H_lb j : ℤ) := by exact_mod_cast hmono_j
    linarith only [h1, h2]
  have hH_ge_pure : ∀ (j : ℕ), (j : ℤ) * ((r : ℤ) - 1) ≤ (H_lb j : ℤ) := fun j => by
    have h1 : j * (r - 1) ≤ H_lb j := le_max_left _ _
    have h2 : ((j * (r - 1) : ℕ) : ℤ) ≤ (H_lb j : ℤ) := by exact_mod_cast h1
    rwa [Nat.cast_mul, Nat.cast_sub (by dsimp only [r]; omega : 1 ≤ r), Nat.cast_one] at h2
  -- Exact linear Abel collapse:
  have habel_col : 2 * (Upref k * (H0N : ℤ) +
      ((r : ℤ) - 1) * ∑ j ∈ Icc 1 (k - 1), ((H_lb j : ℤ) - (H0N : ℤ)) -
      (Δ : ℤ) * ((H_lb (k - 1) : ℤ) - (H0N : ℤ))) ≤ Upref k * Upref k := by
    have hstep : ∑ s ∈ Icc 1 (k - 1), ((s : ℤ) * ((r : ℤ) - 1) - (Δ : ℤ)) *
          ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ)) ≤
        ∑ s ∈ Icc 1 (k - 1), Upref s * ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ)) :=
      sum_le_sum fun s hs => mul_le_mul_of_nonneg_right
        (hUpref_lb s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, by have := (mem_Icc.mp hs).2; omega⟩))
        (hdiff_nn s hs)
    have hexp : ∑ s ∈ Icc 1 (k - 1), ((s : ℤ) * ((r : ℤ) - 1) - (Δ : ℤ)) *
          ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ)) =
        ((r : ℤ) - 1) * ∑ s ∈ Icc 1 (k - 1), (s : ℤ) * ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ)) -
        (Δ : ℤ) * ∑ s ∈ Icc 1 (k - 1), ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ)) := by
      have h1 : ∀ s ∈ Icc 1 (k - 1), ((s : ℤ) * ((r : ℤ) - 1) - (Δ : ℤ)) *
            ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ)) =
          ((r : ℤ) - 1) * ((s : ℤ) * ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ))) -
          (Δ : ℤ) * ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ)) := fun _ _ => by ring
      rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← mul_sum]
    rw [hexp, tk_abel_linear_Icc (fun j => (H_lb j : ℤ)) k hk1,
        tk_abel_const_Icc (fun j => (H_lb j : ℤ)) k hk1, hH0_eq] at hstep
    linarith only [habel_Z, hstep]
  -- Step 5: Three clean ranges of `k` (`k ≤ m₀ + 1`, `m₀ + 2 ≤ k ≤ c + 1`, `c + 2 ≤ k ≤ b₁`)!
  by_cases hkA : k ≤ m₀ + 1
  · -- Range A (`k ≤ m₀ + 1`): `Umax < 2 * H0N` alone kills!
    have hsum_nn : 0 ≤ ∑ s ∈ Icc 1 (k - 1), Upref s * ((H_lb (k - s) : ℤ) - (H_lb (k - s - 1) : ℤ)) :=
      sum_nonneg fun s hs => mul_nonneg (Nat.cast_nonneg _) (hdiff_nn s hs)
    have h2H_gt : Umax < 2 * (H0N : ℤ) := by
      have hkAZ : (k : ℤ) ≤ (m₀ : ℤ) + 1 := by exact_mod_cast hkA
      have hU_le : 13 * Umax ≤ ((q : ℤ) + 13) * ((q : ℤ) + (Δ : ℤ) + 2) + 52 * (Δ : ℤ) + 130 := by
        dsimp only [Umax, r]; push_cast
        have h1 : 13 * (k : ℤ) ≤ (q : ℤ) + 13 := by linarith only [hkAZ, hm0Z1]
        have hr2 : (0 : ℤ) ≤ (q : ℤ) + (Δ : ℤ) + 2 := by linarith only [hqZ, hΔZ]
        nlinarith only [h1, hr2]
      have hpoly : 8 * (((q : ℤ) + 13) * ((q : ℤ) + (Δ : ℤ) + 2) + 52 * (Δ : ℤ) + 130) <
          13 * ((q : ℤ) ^ 2 - 8 * (Δ : ℤ) * (q : ℤ) - 30 * (q : ℤ) - 9) := by
        nlinarith only [hqZ, hΔZ, h50Z]
      nlinarith only [hH0_lb, hU_le, hpoly]
    nlinarith only [habel_Z, hsum_nn, hUk_pos, hUk_le, h2H_gt]
  · by_cases hkB : k ≤ c + 1
    · -- Range B (`m₀ + 2 ≤ k ≤ c + 1`): keep `j ∈ Icc 1 m₀`!
      have hHkm1_le : (H_lb (k - 1) : ℤ) - (H0N : ℤ) ≤ (k : ℤ) * ((r : ℤ) - 1) := by
        dsimp only [H_lb]
        rcases max_choice ((k - 1) * (r - 1))
            (if k - 1 ≤ m₀ then (k - 1) * (r - 1) + (b₁ - (k - 1)) * (d_use - 1) - bill else Hm0N) with h | h
        · rw [h]
          have h1 : (((k - 1) * (r - 1) : ℕ) : ℤ) ≤ (k : ℤ) * ((r : ℤ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub (by dsimp only [r]; omega : 1 ≤ r)]
            dsimp only [r]; push_cast; nlinarith only [hqZ, hΔZ]
          have h0 : (0 : ℤ) ≤ (H0N : ℤ) := Nat.cast_nonneg _
          linarith only [h1, h0]
        · rw [h, ite_eq_right (by omega : ¬ k - 1 ≤ m₀)]
          have h1 : Hm0N = H0N + m₀ * (r - d_use) := by
            dsimp only [Hm0N, H0N]
            have hs : m₀ * (r - d_use) + b₁ * (d_use - 1) = m₀ * (r - 1) + (b₁ - m₀) * (d_use - 1) := by
              zify [show d_use ≤ r by dsimp only [r]; omega, show 1 ≤ d_use by omega,
                    show 1 ≤ r by dsimp only [r]; omega, show m₀ ≤ b₁ by omega]; ring
            omega
          have h2 : (Hm0N : ℤ) - (H0N : ℤ) = (m₀ : ℤ) * ((r : ℤ) - (d_use : ℤ)) := by
            rw [h1, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by dsimp only [r]; omega : d_use ≤ r)]; ring
          rw [h2]
          have hkm : (m₀ : ℤ) ≤ (k : ℤ) := by exact_mod_cast (show m₀ ≤ k by omega)
          have hrd : (r : ℤ) - (d_use : ℤ) ≤ (r : ℤ) - 1 := by omega
          have hm0_nn : (0 : ℤ) ≤ (m₀ : ℤ) := Nat.cast_nonneg _
          have hr1_nn : (0 : ℤ) ≤ (r : ℤ) - 1 := by dsimp only [r]; omega
          nlinarith only [hkm, hrd, hm0_nn, hr1_nn]
      have hsum_B : ((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * ((m₀ : ℤ) + 1) ≤
          2 * ∑ j ∈ Icc 1 (k - 1), ((H_lb j : ℤ) - (H0N : ℤ)) := by
        have hsub : Icc 1 m₀ ⊆ Icc 1 (k - 1) := Icc_subset_Icc_right (by omega)
        have h1 : ∑ j ∈ Icc 1 m₀, ((H_lb j : ℤ) - (H0N : ℤ)) ≤
            ∑ j ∈ Icc 1 (k - 1), ((H_lb j : ℤ) - (H0N : ℤ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
            have h0 : H_lb 0 ≤ H_lb j := by
              have hgen : ∀ n, H_lb 0 ≤ H_lb n := fun n => by
                induction n with
                | zero => exact le_rfl
                | succ n ih => exact ih.trans (hH_mono n)
              exact hgen j
            rw [hH0_eq] at h0; exact sub_nonneg.mpr (by exact_mod_cast h0)
        have h2 : ∑ j ∈ Icc 1 m₀, (j : ℤ) * ((r : ℤ) - (d_use : ℤ)) ≤
            ∑ j ∈ Icc 1 m₀, ((H_lb j : ℤ) - (H0N : ℤ)) :=
          sum_le_sum fun j hj => hH_ge_m0 j (mem_Icc.mp hj).2
        have htri : 2 * ∑ j ∈ Icc 1 m₀, (j : ℤ) = (m₀ : ℤ) * ((m₀ : ℤ) + 1) := by
          have hid : ∀ n : ℕ, 2 * ∑ j ∈ Icc 1 n, (j : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := fun n => by
            induction n with
            | zero => simp
            | succ m ih => rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; push_cast; ring
          exact hid m₀
        rw [← sum_mul] at h2
        have hr_nn : (0 : ℤ) ≤ (r : ℤ) - (d_use : ℤ) := by dsimp only [r]; omega
        nlinarith only [h1, h2, htri, hr_nn]
      set CB : ℤ := ((r : ℤ) - 1) * (((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * ((m₀ : ℤ) + 1) -
          2 * (Δ : ℤ) * (k : ℤ))
      have hCB_pos : 0 < CB := by
        have h1 : 13 * (m₀ : ℤ) ≥ (q : ℤ) - 12 := by linarith only [hm0Z2]
        have h2 : 4 * ((r : ℤ) - (d_use : ℤ)) ≥ 3 * (q : ℤ) + 4 * (Δ : ℤ) := by
          dsimp only [r]; push_cast; linarith only [hduZ1]
        have h3 : 9 * (k : ℤ) ≤ (q : ℤ) + 9 := by
          have : (k : ℤ) ≤ (c : ℤ) + 1 := by exact_mod_cast hkB
          linarith only [this, hcZ1]
        have hinner : 0 < ((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * ((m₀ : ℤ) + 1) - 2 * (Δ : ℤ) * (k : ℤ) := by
          have hnn1 : 0 ≤ (q : ℤ) - 12 := by linarith only [hqZ]
          have hnn2 : 0 ≤ 3 * (q : ℤ) + 4 * (Δ : ℤ) := by linarith only [hqZ, hΔZ]
          have hm : ((q : ℤ) - 12) * ((q : ℤ) + 1) ≤ 169 * ((m₀ : ℤ) * ((m₀ : ℤ) + 1)) := by
            have : (q : ℤ) + 1 ≤ 13 * ((m₀ : ℤ) + 1) := by linarith only [hm0Z2]
            nlinarith only [h1, this, hnn1]
          have hprod : (3 * (q : ℤ) + 4 * (Δ : ℤ)) * ((q : ℤ) - 12) * ((q : ℤ) + 1) ≤
              4 * 169 * (((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * ((m₀ : ℤ) + 1)) := by
            have h := mul_le_mul h2 hm (mul_nonneg hnn1 (by linarith only [hqZ])) (by linarith only [h2, hnn2])
            linarith only [h]
          have hA_nn : 0 ≤ ((q : ℤ) - 12) * ((q : ℤ) + 1) := by nlinarith only [hqZ]
          have hcube : 304 * (((q : ℤ) - 12) * ((q : ℤ) + 1)) ≤
              (3 * (q : ℤ) + 4 * (Δ : ℤ)) * ((q : ℤ) - 12) * ((q : ℤ) + 1) := by
            nlinarith only [hA_nn, hqZ, hΔZ]
          have hΔk : 9 * (Δ : ℤ) * (k : ℤ) ≤ (Δ : ℤ) * ((q : ℤ) + 9) := by
            nlinarith only [h3, hΔZ]
          nlinarith only [hprod, hcube, hΔk, hqZ, hΔZ, h50Z]
        exact mul_pos (by dsimp only [r]; omega) hinner
      have hB_le : 2 * Upref k * (H0N : ℤ) + CB ≤ Upref k * Upref k := by
        have hr1_nn : (0 : ℤ) ≤ (r : ℤ) - 1 := by dsimp only [r]; omega
        have h1 := mul_le_mul_of_nonneg_left hsum_B hr1_nn
        have h2 := mul_le_mul_of_nonneg_left hHkm1_le (by exact_mod_cast (Nat.zero_le Δ) : (0 : ℤ) ≤ (Δ : ℤ))
        dsimp only [CB]; linarith only [habel_col, h1, h2]
      by_cases hU2H : Upref k ≤ 2 * (H0N : ℤ)
      · nlinarith only [hB_le, hU2H, hUk_pos, hCB_pos]
      · -- `2 * H0N < Upref k ≤ Umax` ⇒ `Upref k * (2 * H0N - Upref k) ≥ Umax * (2 * H0N - Umax)`!
        set Uc1 : ℤ := ((c : ℤ) + 1) * ((r : ℤ) + 2) + 4 * (Δ : ℤ) + 10
        have hUmax_le : Umax ≤ Uc1 := by
          have hkBZ : (k : ℤ) ≤ (c : ℤ) + 1 := by exact_mod_cast hkB
          have hr2 : (0 : ℤ) ≤ (r : ℤ) + 2 := by dsimp only [r]; omega
          dsimp only [Umax, Uc1]; nlinarith only [hkBZ, hr2]
        have hdec : Uc1 * (2 * (H0N : ℤ) - Uc1) ≤ Upref k * (2 * (H0N : ℤ) - Upref k) := by
          have h1 : Upref k ≤ Uc1 := hUk_le.trans hUmax_le
          nlinarith only [hU2H, h1]
        have hB_final : 0 < Uc1 * (2 * (H0N : ℤ) - Uc1) + CB := by
          -- Bound `Uc1 ≤ ((q + 9)/9) * (r + 2) + 4Δ + 10` (`9 * Uc1 ≤ (q + 9)*(r + 2) + 36Δ + 90`)!
          set U9 : ℤ := ((q : ℤ) + 9) * ((r : ℤ) + 2) + 36 * (Δ : ℤ) + 90
          have hUc1_le9 : 9 * Uc1 ≤ U9 := by
            have hr2 : (0 : ℤ) ≤ (r : ℤ) + 2 := by dsimp only [r]; omega
            dsimp only [Uc1, U9]; nlinarith only [hcZ1, hr2]
          have hU9_gt : 18 * (H0N : ℤ) < 9 * Uc1 := by
            have : Upref k ≤ Uc1 := hUk_le.trans hUmax_le
            linarith only [hU2H, this]
          have hdec9 : U9 * (18 * (H0N : ℤ) - U9) ≤ 81 * (Uc1 * (2 * (H0N : ℤ) - Uc1)) := by
            have hid : 81 * (Uc1 * (2 * (H0N : ℤ) - Uc1)) = (9 * Uc1) * (18 * (H0N : ℤ) - 9 * Uc1) := by ring
            rw [hid]; nlinarith only [hU9_gt, hUc1_le9]
          have hU9_nn : 0 ≤ U9 := by dsimp only [U9, r]; push_cast; nlinarith only [hqZ, hΔZ]
          have hH0_9 : U9 * (9 * ((q : ℤ) ^ 2 - 8 * (Δ : ℤ) * (q : ℤ) - 30 * (q : ℤ) - 9) - 8 * U9) ≤
              8 * (U9 * (18 * (H0N : ℤ) - U9)) := by
            have := mul_le_mul_of_nonneg_left hH0_lb hU9_nn
            nlinarith only [this]
          -- Lower-bound `CB`: `4 * 169 * 9 * CB ≥ 9 * (r-1) * ((3q+4Δ)*(q-12)*(q+1)) - 2 * 4 * 169 * Δ * (q+9) * (r-1)`!
          have hCB_lb : ((r : ℤ) - 1) * (9 * (3 * (q : ℤ) + 4 * (Δ : ℤ)) * ((q : ℤ) - 12) * ((q : ℤ) + 1) -
              1352 * (Δ : ℤ) * ((q : ℤ) + 9)) ≤ 6084 * CB := by
            have h1 : 13 * (m₀ : ℤ) ≥ (q : ℤ) - 12 := by linarith only [hm0Z2]
            have h2 : 4 * ((r : ℤ) - (d_use : ℤ)) ≥ 3 * (q : ℤ) + 4 * (Δ : ℤ) := by
              dsimp only [r]; push_cast; linarith only [hduZ1]
            have h3 : 9 * (k : ℤ) ≤ (q : ℤ) + 9 := by
              have : (k : ℤ) ≤ (c : ℤ) + 1 := by exact_mod_cast hkB
              linarith only [this, hcZ1]
            have hm : ((q : ℤ) - 12) * ((q : ℤ) + 1) ≤ 169 * ((m₀ : ℤ) * ((m₀ : ℤ) + 1)) := by
              have : (q : ℤ) + 1 ≤ 13 * ((m₀ : ℤ) + 1) := by linarith only [hm0Z2]
              nlinarith only [h1, this, hqZ]
            have hprod : (3 * (q : ℤ) + 4 * (Δ : ℤ)) * ((q : ℤ) - 12) * ((q : ℤ) + 1) ≤
                676 * (((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * ((m₀ : ℤ) + 1)) := by
              have h := mul_le_mul h2 hm (mul_nonneg (by linarith only [hqZ]) (by linarith only [hqZ])) (by linarith only [h2, hqZ, hΔZ])
              linarith only [h]
            have hsub_in : 9 * (3 * (q : ℤ) + 4 * (Δ : ℤ)) * ((q : ℤ) - 12) * ((q : ℤ) + 1) -
                1352 * (Δ : ℤ) * ((q : ℤ) + 9) ≤
                6084 * (((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * ((m₀ : ℤ) + 1) - 2 * (Δ : ℤ) * (k : ℤ)) := by
              have : 1352 * (Δ : ℤ) * (9 * (k : ℤ)) ≤ 1352 * (Δ : ℤ) * ((q : ℤ) + 9) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
              linarith only [hprod, this]
            have hr1_nn : (0 : ℤ) ≤ (r : ℤ) - 1 := by dsimp only [r]; omega
            have := mul_le_mul_of_nonneg_left hsub_in hr1_nn
            dsimp only [CB]; linarith only [this]
          -- Combine `109512 * (Uc1 * (2 * H0N - Uc1) + CB)`: exact SymPy poly (`+655 * q^4`)!
          have hpolyB : 0 < 169 * (U9 * (9 * ((q : ℤ) ^ 2 - 8 * (Δ : ℤ) * (q : ℤ) - 30 * (q : ℤ) - 9) - 8 * U9)) +
              18 * (((r : ℤ) - 1) * (9 * (3 * (q : ℤ) + 4 * (Δ : ℤ)) * ((q : ℤ) - 12) * ((q : ℤ) + 1) -
                1352 * (Δ : ℤ) * ((q : ℤ) + 9))) := by
            have hid : 169 * (U9 * (9 * ((q : ℤ) ^ 2 - 8 * (Δ : ℤ) * (q : ℤ) - 30 * (q : ℤ) - 9) - 8 * U9)) +
                18 * (((r : ℤ) - 1) * (9 * (3 * (q : ℤ) + 4 * (Δ : ℤ)) * ((q : ℤ) - 12) * ((q : ℤ) + 1) -
                  1352 * (Δ : ℤ) * ((q : ℤ) + 9))) =
                655 * (q : ℤ) ^ 4 - 64475 * (q : ℤ) ^ 3 - 12217 * (Δ : ℤ) * (q : ℤ) ^ 3 -
                807461 * (q : ℤ) ^ 2 - 299915 * (Δ : ℤ) * (q : ℤ) ^ 2 - 12872 * (Δ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
                8285139 * (q : ℤ) - 5212863 * (Δ : ℤ) * (q : ℤ) - 700704 * (Δ : ℤ) ^ 2 * (q : ℤ) -
                17248140 - 13530645 * (Δ : ℤ) - 2964600 * (Δ : ℤ) ^ 2 := by
              dsimp only [U9, r]; push_cast; ring
            rw [hid]
            exact dipKill_poly4_pos hcases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num)
          linarith only [hdec9, hH0_9, hCB_lb, hpolyB]
        linarith only [hB_le, hdec, hB_final]
    · -- Range C (`c + 2 ≤ k ≤ b₁`): fixed-cutoff Abel collapse + exact 4-corner concave certificate!
      have hkc2 : c + 2 ≤ k := by omega
      -- `Upref k ≥ H0N`, so `Upref k * (2 * H0N - Upref k) ≥ Umax * (2 * H0N - Umax)`!
      have hUk_ge_H0 : (H0N : ℤ) ≤ Upref k := by
        have h1 := hUpref_lb k (mem_Icc.mpr ⟨hk1, le_rfl⟩)
        have hkcZ : (c : ℤ) + 2 ≤ (k : ℤ) := by exact_mod_cast hkc2
        dsimp only [r] at h1
        push_cast at h1
        nlinarith only [h1, hkcZ, hcZ2, hH0_ub, hqZ, hΔZ]
      have hdec_U : 2 * Umax * (H0N : ℤ) - Umax ^ 2 ≤ 2 * Upref k * (H0N : ℤ) - Upref k * Upref k := by
        nlinarith only [hUk_ge_H0, hUk_le]
      -- Bound `H_lb (k - 1) - H0N ≤ k * (r - 1)`:
      have hHkm1_le : (H_lb (k - 1) : ℤ) - (H0N : ℤ) ≤ (k : ℤ) * ((r : ℤ) - 1) := by
        dsimp only [H_lb]
        rcases max_choice ((k - 1) * (r - 1))
            (if k - 1 ≤ m₀ then (k - 1) * (r - 1) + (b₁ - (k - 1)) * (d_use - 1) - bill else Hm0N) with h | h
        · rw [h]
          have h1 : (((k - 1) * (r - 1) : ℕ) : ℤ) ≤ (k : ℤ) * ((r : ℤ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub (by dsimp only [r]; omega : 1 ≤ r)]
            dsimp only [r]; push_cast; nlinarith only [hqZ, hΔZ]
          have h0 : (0 : ℤ) ≤ (H0N : ℤ) := Nat.cast_nonneg _
          linarith only [h1, h0]
        · rw [h, ite_eq_right (by omega : ¬ k - 1 ≤ m₀)]
          have h1 : Hm0N = H0N + m₀ * (r - d_use) := by
            dsimp only [Hm0N, H0N]
            have hs : m₀ * (r - d_use) + b₁ * (d_use - 1) = m₀ * (r - 1) + (b₁ - m₀) * (d_use - 1) := by
              zify [show d_use ≤ r by dsimp only [r]; omega, show 1 ≤ d_use by omega,
                    show 1 ≤ r by dsimp only [r]; omega, show m₀ ≤ b₁ by omega]; ring
            omega
          have h2 : (Hm0N : ℤ) - (H0N : ℤ) = (m₀ : ℤ) * ((r : ℤ) - (d_use : ℤ)) := by
            rw [h1, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by dsimp only [r]; omega : d_use ≤ r)]; ring
          rw [h2]
          have hkm : (m₀ : ℤ) ≤ (k : ℤ) := by exact_mod_cast (show m₀ ≤ k by omega)
          have hrd : (r : ℤ) - (d_use : ℤ) ≤ (r : ℤ) - 1 := by omega
          have hm0_nn : (0 : ℤ) ≤ (m₀ : ℤ) := Nat.cast_nonneg _
          have hr1_nn : (0 : ℤ) ≤ (r : ℤ) - 1 := by dsimp only [r]; omega
          nlinarith only [hkm, hrd, hm0_nn, hr1_nn]
      -- Split `∑ j ∈ Icc 1 (k - 1), (H_lb j - H0N)` into `Icc 1 m₀ ⊔ Icc (m₀ + 1) c ⊔ Icc (c + 1) (k - 1)`!
      have hsum_C : ((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * (2 * (c : ℤ) - (m₀ : ℤ) + 1) +
          ((r : ℤ) - 1) * ((k : ℤ) * ((k : ℤ) - 1) - (c : ℤ) * ((c : ℤ) + 1)) -
          2 * ((k : ℤ) - 1 - (c : ℤ)) * (H0N : ℤ) ≤
          2 * ∑ j ∈ Icc 1 (k - 1), ((H_lb j : ℤ) - (H0N : ℤ)) := by
        have hpart : Icc 1 (k - 1) = (Icc 1 m₀ ∪ Icc (m₀ + 1) c) ∪ Icc (c + 1) (k - 1) := by
          ext j; simp only [mem_union, mem_Icc]; omega
        have hdj1 : Disjoint (Icc 1 m₀) (Icc (m₀ + 1) c) :=
          disjoint_left.mpr fun j h1 h2 => by have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
        have hdj2 : Disjoint (Icc 1 m₀ ∪ Icc (m₀ + 1) c) (Icc (c + 1) (k - 1)) :=
          disjoint_left.mpr fun j h1 h2 => by
            rcases mem_union.mp h1 with h | h
            · have := (mem_Icc.mp h).2; have := (mem_Icc.mp h2).1; omega
            · have := (mem_Icc.mp h).2; have := (mem_Icc.mp h2).1; omega
        rw [hpart, sum_union hdj2, sum_union hdj1]
        have htri : ∀ n : ℕ, 2 * ∑ j ∈ Icc 1 n, (j : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := fun n => by
          induction n with
          | zero => simp
          | succ m ih => rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; push_cast; ring
        have hs1 : ((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * ((m₀ : ℤ) + 1) ≤
            2 * ∑ j ∈ Icc 1 m₀, ((H_lb j : ℤ) - (H0N : ℤ)) := by
          have h1 : ∑ j ∈ Icc 1 m₀, (j : ℤ) * ((r : ℤ) - (d_use : ℤ)) ≤
              ∑ j ∈ Icc 1 m₀, ((H_lb j : ℤ) - (H0N : ℤ)) :=
            sum_le_sum fun j hj => hH_ge_m0 j (mem_Icc.mp hj).2
          rw [← sum_mul] at h1
          have hr_nn : (0 : ℤ) ≤ (r : ℤ) - (d_use : ℤ) := by dsimp only [r]; omega
          nlinarith only [h1, htri m₀, hr_nn]
        have hs2 : 2 * ((c : ℤ) - (m₀ : ℤ)) * ((m₀ : ℤ) * ((r : ℤ) - (d_use : ℤ))) ≤
            2 * ∑ j ∈ Icc (m₀ + 1) c, ((H_lb j : ℤ) - (H0N : ℤ)) := by
          have h1 : ∑ _j ∈ Icc (m₀ + 1) c, (m₀ : ℤ) * ((r : ℤ) - (d_use : ℤ)) ≤
              ∑ j ∈ Icc (m₀ + 1) c, ((H_lb j : ℤ) - (H0N : ℤ)) :=
            sum_le_sum fun j hj => hH_ge_mid j (by have := (mem_Icc.mp hj).1; omega)
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show c + 1 - (m₀ + 1) = c - m₀ by omega,
              Nat.cast_sub hm0_le_c] at h1
          linarith only [h1]
        have hs3 : ((r : ℤ) - 1) * ((k : ℤ) * ((k : ℤ) - 1) - (c : ℤ) * ((c : ℤ) + 1)) -
            2 * ((k : ℤ) - 1 - (c : ℤ)) * (H0N : ℤ) ≤
            2 * ∑ j ∈ Icc (c + 1) (k - 1), ((H_lb j : ℤ) - (H0N : ℤ)) := by
          have h1 : ∑ j ∈ Icc (c + 1) (k - 1), ((j : ℤ) * ((r : ℤ) - 1) - (H0N : ℤ)) ≤
              ∑ j ∈ Icc (c + 1) (k - 1), ((H_lb j : ℤ) - (H0N : ℤ)) :=
            sum_le_sum fun j _ => by have := hH_ge_pure j; linarith only [this]
          rw [sum_sub_distrib, ← sum_mul, sum_const, Nat.card_Icc, nsmul_eq_mul,
              show k - 1 + 1 - (c + 1) = k - 1 - c by omega,
              Nat.cast_sub (by omega : c ≤ k - 1), Nat.cast_sub hk1] at h1
          have hpart_j : Icc 1 (k - 1) = Icc 1 c ∪ Icc (c + 1) (k - 1) := by
            ext j; simp only [mem_union, mem_Icc]; omega
          have hdj_j : Disjoint (Icc 1 c) (Icc (c + 1) (k - 1)) :=
            disjoint_left.mpr fun j h1 h2 => by have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
          have hsum_j : 2 * ∑ j ∈ Icc (c + 1) (k - 1), (j : ℤ) =
              (k : ℤ) * ((k : ℤ) - 1) - (c : ℤ) * ((c : ℤ) + 1) := by
            have htot := htri (k - 1)
            rw [hpart_j, sum_union hdj_j, mul_add, htri c, Nat.cast_sub hk1] at htot
            push_cast at htot; linarith only [htot]
          have hr1_nn : (0 : ℤ) ≤ (r : ℤ) - 1 := by dsimp only [r]; omega
          push_cast at h1; nlinarith only [h1, hsum_j, hr1_nn]
        linarith only [hs1, hs2, hs3]
      -- Combine `H0N` terms (`coeff = Umax - (k - 1 - c) * (r - 1) > 0`!) and define concave `fC(x, cv)` in `ℚ`!
      have hH0_coef_nn : 0 ≤ Umax - ((k : ℤ) - 1 - (c : ℤ)) * ((r : ℤ) - 1) := by
        have h1 : (k : ℤ) * ((r : ℤ) + 2) + 4 * (Δ : ℤ) + 10 - ((k : ℤ) - 1 - (c : ℤ)) * ((r : ℤ) - 1) =
            ((c : ℤ) + 1) * ((r : ℤ) - 1) + 3 * (k : ℤ) + 4 * (Δ : ℤ) + 10 := by ring
        have hr1_nn : (0 : ℤ) ≤ (r : ℤ) - 1 := by dsimp only [r]; omega
        dsimp only [Umax]; rw [h1]; positivity
      have hC_comb : 2 * (Umax - ((k : ℤ) - 1 - (c : ℤ)) * ((r : ℤ) - 1)) *
            ((q : ℤ) ^ 2 - 8 * (Δ : ℤ) * (q : ℤ) - 30 * (q : ℤ) - 9) +
          16 * (((r : ℤ) - 1) * ((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * (2 * (c : ℤ) - (m₀ : ℤ) + 1) +
                ((r : ℤ) - 1) ^ 2 * ((k : ℤ) * ((k : ℤ) - 1) - (c : ℤ) * ((c : ℤ) + 1)) -
                2 * (Δ : ℤ) * (k : ℤ) * ((r : ℤ) - 1) - Umax ^ 2) ≤ 0 := by
        have hr1_nn : (0 : ℤ) ≤ (r : ℤ) - 1 := by dsimp only [r]; omega
        have h1 := mul_le_mul_of_nonneg_left hsum_C hr1_nn
        have h2 := mul_le_mul_of_nonneg_left hHkm1_le (by exact_mod_cast (Nat.zero_le Δ) : (0 : ℤ) ≤ (Δ : ℤ))
        have h3 := mul_le_mul_of_nonneg_left hH0_lb hH0_coef_nn
        linarith only [habel_col, hdec_U, h1, h2, h3]
      -- Lower-bound `(r - d_use) * m₀ * (2*c - m₀ + 1)` by `((3q + 4Δ)/4) * ((q - 12)/13) * (2*c - q/13 + 1)`:
      have h13_term : ((r : ℤ) - 1) * ((3 * (q : ℤ) + 4 * (Δ : ℤ)) * ((q : ℤ) - 12) *
            (26 * (c : ℤ) - (q : ℤ) + 13)) ≤
          676 * (((r : ℤ) - 1) * ((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * (2 * (c : ℤ) - (m₀ : ℤ) + 1)) := by
        have h1 : 3 * (q : ℤ) + 4 * (Δ : ℤ) ≤ 4 * ((r : ℤ) - (d_use : ℤ)) := by
          dsimp only [r]; push_cast; linarith only [hduZ1]
        have h2 : (q : ℤ) - 12 ≤ 13 * (m₀ : ℤ) := by linarith only [hm0Z2]
        have h3 : 26 * (c : ℤ) - (q : ℤ) + 13 ≤ 13 * (2 * (c : ℤ) - (m₀ : ℤ) + 1) := by linarith only [hm0Z1]
        have hnn3 : 0 ≤ 26 * (c : ℤ) - (q : ℤ) + 13 := by linarith only [hcZ2, hqZ]
        have hnn2 : 0 ≤ (q : ℤ) - 12 := by linarith only [hqZ]
        have hm1 : ((q : ℤ) - 12) * (26 * (c : ℤ) - (q : ℤ) + 13) ≤
            (13 * (m₀ : ℤ)) * (13 * (2 * (c : ℤ) - (m₀ : ℤ) + 1)) :=
          mul_le_mul h2 h3 hnn3 (by positivity)
        have hm2 := mul_le_mul h1 hm1 (mul_nonneg hnn2 hnn3) (by linarith only [h1, hqZ, hΔZ])
        have hr1_nn : (0 : ℤ) ≤ (r : ℤ) - 1 := by dsimp only [r]; omega
        have hm3 := mul_le_mul_of_nonneg_left hm2 hr1_nn
        linarith only [hm3]
      have hfQ_pos := dipKill_rangeC_fQ_pos hcases hq304 hc_br hkc2 (show 2 * k ≤ q by omega)
      dsimp only at hfQ_pos
      have hC_Q : (2 * (Umax - ((k : ℤ) - 1 - (c : ℤ)) * ((r : ℤ) - 1)) *
            ((q : ℤ) ^ 2 - 8 * (Δ : ℤ) * (q : ℤ) - 30 * (q : ℤ) - 9) +
          16 * (((r : ℤ) - 1) * ((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * (2 * (c : ℤ) - (m₀ : ℤ) + 1) +
                ((r : ℤ) - 1) ^ 2 * ((k : ℤ) * ((k : ℤ) - 1) - (c : ℤ) * ((c : ℤ) + 1)) -
                2 * (Δ : ℤ) * (k : ℤ) * ((r : ℤ) - 1) - Umax ^ 2) : ℚ) ≤ 0 := by
        exact_mod_cast hC_comb
      have h13_Q : ((((r : ℤ) - 1) * ((3 * (q : ℤ) + 4 * (Δ : ℤ)) * ((q : ℤ) - 12) *
            (26 * (c : ℤ) - (q : ℤ) + 13)) : ℤ) : ℚ) ≤
          (676 * (((r : ℤ) - 1) * ((r : ℤ) - (d_use : ℤ)) * (m₀ : ℤ) * (2 * (c : ℤ) - (m₀ : ℤ) + 1)) : ℚ) := by
        exact_mod_cast h13_term
      dsimp only [Umax, r] at hC_Q h13_Q
      push_cast at hC_Q h13_Q
      linarith only [hC_Q, h13_Q, hfQ_pos]

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.no_sinkSCC_nonfan_dip_contra_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.no_sinkSCC_nonfan_dip_contra_gen
