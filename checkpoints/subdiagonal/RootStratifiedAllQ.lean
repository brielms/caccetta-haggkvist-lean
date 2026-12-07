import checkpoints.subdiagonal.BallWalkAllQ
import checkpoints.subdiagonal.SubdiagonalFinite

/-!
# Unconditional Non-Bi-Regular `CHdegAt q (q + 1)` for ALL `q ≥ 364` via Root-Stratified `RelV` + Ball-Walk KL
(`checkpoints/subdiagonal/RootStratifiedAllQ.lean`)

Proves **unconditional (non-bi-regular!) `CHdegAt q (q + 1)` for EVERY `q ≥ 364`** (zero
bi-regularity, zero finite computation, zero `native_decide`, clean `[propext, Classical.choice, Quot.sound]`
axioms!) by combining:

1. **Local Pair-Fan Peeling (`closed_shell_retained_budget_of_no_pair_fan` & `closed_layer_relV_sum_noPairFan`):**
   Weakens `CompleteFanDichotomy`'s global `noFan` hypothesis to the local single-pair hypothesis
   `¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2))`.
2. **Root-Stratified `RelV` Induction (`rootStrat_floor_ge_364`):**
   Uses the unconditional all-root collar floor `subdiag1_collar_floor` (`P_alt`, already proved for
   all `q ≥ 46`) as the global `low` inside `RelV`, while tracking the exact per-layer fan count
   `fanCount L s := |{i ∈ [1, s - 1] : IsCompleteFan D V q (L i) (L (i + 1))}|` for ANY closed
   layer sequence `L` (`shift ∈ {0, 1}`). Proves for all `364 ≤ q` and all `1 ≤ s ≤ q - q / 2`:
   `((Icc 1 s).biUnion L).card ≥ (q + 1) * s - shift - fanCount L s`.
3. **Grand Unconditional Non-Bi-Regular Closure (`chdegAt_subdiag1_ge_364`):**
   Instantiates `rootStrat_floor_ge_364` on both single-root BFS layers (`shift = 0`) and
   complete-fan target layers `L_1 = T₀` (`shift = 1`), verifies the fan-count puncture floors,
   and invokes Theorem D (`BallWalkAllQ.ballWalk_fan_potential_chdegAt`) with the 1-value
   potential `φ(v) = (q - 1) · 1_{fanN}(v)` to conclude **`q * (q + 1) < V.card`**!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Local Pair-Fan Peeling & Master `RelV` Engine -/

/-- Exact copy of `closed_shell_retained_budget_of_no_complete_fan` weakening global `noFan`
to the local single-pair hypothesis `noPairFan : ¬ IsCompleteFan D V q N T`! -/
theorem closed_shell_retained_budget_of_no_pair_fan
    {D : CH.Digraph} {V U N T : Finset ℕ} {q d h loss : ℕ}
    (free : QFree D V q) (hq : 1 ≤ q)
    (nv : N ⊆ V) (tv : T ⊆ V)
    (un : Disjoint U N) (nt : Disjoint N T)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + 1 ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + 1 ≤ (outN D V z).card)
    (noPairFan : ¬ IsCompleteFan D V q N T)
    (nq : N.card ≤ q * q)
    (h1 : 1 ≤ h) (hsize : h ≤ N.card)
    (width : N.card + d ≤ (q + 1) + h) (d1 : 1 ≤ d)
    (short : T.card + loss < q + 1)
    (hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card = q + 1)) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) + (peelCap q N.card - peelCap q (N.card - h)) := by
  classical
  rcases hsafe_or with hsafe | ⟨hloss0, hNcard⟩
  · exact closed_shell_retained_budget_le_sq free hq nv un closedU closedN degU degN
      nq hsize width hsafe d1 short
  · subst hloss0
    have hTle : T.card ≤ q := by omega
    have hpivot : ∃ w0 ∈ N, (outN D N w0).card ≤ 1 ∧
        ((outN D N w0).card = 0 ∨ 1 ≤ (outN D U w0).card) := by
      by_cases hsink : ∃ w0 ∈ N, (outN D N w0).card = 0
      · obtain ⟨w0, hw0, hz⟩ := hsink; exact ⟨w0, hw0, by omega, Or.inl hz⟩
      · push Not at hsink
        have hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card := fun x hx => Nat.pos_of_ne_zero (hsink x hx)
        have hdeg1 := qfree_card_succ_outdeg_one hq (free.mono_set nv) hNcard hmin1
        by_cases htoU : ∃ w0 ∈ N, 1 ≤ (outN D U w0).card
        · obtain ⟨w0, hw0, hUpos⟩ := htoU; exact ⟨w0, hw0, by rw [hdeg1 w0 hw0], Or.inr hUpos⟩
        · push Not at htoU
          exfalso
          have hTfull : T.card = q ∧ ∀ x ∈ N, T ⊆ outN D V x := by
            have hall : ∀ x ∈ N, T.card = q ∧ T ⊆ outN D V x := by
              intro x hx
              have hU0 : outN D U x = ∅ := card_eq_zero.mp (Nat.lt_one_iff.mp (htoU x hx))
              have hsplit : outN D V x ⊆ outN D N x ∪ outN D T x := by
                intro y hy
                rcases mem_union.mp (closedN x hx hy) with hun | hyT
                · rcases mem_union.mp hun with hyU | hyN
                  · have : y ∈ outN D U x := mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩
                    rw [hU0] at this; exact absurd this (notMem_empty y)
                  · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
                · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
              have hc1 := (degN x hx).trans ((card_le_card hsplit).trans (card_union_le _ _))
              rw [hdeg1 x hx] at hc1
              have hTsub_out : outN D T x ⊆ T := fun y hy => (mem_outN.mp hy).1
              have hTle_out : (outN D T x).card ≤ T.card := card_le_card hTsub_out
              have hTeq : outN D T x = T := eq_of_subset_of_card_le hTsub_out (by omega)
              refine ⟨by omega, fun y hy => ?_⟩
              rw [← hTeq] at hy
              exact mem_outN.mpr ⟨tv (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < N.card)
            exact ⟨(hall x0 hx0).1, fun x hx => (hall x hx).2⟩
          exact noPairFan ⟨nv, tv, nt, hNcard, hTfull.1, fun x hx => ⟨hdeg1 x hx, hTfull.2 x hx⟩⟩
    obtain ⟨w0, hw0N, hw0_le1, hw0_ok⟩ := hpivot
    let N' := N.erase w0
    have hN'sub : N' ⊆ N := erase_subset w0 N
    have hN'card : N'.card = q := by dsimp only [N']; rw [card_erase_of_mem hw0N, hNcard]; omega
    have hN'le_sq : N'.card ≤ q * q := by rw [hN'card]; exact Nat.le_mul_of_pos_left q hq
    obtain ⟨S', hS'sub, hS'card, hS'pt, _⟩ :=
      cheap_segment_le_sq (N := N') hq (free.mono_set (hN'sub.trans nv)) hN'le_sq (h - 1) (by omega)
    have hw0_notS' : w0 ∉ S' := fun hm => (mem_erase.mp (hS'sub hm)).1 rfl
    let S := insert w0 S'
    have hSsub : S ⊆ N := insert_subset hw0N (hS'sub.trans hN'sub)
    have hScard : S.card = h := by rw [card_insert_of_notMem hw0_notS', hS'card]; omega
    have hdiff_eq : N \ S = N' \ S' := by
      ext y; simp only [S, N', mem_sdiff, mem_insert, mem_erase]; tauto
    have hS'_zero : ∀ z ∈ S', (outN D (N \ S) z).card = 0 := by
      intro z hz; rw [hdiff_eq]; have h1 := hS'pt z hz
      rw [hN'card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1; omega
    have hw0_rem : (outN D (N \ S) w0).card ≤ 1 := by
      have hsub : outN D (N \ S) w0 ⊆ outN D N w0 := fun y hy =>
        mem_outN.mpr ⟨(mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
      exact (card_le_card hsub).trans hw0_le1
    have hpeel_eq : peelCap q N.card - peelCap q (N.card - h) = 1 := by
      have hsub0 : peelCap q (N.card - h) = 0 := by
        have := peelCap_le_of_le_two_q (q := q) (M := N.card - h) (by omega); omega
      have hq1 : peelCap q (q + 1) = 1 := by
        unfold peelCap
        have hq0 : peelCap q q = 0 := by
          have := peelCap_le_of_le_two_q (q := q) (M := q) (by omega); omega
        rw [hq0, Nat.div_self hq]
      rw [hsub0, Nat.sub_zero, hNcard, hq1]
    have htotal : (∑ z ∈ S, (outN D (N \ S) z).card) ≤ 1 := by
      change (∑ z ∈ insert w0 S', (outN D (N \ S) z).card) ≤ 1
      rw [sum_insert hw0_notS', sum_eq_zero hS'_zero, add_zero]; exact hw0_rem
    have ds : Disjoint U S := un.mono_right hSsub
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
      have size := card_sdiff_add_card_eq_card hSsub
      have := degU v vu; omega
    have keep : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
      intro z zs
      have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
        intro x hx
        rcases mem_union.mp (closedN z (hSsub zs) hx) with a | xt
        · apply mem_union_left
          rcases mem_union.mp a with xu | xn
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
          · by_cases xs : x ∈ S
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
            · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
        · exact mem_union_right _ xt
      have lc := (card_le_card splitHeads).trans (card_union_le _ _)
      have uc := card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)
      have := degN z (hSsub zs); omega
    have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
      intro v hv
      rcases mem_union.mp hv with vu | vs
      · exact d1.trans (core v vu)
      · rcases mem_insert.mp vs with hvw | vs'
        · rw [hvw]
          rcases hw0_ok with hw0_sink | hw0_toU
          · have hrem0 : (outN D (N \ S) w0).card = 0 := by
              have hsub : outN D (N \ S) w0 ⊆ outN D N w0 := fun y hy =>
                mem_outN.mpr ⟨(mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
              have := card_le_card hsub; omega
            have := keep w0 (hvw ▸ vs); omega
          · have hsub : outN D U w0 ⊆ outN D (U ∪ S) w0 := fun y hy =>
              mem_outN.mpr ⟨mem_union_left _ (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            exact hw0_toU.trans (card_le_card hsub)
        · have hrem0 := hS'_zero v vs'; have := keep v vs; omega
    have zero : ∑ z ∈ U, (d - (outN D (U ∪ S) z).card) = 0 :=
      sum_eq_zero fun z hz => Nat.sub_eq_zero_of_le (core z hz)
    have costs : (∑ z ∈ S, (d - (outN D (U ∪ S) z).card)) ≤
        h * (d - 1) + (peelCap q N.card - peelCap q (N.card - h)) := by
      calc _ ≤ ∑ z ∈ S, (d - 1 + (outN D (N \ S) z).card) :=
            sum_le_sum fun z hz => by have := keep z hz; omega
        _ = h * (d - 1) + ∑ z ∈ S, (outN D (N \ S) z).card := by
            rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), hScard]
        _ ≤ h * (d - 1) + 1 := Nat.add_le_add_left htotal _
        _ = _ := by rw [hpeel_eq]
    refine ⟨S, hSsub, hScard, pos, ?_⟩
    rw [card_union_of_disjoint ds, sum_union ds, zero, zero_add, hScard, zero_add]; omega

private theorem walk_in_layers_rs {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ (m j x y : ℕ), 1 ≤ j → j + m ≤ k + 2 → x ∈ (Icc 1 j).biUnion L → Walk D V x y m →
      y ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) x y m) := by
  intro m
  induction m with
  | zero => intro j x y _ _ hx w; cases w; exact ⟨hx, fun _ => .refl _⟩
  | succ m ih =>
    intro j x y hj1 hjm hx w
    cases w with
    | @step _ b _ _ hv hxv w' =>
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
      have hv1 : b ∈ (Icc 1 (i + 1)).biUnion L :=
        stepL i hi1 (by omega) x hxi (mem_outN.mpr ⟨hv, hxv⟩)
      have hv2 : b ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv1
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      obtain ⟨hy, hw'⟩ := ih (j + 1) b y (by omega) (by omega) hv2 w'
      have hidx : j + 1 + m = j + (m + 1) := by omega
      rw [hidx] at hy
      refine ⟨hy, fun hle => ?_⟩
      have hv_in : b ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv2
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hw'' := hw' (by omega)
      rw [hidx] at hw''
      exact .step hv_in hxv hw''

private theorem walk_into_US_rs {D : CH.Digraph} {V U S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (hU : U = (Icc 1 k).biUnion L)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j x y : ℕ}, 1 ≤ j → j + m ≤ k + 1 → x ∈ (Icc 1 j).biUnion L → y ∈ U ∪ S →
      Walk D V x y m → Walk D (U ∪ S) x y m := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ w; cases w; exact .refl _
  | succ m ih =>
    intro j x y hj1 hjm hx hy w
    cases w with
    | @step _ b _ _ hv hxv w' =>
      cases m with
      | zero => cases w'; exact .step hy hxv (.refl _)
      | succ m' =>
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hv1 := stepL i hi1 (by omega) x hxi (mem_outN.mpr ⟨hv, hxv⟩)
        have hv2 : b ∈ (Icc 1 (j + 1)).biUnion L := by
          obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv1
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
        have hvU : b ∈ U := by
          rw [hU]
          obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv2
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
        exact .step (mem_union_left _ hvU) hxv (ih (j := j + 1) (by omega) (by omega) hv2 hy w')

/-- **Master Local-Pair-Fan-Free `RelV` Theorem:** Identical to `closed_layer_relV_sum_noFan`,
requiring ONLY `¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2))`! -/
theorem closed_layer_relV_sum_noPairFan {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq1 : 1 ≤ q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (hNpos : 1 ≤ (L (k + 1)).card)
    (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    let U := (Icc 1 k).biUnion L
    let N := L (k + 1)
    ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gSubdiag q (q + 1) k b N.card loss P ds j ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) := by
  classical
  intro U N
  let T := L (k + 2)
  have hUV : U ⊆ V := by
    intro x hx; obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hxi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := by
    apply disjoint_left.mpr; intro x hxU hxN
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hNT : Disjoint N T :=
    disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := by
    intro v hv x hx
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    have hx1 := stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx1
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show x ∈ L (k + 1) from haeq ▸ hxa)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := by
    intro z hz x hx
    have hx1 := stepL (k + 1) (by omega) le_rfl z hz hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx1
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show x ∈ L (k + 1) from hak1 ▸ hxa))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa)
  have houtR : ∀ j ∈ Icc 1 k, ∀ y ∈ L j,
      ellSubdiag (q + 1) k b N.card loss P j ≤ (U.filter (fun x => RelV D V b y x)).card := by
    intro j hj y hy
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hyV : y ∈ V := sub j hj1 (by omega) hy
    have hy_in : y ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hy⟩
    unfold ellSubdiag
    set t := k - j
    by_cases hbt : b ≤ t
    · simp only [hbt, ↓reduceIte]
      have hsub : puncture D V y b ⊆ U.filter (fun x => RelV D V b y x) := by
        intro x hx
        obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
        obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
        have hw := bfs_depth m x hxm
        have hmem := (walk_in_layers_rs stepL m j y x hj1 (by omega) hy_in hw).1
        have hxU : x ∈ U := by
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
        have hne : y ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
        exact mem_filter.mpr ⟨hxU, hne, m, hmb, hw⟩
      exact (low y hyV b (by omega)).trans (card_le_card hsub)
    · simp only [hbt, ↓reduceIte]
      by_cases htb1 : t = b - 1
      · simp only [htb1, ↓reduceIte]
        have hsub : puncture D V y (t + 1) \ N ⊆ U.filter (fun x => RelV D V b y x) := by
          intro x hx
          obtain ⟨hxp, hxN⟩ := mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_rs stepL m j y x hj1 (by omega) hy_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              exact (hxN (show x ∈ L (k + 1) from haeq ▸ hxa)).elim
          have hne : y ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low y hyV (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V y (t + 1)) (t := N)
        have hc3 := card_le_card hsub
        rw [htb1] at hc1 hc2 hc3; omega
      · simp only [htb1, ↓reduceIte]
        have hsub : puncture D V y (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V b y x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_rs stepL m j y x hj1 (by omega) hy_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · by_cases hak1 : a = k + 1
              · exact (hxNT (mem_union_left _ (show x ∈ L (k + 1) from hak1 ▸ hxa))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : y ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low y hyV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V y (t + 2)) (t := N ∪ T)
        have hc3 := card_union_le N T
        have hc4 := card_le_card hsub
        dsimp only [N, T] at hc2 hc3 hc4 ⊢; omega
  have hinR_ell : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 + ellSubdiag (q + 1) k b N.card loss P j ≤ U.card := by
    intro j hj z hz
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hdisj : Disjoint (U.filter (fun y => RelV D V b y z)) (U.filter (fun x => RelV D V b z x)) := by
      apply disjoint_left.mpr; intro x hx1 hx2
      exact relV_asymm free h2b (mem_filter.mp hx1).2 (mem_filter.mp hx2).2
    have hsub : insert z (U.filter (fun y => RelV D V b y z) ∪ U.filter (fun x => RelV D V b z x)) ⊆ U :=
      insert_subset hzU (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [relV_irrefl]), card_union_of_disjoint hdisj] at hc
    have := houtR j hj z hz; omega
  have hinR_d : ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 + deltaSubdiag q (q + 1) k b N.card loss d P j ≤ U.card := by
    intro d hd j hj z hz
    obtain ⟨hd2, hdq⟩ := hds d hd
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    let h := max 1 (N.card + d - (q + 1))
    have hdh : h ≤ N.card := by dsimp only [h, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ :=
      closed_shell_retained_budget_of_no_pair_fan (U := U) (N := N) (T := T)
        (d := d) (h := h) (loss := loss) free hq1 hNV hTV hUN hNT
        hclosedU hclosedN (fun v hv => deg v (hUV hv)) (fun v hv => deg v (hNV hv))
        noPairFan nq (le_max_left _ _) hdh (by dsimp only [h]; omega) (by omega) short hsafe_or
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billSubdiag q (q + 1) loss N.card d := by
      dsimp only [billSubdiag, h] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ a b, F (eMap a) (eMap b) = D a b := fun a b => by rw [hFarc, hpe, hpe]
    have hez : eMap z ∈ Uc := heMem z (mem_union_left _ hzU)
    set a := q - b
    set t := k - j
    have hpref : ∀ s ≤ min t a, P s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨hw_in, hwkU⟩ := walk_in_layers_rs stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono (by
            intro u hu; obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩))
        have hwF : Walk F Uc (eMap z) (eMap w) m := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
        have hwU : w ∈ U := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
            by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), m, hms, hwF⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hne
      have hc := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc
      exact (low z (hUV hzU) s (by omega)).trans hc
    have hjump : t + 1 ≤ a → P (t + 1) + d - (q + 1) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hta
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hmt⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hw_in := (walk_in_layers_rs stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US_rs (L := L) (k := k) rfl stepL hj1 (by omega) hz_in hwUS hwk
        have hwF : Walk F Uc (eMap z) (eMap w) m := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) :=
          mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hne
      have hc1 := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc1
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      have hc3 := card_sdiff_add_card_eq_card sn
      have hlo := low z (hUV hzU) (t + 1) (by omega)
      dsimp only [h] at sc ⊢; omega
    have hdp := dpMonoSubdiag_sound hFfree hez hFdeg hPmono (by omega : d ≤ q + 1) hpref hjump hd2 hdq
      (by dsimp only [a]; omega)
    let inR := U.filter (fun y => RelV D V b y z)
    let Pz := puncture F Uc (eMap z) a
    have hdisj_inP : Disjoint (inR.image eMap) Pz := by
      apply disjoint_left.mpr; intro x hx1 hx2
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx1
      obtain ⟨m1, hm1, hm1b, wk1⟩ := relV_walk_pos (mem_filter.mp hw).2
      obtain ⟨m2, hm2, hwm2⟩ := mem_biUnion.mp hx2
      obtain ⟨hm21, hm2a⟩ := mem_Icc.mp hm2
      have wk2F := bfs_depth m2 (eMap w) hwm2
      have wk2D : Walk D V z w m2 := by
        have := proj_walk hpV hFarc wk2F; rwa [hpe, hpe] at this
      exact free z (m2 + m1) (by omega) (by omega) (wk2D.append wk1)
    have hnotin_in : eMap z ∉ inR.image eMap := by
      intro hx; obtain ⟨w, hw, hweq⟩ := mem_image.mp hx
      exact relV_irrefl ((heInj hweq) ▸ (mem_filter.mp hw).2)
    have hsub_Uc : insert (eMap z) (inR.image eMap ∪ Pz) ⊆ Uc := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hez
      · rcases mem_union.mp hx' with h1 | h2
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
          exact heMem w (mem_union_left _ (mem_filter.mp hw).1)
        · exact puncture_sub hez h2
    have hcard := card_le_card hsub_Uc
    rw [card_insert_of_notMem (by simp [Pz, hnotin_in, root_not_mem_puncture]),
      card_union_of_disjoint hdisj_inP, card_image_of_injective _ heInj] at hcard
    have hbase0 : inR.card + 1 ≤ U.card := by
      have hsub0 : insert z inR ⊆ U := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hzU
        · exact (mem_filter.mp hx').1
      have hc0 := card_le_card hsub0
      rw [card_insert_of_notMem (by simp [inR, relV_irrefl])] at hc0; omega
    dsimp only [deltaSubdiag, a, t, inR, Pz] at hdp hcard hbase0 ⊢; omega
  have hinR_max : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 +
        deltaMaxSubdiag q (q + 1) k b N.card loss P ds j ≤ U.card := by
    intro j hj z hz
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        (∀ d ∈ l, (U.filter (fun y => RelV D V b y z)).card + 1 +
          deltaSubdiag q (q + 1) k b N.card loss d P j ≤ U.card) →
        (U.filter (fun y => RelV D V b y z)).card + 1 + acc ≤ U.card →
        (U.filter (fun y => RelV D V b y z)).card + 1 +
          l.foldl (fun a d => max a (deltaSubdiag q (q + 1) k b N.card loss d P j)) acc ≤ U.card := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons d rest ih =>
        intro acc hl hacc; simp only [List.foldl_cons]
        apply ih _ (fun d' hd' => hl d' (List.mem_cons_of_mem d hd'))
        have := hl d List.mem_cons_self; omega
    have h0 : (U.filter (fun y => RelV D V b y z)).card + 1 + 0 ≤ U.card := by
      have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
      have hsub : insert z (U.filter (fun y => RelV D V b y z)) ⊆ U := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hzU
        · exact (mem_filter.mp hx').1
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [relV_irrefl])] at hc; omega
    exact hfold ds 0 (fun d hd => hinR_d d hd j hj z hz) h0
  have hpoint : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      gSubdiag q (q + 1) k b N.card loss P ds j +
      ((U.filter (fun y => RelV D V b y z)).card : ℤ) ≤
      (U.card : ℤ) - 1 + ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    intro j hj z hz
    have h1 := hinR_ell j hj z hz; have h2 := hinR_max j hj z hz; have h3 := houtR j hj z hz
    have hmax : (U.filter (fun y => RelV D V b y z)).card + 1 +
        max (ellSubdiag (q + 1) k b N.card loss P j)
          (deltaMaxSubdiag q (q + 1) k b N.card loss P ds j) ≤ U.card := by omega
    dsimp only [gSubdiag]; zify at hmax h3 ⊢; linarith
  have hpair : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun a ha b' hb hne =>
    disj a b' (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
      (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega) hne
  have hsum_eq : (∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ)) =
      ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    exact_mod_cast (sum_outR_eq_sum_inR (U := U) (RelV D V b)).symm
  have hsum_le :
      (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gSubdiag q (q + 1) k b N.card loss P ds j) +
      ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) +
      ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    have hL : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gSubdiag q (q + 1) k b N.card loss P ds j =
        ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, gSubdiag q (q + 1) k b N.card loss P ds j :=
      sum_congr rfl fun j _ => by rw [sum_const, nsmul_eq_mul]
    rw [hL]
    have hUin : ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ) =
        ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun y => RelV D V b y z)).card : ℤ) :=
      sum_biUnion hpair
    have hUout : ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) =
        ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun x => RelV D V b z x)).card : ℤ) :=
      sum_biUnion hpair
    have hUconst : (U.card : ℤ) * ((U.card : ℤ) - 1) =
        ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, ((U.card : ℤ) - 1) := by
      rw [← sum_biUnion hpair, sum_const, nsmul_eq_mul]
    rw [hUin, hUout, hUconst, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun z hz => hpoint j hj z hz
  linarith

/-- General layered low-depth step with local `¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2))`. -/
theorem low_depth_noPairFan_layer_step {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k d loss : ℕ}
    (free : QFree D V q) (hq1 : 1 ≤ q) (hk1 : 1 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hd1 : 1 ≤ d) (hdq : d ≤ q)
    (hNpos : 1 ≤ (L (k + 1)).card) (hnq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hbud : ((Icc 1 k).biUnion L).card + billSubdiag q (q + 1) loss (L (k + 1)).card d ≤ q * d) :
    q + 1 ≤ (L (k + 2)).card + loss := by
  classical
  by_contra! hshort
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hxi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hNT : Disjoint N T := disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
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
  let h := max 1 (N.card + d - (q + 1))
  have hdh : h ≤ N.card := by dsimp only [h, N]; omega
  obtain ⟨S, sn, sc, hpos, hcost⟩ :=
    closed_shell_retained_budget_of_no_pair_fan (U := U) (N := N) (T := T)
      (d := d) (h := h) (loss := loss) free hq1 hNV hTV hUN hNT
      hclosedU hclosedN (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
      noPairFan hnq (le_max_left _ _) hdh (by dsimp only [h]; omega) hd1 hshort hsafe_or
  have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
  have hUSne : (U ∪ S).Nonempty := (card_pos.mp (by omega : 0 < S.card)).mono subset_union_right
  have hdef := deficiency_bound_of_size (above_diagonal_all hdq) (free.mono_set hUSV) hpos hUSne
  dsimp only [billSubdiag, U, N, h] at hbud hcost hdef; omega

/-! ### 2. Layer-Sequence Fan Count & Root-Stratified Symbolic `RelV` (`364 ≤ q`) -/

/-- Number of layer pairs `(L i, L (i + 1))` (`1 ≤ i ≤ s - 1`) that form a complete `C_{q+1}`-fan. -/
noncomputable def layerFanCount (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) (s : ℕ) : ℕ := by
  classical exact ((Icc 1 (s - 1)).filter (fun i => IsCompleteFan D V q (L i) (L (i + 1)))).card

theorem layerFanCount_zero (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) :
    layerFanCount D V q L 0 = 0 := by
  classical simp [layerFanCount]

theorem layerFanCount_one (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) :
    layerFanCount D V q L 1 = 0 := by
  classical simp [layerFanCount]

theorem layerFanCount_succ_of_fan (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) {s : ℕ}
    (hs1 : 1 ≤ s) (hf : IsCompleteFan D V q (L s) (L (s + 1))) :
    layerFanCount D V q L (s + 1) = layerFanCount D V q L s + 1 := by
  classical
  unfold layerFanCount
  rw [Nat.add_sub_cancel]
  have heq : Icc 1 s = insert s (Icc 1 (s - 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have hnot : s ∉ Icc 1 (s - 1) := by simp only [mem_Icc]; omega
  rw [heq, filter_insert, ite_eq_left hf, card_insert_of_notMem (fun hm => hnot (mem_filter.mp hm).1)]

theorem layerFanCount_succ_of_not_fan (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) {s : ℕ}
    (hs1 : 1 ≤ s) (hf : ¬ IsCompleteFan D V q (L s) (L (s + 1))) :
    layerFanCount D V q L (s + 1) = layerFanCount D V q L s := by
  classical
  unfold layerFanCount
  rw [Nat.add_sub_cancel]
  have heq : Icc 1 s = insert s (Icc 1 (s - 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [heq, filter_insert, ite_eq_right hf]

/-- No two consecutive layer pairs `(L i, L (i+1))`, `(L (i+1), L (i+2))` can both be complete fans
(since `|L (i+1)| = q ≠ q + 1`), so `layerFanCount D V q L s ≤ s / 2` unconditionally! -/
theorem layerFanCount_le_half (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) :
    ∀ s, layerFanCount D V q L s ≤ s / 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs1 : s ≤ 1
    · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · simp [layerFanCount_zero]
      · simp [layerFanCount_one]
    · by_cases hf : IsCompleteFan D V q (L (s - 1)) (L s)
      · have hstep := layerFanCount_succ_of_fan D V q L (s := s - 1) (by omega)
          (by rwa [show s - 1 + 1 = s by omega])
        rw [show s - 1 + 1 = s by omega] at hstep
        by_cases hs2eq : s = 2
        · subst hs2eq; rw [layerFanCount_one] at hstep; omega
        · have hno_prev : ¬ IsCompleteFan D V q (L (s - 2)) (L (s - 1)) := fun hfp => by
            have h1 := hfp.2.2.2.2.1; have h2 := hf.2.2.2.1; omega
          have hprev := layerFanCount_succ_of_not_fan D V q L (s := s - 2) (by omega)
            (by rwa [show s - 2 + 1 = s - 1 by omega])
          rw [show s - 2 + 1 = s - 1 by omega] at hprev
          have ih2 := ih (s - 2) (by omega)
          omega
      · have hstep := layerFanCount_succ_of_not_fan D V q L (s := s - 1) (by omega)
          (by rwa [show s - 1 + 1 = s by omega])
        rw [show s - 1 + 1 = s by omega] at hstep
        have ih1 := ih (s - 1) (by omega); omega

private theorem sum_Icc_diff_rs (f : ℕ → ℤ) (hf0 : f 0 = 0) :
    ∀ k, ∑ j ∈ Icc 1 k, (f j - f (j - 1)) = f k
  | 0 => by simp [hf0]
  | k + 1 => by
    rw [sum_Icc_succ_top (by omega), sum_Icc_diff_rs f hf0 k, Nat.add_sub_cancel]; ring

/-- **3-Line Residual Monotonicity:** For ANY prefix floor `P(j) = (q + 1) * j - D_j` with
`P(0) = 0`, `P(j) - P(j-1) = (q + 1) - δ_j`, `δ_j ∈ {0, 1}`, `D = ∑ δ_j ≤ k / 2 + 1`,
and `U = P(k) + x`, `N + x = (q + 1 - δ_top) + e`, the Abel residual `U(U-1) - S₀(P)` is
bounded above by the `P₀` residual PLUS `2 * δ_top * (q + 1) * k`! -/
private theorem rootStrat_abel_rhs {q k e x nCard shift dTop : ℕ} {fc : ℕ → ℕ}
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
      ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) := by
  intro P U S0
  have hfc_le : ∀ j ≤ k, fc j ≤ j := by
    intro j hjk; induction j with
    | zero => omega
    | succ j ih => have := (hfc_mono j (by omega)).2; have := ih (by omega); omega
  have hP_eq : ∀ j, 1 ≤ j → j ≤ k → (P j : ℤ) = ((q + 1 : ℕ) : ℤ) * (j : ℤ) - (shift : ℤ) - (fc j : ℤ) := by
    intro j hj1 hjk
    have hj0 : j ≠ 0 := by omega
    dsimp only [P]; rw [ite_eq_right hj0]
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
        ((((q + 1) * k : ℕ) : ℤ) - (P k : ℤ)) := by
      have h0 : (((q + 1) * 0 : ℕ) : ℤ) - (P 0 : ℤ) = 0 := by simp [P]
      exact sum_Icc_diff_rs (fun j => (((q + 1) * j : ℕ) : ℤ) - (P j : ℤ)) h0 k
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
  -- Combine `hU_eq`, `hS0_diff`, `hP0_rhs`, and `D * (D + 1 - 2 * (nCard + x)) ≤ 0`!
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
      ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 + 2 * (e : ℤ)) := by
    have hdZ : (0 : ℤ) ≤ (dTop : ℤ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hD_expand : -2 * D * ((q + 1 : ℕ) : ℤ) * (k : ℤ) - 2 * D * (x : ℤ) + D * (D + 1) +
      2 * D * (((q + 1 : ℕ) : ℤ) * (k : ℤ) - (nCard : ℤ)) =
      D * (D + 1 - 2 * ((nCard : ℤ) + (x : ℤ))) := by ring
  linarith only [hS0_diff, hP0_rhs, hD_neg, hU_diff, hdTop_le, hD_expand]

/-- Bill shift bound extending `billSubdiag_p0_le` to `dTop ∈ {0, 1}` (`N = q` when `dTop = 1`)! -/
private theorem billSubdiag_rootStrat_le {q d e nCard x dTop : ℕ}
    (hd2 : 2 ≤ d) (hdq : d ≤ q) (he : e ≤ q) (hdTop : dTop ≤ 1)
    (hd1_eq : dTop = 1 → nCard = q)
    (hNx : nCard + x = (q + 1 - dTop) + e) (hNpos : 1 ≤ nCard) :
    (billSubdiag q (q + 1) e nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤
      ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) := by
  rcases (by omega : dTop = 0 ∨ dTop = 1) with rfl | rfl
  · exact billSubdiag_p0_le hd2 hdq he (by simpa using hNx) hNpos
  · have hNq : nCard = q := hd1_eq rfl
    have hxe : x = e := by omega
    unfold billSubdiag; dsimp only
    rw [hNq, hxe]
    set h := max 1 (q + d - (q + 1))
    have hh_eq : h = d - 1 := by dsimp only [h]; omega
    have hpeel0 : peelCap q q - peelCap q (q - h) = 0 := by
      have h1 : peelCap q q = 0 := by have := peelCap_le_of_le_two_q (q := q) (M := q) (by omega); omega
      omega
    rw [hpeel0, Nat.add_zero, hh_eq]
    by_cases hhigh : d ≤ e + 1
    · have h0 : d - (e + 1) = 0 := by omega
      rw [h0, Nat.mul_zero, Nat.add_zero]
      have hle : d - 1 ≤ max (d * d - e * e + 1) (d + q + 2) :=
        (by omega : d - 1 ≤ d + q + 2).trans (le_max_right _ _)
      have hleZ : ((d - 1 : ℕ) : ℤ) ≤ ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) := by exact_mod_cast hle
      linarith only [hleZ]
    · have hmul : (d - 1) + (d - 1) * (d - (e + 1)) ≤ d * d - e * e + 1 := by
        have h1 : (d - 1) + (d - 1) * (d - (e + 1)) = (d - 1) * (d - e) := by
          have : 1 + (d - (e + 1)) = d - e := by omega
          calc (d - 1) + (d - 1) * (d - (e + 1)) = (d - 1) * (1 + (d - (e + 1))) := by ring
            _ = (d - 1) * (d - e) := by rw [this]
        rw [h1]
        have h2 : (d - 1) * (d - e) + e * e ≤ d * d := by
          zify [show 1 ≤ d by omega, show e ≤ d by omega]; nlinarith
        omega
      have hle := hmul.trans (le_max_left _ (d + q + 2))
      have hleZ : (((d - 1) + (d - 1) * (d - (e + 1)) : ℕ) : ℤ) ≤
          ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) := by exact_mod_cast hle
      linarith only [hleZ]

set_option maxHeartbeats 600000 in
/-- General 1-piece `(d, t, z)` Root-Stratified `RelV` step using global `low = pAlt q`! -/
theorem rootStrat_step_of_params {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k shift d t z : ℕ}
    (hq4 : 4 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2) (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (low_pAlt : ∀ v ∈ V, ∀ s, s ≤ k + 1 → pAlt q s ≤ (puncture D V v s).card)
    (hIH : ∀ s, 1 ≤ s → s ≤ k + 1 →
      (q + 1) * s - shift - layerFanCount D V q L s ≤ ((Icc 1 s).biUnion L).card)
    (hL1ne : (L 1).Nonempty)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hd2 : 2 ≤ d) (hdq : d ≤ q) (hda : d < q - k) (hdk : d ≤ k + 2)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hz1 : 1 ≤ z) (hzk : z ≤ k)
    (hB_ge2 : 2 * (q + 1) ≤ d * (q - k - d) - 2)
    (hC_ge2 : 2 * (q + 1) ≤ d * (q - k) - d - q - 3)
    (hp1 : q * q * t * t * (t - 1) * (q + 1) + t * q * (q + 1) * k * (3 * q + 4) +
        2 * (q + 1) * (q + 1) * k * k < 2 * q * q * t * t * (d * (q - k - d) - 2))
    (hp2 : q * z * (z - 1) * (q + 1) + (q + 1) * k * (7 * q + 4) <
        2 * q * z * (d * (q - k) - d - q - 3)) :
    (q + 1) * (k + 2) - shift - layerFanCount D V q L (k + 2) ≤ ((Icc 1 (k + 2)).biUnion L).card := by
  classical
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
  have hdTop_N : dTop = 1 → (L (k + 1)).card = q := by
    intro h1
    by_cases hf : IsCompleteFan D V q (L k) (L (k + 1))
    · exact hf.2.2.2.2.1
    · dsimp only [dTop] at h1; rw [ite_eq_right hf] at h1; omega
  let P_root : ℕ → ℕ := fun j => if j = 0 then 0 else (q + 1) * j - shift - fc j
  have hIH_k1 := hIH (k + 1) (by omega) le_rfl
  have hIH_k := hIH k hk1 (by omega)
  set e := ((Icc 1 (k + 1)).biUnion L).card - ((q + 1) * (k + 1) - shift - fc (k + 1))
  have hSk1_eq : ((Icc 1 (k + 1)).biUnion L).card = (q + 1) * (k + 1) - shift - fc (k + 1) + e := by omega
  have hSk2_eq : ((Icc 1 (k + 2)).biUnion L).card = ((Icc 1 (k + 1)).biUnion L).card + (L (k + 2)).card :=
    hS_step (k + 1) (by omega) le_rfl
  have hsub_le_k1 : shift + fc (k + 1) ≤ (q + 1) * (k + 1) := by
    have : fc (k + 1) ≤ k + 1 := by omega
    nlinarith only [hq4, hshift, this]
  have hsub_le_k : shift + fc k ≤ (q + 1) * k := by
    have : fc k ≤ k := by omega
    nlinarith only [hq4, hshift, hk1, this]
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
  -- `N.card ≥ 1`: if `N = ∅` then `U` is closed with `deg ≥ q + 1 ≥ q`, contradicting `CHdegAt q q`!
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
    nlinarith only [hbig, hUle, he, hk2q, hq4]
  have hN2q1 : N.card ≤ 2 * q + 1 := by omega
  have hnq : N.card ≤ q * q := by nlinarith only [hN2q1, hq4]
  have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card = q + 1) := by
    by_cases hd1 : dTop = 1
    · left; rw [hdTop_N hd1, Nat.div_eq_of_lt (by omega)]; omega
    · have hNx0 : N.card + x = (q + 1) + e := by omega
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
    (fun j hj1 hjk => by
      dsimp only [P_root]; rw [ite_eq_right (by omega)]; exact hIH j hj1 (by omega))
    hUcard (fun j _ hjk => gSubdiag_antitone_j hPalt_mono (by omega) (by omega))
  let g := gSubdiag q (q + 1) k k N.card e (pAlt q) [d]
  let f : ℕ → ℤ := fun j => g j - 2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))
  have hf_sum : (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) + (x : ℤ) * f k ≤
      ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 + 2 * (e : ℤ)) +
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
    have hrhs := rootStrat_abel_rhs hq4 hk1 (by omega) hshift hdTop_le
      (layerFanCount_zero D V q L) hfc_mono hfc_k_le hNcard
    dsimp only at hrhs hrel
    have hUZ : (U.card : ℤ) = (P_root k : ℤ) + (x : ℤ) := by exact_mod_cast hUcard
    rw [hUZ] at hrel
    linarith only [hrel, habel, hsplit, hrhs]
  -- Lower bound `lb j ≤ f j + (k - j + 1)` using `pAlt` and `dpMonoSubdiag_ge_linear`!
  let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - (billSubdiag q (q + 1) e N.card d : ℤ) +
      ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ))
  let lb : ℕ → ℤ := fun j => max 0 (H - ((q + 1 : ℕ) : ℤ) * ((k - j : ℕ) : ℤ))
  have hlb_le : ∀ j ∈ Icc 1 k, lb j ≤ f j + ((k - j + 1 : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    set s := k - j with hs
    have hdm_eq : deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] j =
        dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s - billSubdiag q (q + 1) e N.card d := by
      simp [deltaMaxSubdiag, deltaSubdiag, ← hs]
    have hell_ge : ((((q + 1) * (s + 1) : ℕ) : ℤ) - (((s + 1) / 2 : ℕ) : ℤ) - (N.card : ℤ)) ≤
        (ellSubdiag (q + 1) k k N.card e (pAlt q) j : ℤ) := by
      unfold ellSubdiag; rw [← hs]
      have h1 : ¬ k ≤ s := by omega
      simp only [h1, ↓reduceIte]
      have hpAlt_def : ∀ m, (pAlt q m : ℤ) = (((q + 1) * m : ℕ) : ℤ) - ((m / 2 : ℕ) : ℤ) := by
        intro m; unfold pAlt
        have hle : m / 2 ≤ (q + 1) * m := by nlinarith only [Nat.div_le_self m 2]
        rw [Nat.cast_sub hle]
      split_ifs
      · by_cases hle : N.card ≤ pAlt q (s + 1)
        · rw [Nat.cast_sub hle, hpAlt_def]
        · have : pAlt q (s + 1) ≤ N.card := by omega
          have hZ : (pAlt q (s + 1) : ℤ) ≤ (N.card : ℤ) := by exact_mod_cast this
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
    have hhalf_le : 2 * (((s + 1) / 2 : ℕ) : ℤ) ≤ ((s + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 * ((s + 1) / 2) ≤ s + 1)
    have hf_expand : f j =
        (max (ellSubdiag (q + 1) k k N.card e (pAlt q) j)
             (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] j) : ℤ) +
        (ellSubdiag (q + 1) k k N.card e (pAlt q) j : ℤ) -
        2 * ((((q + 1) * (s + 1) : ℕ) : ℤ) - (N.card : ℤ)) := by
      dsimp only [f, g, gSubdiag]; rw [← hs, Nat.cast_add, Nat.cast_max]
    dsimp only [lb]; rw [← hs, hf_expand]
    apply max_le
    · have : (ellSubdiag (q + 1) k k N.card e (pAlt q) j : ℤ) ≤
          max (ellSubdiag (q + 1) k k N.card e (pAlt q) j : ℤ)
              (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] j : ℤ) := le_max_left _ _
      linarith only [hell_ge, hhalf_le, this]
    · have h1 : (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] j : ℤ) ≤
          max (ellSubdiag (q + 1) k k N.card e (pAlt q) j : ℤ)
              (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] j : ℤ) := le_max_right _ _
      have hF_dm : (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s : ℤ) -
          (billSubdiag q (q + 1) e N.card d : ℤ) ≤
          (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] j : ℤ) := by
        rw [hdm_eq]
        by_cases hle : billSubdiag q (q + 1) e N.card d ≤ dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s
        · rw [Nat.cast_sub hle]
        · omega
      have hlin := dpMonoSubdiag_ge_linear (q := q) (r := q + 1) (d := d) (a := q - k) (t := s)
        (P := pAlt q) hd2 (by omega) (by omega) (pAlt_zero q) (pAlt_one q).le
      have hlinZ : ((d * (q - k) : ℕ) : ℤ) ≤ (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) s : ℤ) := by
        rw [Nat.mul_comm] at hlin; exact_mod_cast hlin
      have hp_eq : (((q + 1) * (s + 1) : ℕ) : ℤ) =
          ((q + 1 : ℕ) : ℤ) * (s : ℤ) + ((q + 1 : ℕ) : ℤ) := by push_cast; ring
      have hhalf1 : (((s + 1) / 2 : ℕ) : ℤ) ≤ ((s + 1 : ℕ) : ℤ) := by exact_mod_cast (Nat.div_le_self (s + 1) 2)
      dsimp only [H]; linarith only [hell_ge, h1, hF_dm, hlinZ, hp_eq, hhalf1]
  -- At `j = k` (`s = 0`), `pAlt q 1 = q + 1` has ZERO loss, so `H ≤ f k` directly!
  have hfk_ge : H ≤ f k := by
    have hdm_eq : deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] k =
        dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) 0 - billSubdiag q (q + 1) e N.card d := by
      simp [deltaMaxSubdiag, deltaSubdiag]
    have hell_k : (((q + 1 : ℕ) : ℤ) - (N.card : ℤ)) ≤
        (ellSubdiag (q + 1) k k N.card e (pAlt q) k : ℤ) := by
      unfold ellSubdiag; rw [Nat.sub_self]
      have h1 : ¬ k ≤ 0 := by omega
      simp only [h1, ↓reduceIte]
      split_ifs
      · rw [pAlt_one]
        by_cases hle : N.card ≤ q + 1
        · rw [Nat.cast_sub hle]
        · omega
      · have hstep : q + 1 ≤ pAlt q 2 + e + 1 - (q + 1) := by rw [pAlt_two]; omega
        by_cases hle : N.card ≤ pAlt q 2 + e + 1 - (q + 1)
        · rw [Nat.cast_sub hle]; omega
        · omega
    have hF_dm : (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) 0 : ℤ) -
        (billSubdiag q (q + 1) e N.card d : ℤ) ≤
        (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] k : ℤ) := by
      rw [hdm_eq]
      by_cases hle : billSubdiag q (q + 1) e N.card d ≤ dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) 0
      · rw [Nat.cast_sub hle]
      · omega
    have hlin := dpMonoSubdiag_ge_linear (q := q) (r := q + 1) (d := d) (a := q - k) (t := 0)
      (P := pAlt q) hd2 (by omega) (by omega) (pAlt_zero q) (pAlt_one q).le
    have hlinZ : ((d * (q - k) : ℕ) : ℤ) ≤ (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) 0 : ℤ) := by
      rw [Nat.mul_comm] at hlin; exact_mod_cast hlin
    have hmaxR : (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] k : ℤ) ≤
        max (ellSubdiag (q + 1) k k N.card e (pAlt q) k : ℤ)
            (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] k : ℤ) := le_max_right _ _
    have hf_k : f k =
        (max (ellSubdiag (q + 1) k k N.card e (pAlt q) k)
             (deltaMaxSubdiag q (q + 1) k k N.card e (pAlt q) [d] k) : ℤ) +
        (ellSubdiag (q + 1) k k N.card e (pAlt q) k : ℤ) -
        2 * (((q + 1 : ℕ) : ℤ) - (N.card : ℤ)) := by
      dsimp only [f, g, gSubdiag]; rw [Nat.sub_self, Nat.zero_add, Nat.mul_one, Nat.cast_add, Nat.cast_max]
    dsimp only [H]; linarith only [hf_k, hell_k, hF_dm, hlinZ, hmaxR]
  have hbill := billSubdiag_rootStrat_le hd2 hdq he hdTop_le hdTop_N hNcard hNpos
  have hNxZ : (N.card : ℤ) - ((q + 1 : ℕ) : ℤ) = (e : ℤ) - (x : ℤ) - (dTop : ℤ) := by
    have : (N.card : ℤ) + (x : ℤ) + (dTop : ℤ) = ((q + 1 : ℕ) : ℤ) + (e : ℤ) := by exact_mod_cast (by omega : N.card + x + dTop = (q + 1) + e)
    linarith only [this]
  have hH_ge : ((d * (q - k) : ℕ) : ℤ) - ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) - 1 ≤ H := by
    have hdZ : (dTop : ℤ) ≤ 1 := by exact_mod_cast hdTop_le
    dsimp only [H]; linarith only [hbill, hNxZ, hdZ]
  let Bnat := d * (q - k - d) - 2
  let Cnat := d * (q - k) - d - q - 3
  have hcasesH : (Bnat : ℤ) + (e : ℤ) ^ 2 ≤ H ∨ (Cnat : ℤ) ≤ H := by
    by_cases hm : d + q + 2 ≤ d * d - e * e + 1
    · left
      have hed : e < d := by
        by_contra hge
        have : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
        omega
      rw [max_eq_left hm] at hH_ge
      have hsq : e * e ≤ d * d := Nat.mul_le_mul hed.le hed.le
      have h1 : ((d * d - e * e + 1 : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hsq]; push_cast; ring
      have h2 : ((d * (q - k - d) : ℕ) : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) * d := by
        have hda' : d ≤ q - k := by omega
        rw [Nat.cast_mul, Nat.cast_sub hda', Nat.cast_mul]; ring
      have hB2 : 2 ≤ d * (q - k - d) := by omega
      have h3 : (Bnat : ℤ) = ((d * (q - k - d) : ℕ) : ℤ) - 2 := by
        dsimp only [Bnat]; rw [Nat.cast_sub hB2]; simp
      nlinarith only [hH_ge, h1, h2, h3]
    · right
      rw [max_eq_right (by omega)] at hH_ge
      have h3 : (Cnat : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) - (q : ℤ) - 3 := by
        have hsub : Cnat + (d + q + 3) = d * (q - k) := by dsimp only [Cnat]; omega
        have hZ : (Cnat : ℤ) + ((d + q + 3 : ℕ) : ℤ) = ((d * (q - k) : ℕ) : ℤ) := by exact_mod_cast hsub
        push_cast at hZ ⊢; linarith only [hZ]
      push_cast at hH_ge h3; linarith only [hH_ge, h3]
  have hH_big : 2 * ((q + 1 : ℕ) : ℤ) ≤ H := by
    have hBZ : 2 * ((q + 1 : ℕ) : ℤ) ≤ (Bnat : ℤ) := by exact_mod_cast hB_ge2
    have hCZ : 2 * ((q + 1 : ℕ) : ℤ) ≤ (Cnat : ℤ) := by exact_mod_cast hC_ge2
    rcases hcasesH with h | h
    · linarith only [h, hBZ, sq_nonneg (e : ℤ)]
    · linarith only [h, hCZ]
  -- Weight bounds `q ≤ P_root j - P_root (j - 1) ≤ q + 1`.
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
      have h1 : shift + fc m ≤ (q + 1) * m := by have := hfc_le m hmk; nlinarith only [hq4, hshift, hm1, this]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hP_eq j hj1 hjk]
    by_cases hj1eq : j = 1
    · subst hj1eq; simp only [P_root, Nat.sub_self, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.cast_one, mul_one]
      have hfc1 : fc 1 = 0 := layerFanCount_one D V q L
      rw [hfc1]; push_cast; omega
    · rw [hP_eq (j - 1) (by omega) (by omega)]
      have hm := hfc_mono (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at hm
      have h1 : (fc (j - 1) : ℤ) ≤ (fc j : ℤ) := by exact_mod_cast hm.1
      have h2 : (fc j : ℤ) ≤ (fc (j - 1) : ℤ) + 1 := by exact_mod_cast hm.2
      have hjZ : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
      rw [hjZ]; push_cast; constructor <;> linarith
  have hS_le : (q : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤
      (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) +
      ((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, ((k - j + 1 : ℕ) : ℤ)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hlb_nn : (0 : ℤ) ≤ lb j := le_max_left _ _
    have ⟨hlo, hhi⟩ := hstep_bounds j hj
    have h1 : (q : ℤ) * lb j ≤ ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * lb j :=
      mul_le_mul_of_nonneg_right hlo hlb_nn
    have h2 : ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * lb j ≤
        ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * (f j + ((k - j + 1 : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left (hlb_le j hj) (by linarith)
    have h3 : ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * ((k - j + 1 : ℕ) : ℤ) ≤
        ((q + 1 : ℕ) : ℤ) * ((k - j + 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)
    linarith only [h1, h2, h3]
  have htri : 2 * (∑ j ∈ Icc 1 k, ((k - j + 1 : ℕ) : ℤ)) = (k : ℤ) * ((k : ℤ) + 1) := by
    have hnat : 2 * (∑ j ∈ Icc 1 k, (k - j + 1)) = k * (k + 1) := by
      clear * -
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_Icc_succ_top (by omega)]
        have hshift : ∑ j ∈ Icc 1 k, (k + 1 - j + 1) = (∑ j ∈ Icc 1 k, (k - j + 1)) + k := by
          have : ∑ j ∈ Icc 1 k, (k + 1 - j + 1) = ∑ j ∈ Icc 1 k, ((k - j + 1) + 1) :=
            sum_congr rfl fun j hj => by have := (mem_Icc.mp hj).2; omega
          rw [this, sum_add_distrib, sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, smul_eq_mul, mul_one]
        rw [hshift, Nat.sub_self, Nat.zero_add]; linarith
    exact_mod_cast hnat
  have hx_end : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) ≤
      (x : ℤ) * f k := by
    have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast he
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
    have hd0 : (0 : ℤ) ≤ (dTop : ℤ) := Nat.cast_nonneg dTop
    have h4 : (0 : ℤ) ≤ (x : ℤ) * (f k - ((x : ℤ) - 1 + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)))) := by
      refine mul_nonneg hx0 ?_
      push_cast at hH_big hNxZ ⊢; linarith only [hfk_ge, hH_big, hNxZ, heZ, hx0, hd0]
    linarith only [h4]
  have hS_upper : 2 * (q : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤
      ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (3 * (q : ℤ) + 4 + 4 * (e : ℤ)) := by
    have hk_half : (k : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast (by omega : k + 1 ≤ q)
    have htri_le : 2 * (((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, ((k - j + 1 : ℕ) : ℤ))) ≤
        ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (q : ℤ) := by
      have heq : 2 * (((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, ((k - j + 1 : ℕ) : ℤ))) =
          ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((k : ℤ) + 1) := by
        calc _ = ((q + 1 : ℕ) : ℤ) * (2 * (∑ j ∈ Icc 1 k, ((k - j + 1 : ℕ) : ℤ))) := by ring
          _ = ((q + 1 : ℕ) : ℤ) * ((k : ℤ) * ((k : ℤ) + 1)) := by rw [htri]
          _ = _ := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hk_half (by positivity)
    linarith only [hf_sum, hS_le, hx_end, htri_le]
  have htail_lb : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      2 * (m : ℤ) * H - (m : ℤ) * ((m : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) ≤ 2 * (∑ j ∈ Icc 1 k, lb j) := by
    intro m hm1 hmk
    have h := last_layers_twoPiece (r := q + 1) (d := q + 1) (R := q + 1) (tcap := 0)
      (k := k) (t := m) (m1 := 1) H le_rfl le_rfl le_rfl hm1 hmk (by omega)
    have hpen : (twoPiecePenalty (q + 1) (q + 1) m 1 : ℤ) =
        (m : ℤ) * ((m : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) := by
      unfold twoPiecePenalty; push_cast [Nat.cast_sub hm1]; ring
    have heq : ∑ j ∈ Icc 1 k, rampBoost H (q + 1) (q + 1) 0 k j = ∑ j ∈ Icc 1 k, lb j :=
      sum_congr rfl fun j _ => by dsimp only [rampBoost, lb]; simp
    rw [hpen, heq] at h; exact h
  rcases hcasesH with hlow | hbig
  · have hlayers := htail_lb t ht1 htk
    have hp1Z : (q : ℤ) * (q : ℤ) * (t : ℤ) * (t : ℤ) * ((t : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) +
        (t : ℤ) * (q : ℤ) * ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (3 * (q : ℤ) + 4) +
        2 * ((q + 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (k : ℤ) <
        2 * (q : ℤ) * (q : ℤ) * (t : ℤ) * (t : ℤ) * (Bnat : ℤ) := by
      have hcast : ((q * q * t * t * (t - 1) * (q + 1) + t * q * (q + 1) * k * (3 * q + 4) +
          2 * (q + 1) * (q + 1) * k * k : ℕ) : ℤ) < ((2 * q * q * t * t * Bnat : ℕ) : ℤ) :=
        Nat.cast_lt.mpr hp1
      push_cast [Nat.cast_sub ht1] at hcast ⊢; linarith only [hcast]
    have hdebt := mul_le_mul_of_nonneg_left hS_upper (show (0 : ℤ) ≤ (q : ℤ) * (t : ℤ) by positivity)
    have harea := mul_le_mul_of_nonneg_left hlayers (show (0 : ℤ) ≤ (q : ℤ) * (q : ℤ) * (t : ℤ) by positivity)
    have hup := mul_le_mul_of_nonneg_left hlow (show (0 : ℤ) ≤ 2 * (q : ℤ) * (q : ℤ) * (t : ℤ) * (t : ℤ) by positivity)
    have hsq : (0 : ℤ) ≤ 2 * ((q : ℤ) * (t : ℤ) * (e : ℤ) - ((q + 1 : ℕ) : ℤ) * (k : ℤ)) ^ 2 := by positivity
    linarith only [hdebt, harea, hup, hp1Z, hsq]
  · have hlayers := htail_lb z hz1 hzk
    have hp2Z : (q : ℤ) * (z : ℤ) * ((z : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) +
        ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (7 * (q : ℤ) + 4) <
        2 * (q : ℤ) * (z : ℤ) * (Cnat : ℤ) := by
      have hcast : ((q * z * (z - 1) * (q + 1) + (q + 1) * k * (7 * q + 4) : ℕ) : ℤ) <
          ((2 * q * z * Cnat : ℕ) : ℤ) := Nat.cast_lt.mpr hp2
      push_cast [Nat.cast_sub hz1] at hcast ⊢; linarith only [hcast]
    have harea := mul_le_mul_of_nonneg_left hlayers (Nat.cast_nonneg q)
    have hup := mul_le_mul_of_nonneg_left hbig (show (0 : ℤ) ≤ 2 * (q : ℤ) * (z : ℤ) by positivity)
    have hecap : ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (3 * (q : ℤ) + 4 + 4 * (e : ℤ)) ≤
        ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (7 * (q : ℤ) + 4) := by
      have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast he
      exact mul_le_mul_of_nonneg_left (by linarith only [heZ]) (by positivity)
    linarith only [hS_upper, harea, hup, hecap, hp2Z]

private theorem rootStrat_moments_ge_364 {q : ℕ} (hq : 364 ≤ q) :
    let d := q / 4 + 1
    let kmax := q - q / 2 - 2
    2 * (q + 1) ≤ d * (q - kmax - d) - 2 ∧
    2 * (q + 1) ≤ d * (q - kmax) - d - q - 3 ∧
    q * q * 22 * 22 * 21 * (q + 1) + 22 * q * (q + 1) * kmax * (3 * q + 4) +
        2 * (q + 1) * (q + 1) * kmax * kmax <
      2 * q * q * 22 * 22 * (d * (q - kmax - d) - 2) ∧
    q * 18 * 17 * (q + 1) + (q + 1) * kmax * (7 * q + 4) <
      2 * q * 18 * (d * (q - kmax) - d - q - 3) := by
  intro d kmax
  let v := q / 4 - 91
  have hcases : q = 4 * v + 364 ∨ q = 4 * v + 365 ∨ q = 4 * v + 366 ∨ q = 4 * v + 367 := by
    dsimp only [v]; omega
  rcases hcases with hq' | hq' | hq' | hq'
  · have hd : d = v + 92 := by dsimp only [d]; omega
    have hk : kmax = 2 * v + 180 := by dsimp only [kmax]; omega
    have hqk : q - kmax = 2 * v + 184 := by omega
    have hqkd : q - kmax - d = v + 92 := by omega
    rw [hqkd, hqk, hd, hk, hq']
    have hB : (v + 92) * (v + 92) - 2 = v * v + 184 * v + 8462 := by
      have : (v + 92) * (v + 92) = (v * v + 184 * v + 8462) + 2 := by ring
      omega
    have hC : (v + 92) * (2 * v + 184) - (v + 92) - (4 * v + 364) - 3 = 2 * v * v + 363 * v + 16469 := by
      have : (v + 92) * (2 * v + 184) = (2 * v * v + 363 * v + 16469) + (v + 92) + (4 * v + 364) + 3 := by ring
      omega
    rw [hB, hC]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], ?_, ?_⟩
    · have hid : 2 * (4 * v + 364) * (4 * v + 364) * 22 * 22 * (v * v + 184 * v + 8462) =
          (4 * v + 364) * (4 * v + 364) * 22 * 22 * 21 * (4 * v + 364 + 1) +
          22 * (4 * v + 364) * (4 * v + 364 + 1) * (2 * v + 180) * (3 * (4 * v + 364) + 4) +
          2 * (4 * v + 364 + 1) * (4 * v + 364 + 1) * (2 * v + 180) * (2 * v + 180) +
          (6912 * v ^ 4 + 1900160 * v ^ 3 + 175140152 * v ^ 2 + 5504564448 * v + 8495106976) := by ring
      omega
    · have hid : 2 * (4 * v + 364) * 18 * (2 * v * v + 363 * v + 16469) =
          (4 * v + 364) * 18 * 17 * (4 * v + 364 + 1) +
          (4 * v + 364 + 1) * (2 * v + 180) * (7 * (4 * v + 364) + 4) +
          (64 * v ^ 3 + 12568 * v ^ 2 + 695992 * v + 7488216) := by ring
      omega
  · have hd : d = v + 92 := by dsimp only [d]; omega
    have hk : kmax = 2 * v + 181 := by dsimp only [kmax]; omega
    have hqk : q - kmax = 2 * v + 184 := by omega
    have hqkd : q - kmax - d = v + 92 := by omega
    rw [hqkd, hqk, hd, hk, hq']
    have hB : (v + 92) * (v + 92) - 2 = v * v + 184 * v + 8462 := by
      have : (v + 92) * (v + 92) = (v * v + 184 * v + 8462) + 2 := by ring
      omega
    have hC : (v + 92) * (2 * v + 184) - (v + 92) - (4 * v + 365) - 3 = 2 * v * v + 363 * v + 16468 := by
      have : (v + 92) * (2 * v + 184) = (2 * v * v + 363 * v + 16468) + (v + 92) + (4 * v + 365) + 3 := by ring
      omega
    rw [hB, hC]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], ?_, ?_⟩
    · have hid : 2 * (4 * v + 365) * (4 * v + 365) * 22 * 22 * (v * v + 184 * v + 8462) =
          (4 * v + 365) * (4 * v + 365) * 22 * 22 * 21 * (4 * v + 365 + 1) +
          22 * (4 * v + 365) * (4 * v + 365 + 1) * (2 * v + 181) * (3 * (4 * v + 365) + 4) +
          2 * (4 * v + 365 + 1) * (4 * v + 365 + 1) * (2 * v + 181) * (2 * v + 181) +
          (6912 * v ^ 4 + 1897152 * v ^ 3 + 173844280 * v ^ 2 + 5343235504 * v + 2278526548) := by ring
      omega
    · have hid : 2 * (4 * v + 365) * 18 * (2 * v * v + 363 * v + 16468) =
          (4 * v + 365) * 18 * 17 * (4 * v + 365 + 1) +
          (4 * v + 365 + 1) * (2 * v + 181) * (7 * (4 * v + 365) + 4) +
          (64 * v ^ 3 + 12416 * v ^ 2 + 665676 * v + 5987466) := by ring
      omega
  · have hd : d = v + 92 := by dsimp only [d]; omega
    have hk : kmax = 2 * v + 181 := by dsimp only [kmax]; omega
    have hqk : q - kmax = 2 * v + 185 := by omega
    have hqkd : q - kmax - d = v + 93 := by omega
    rw [hqkd, hqk, hd, hk, hq']
    have hB : (v + 92) * (v + 93) - 2 = v * v + 185 * v + 8554 := by
      have : (v + 92) * (v + 93) = (v * v + 185 * v + 8554) + 2 := by ring
      omega
    have hC : (v + 92) * (2 * v + 185) - (v + 92) - (4 * v + 366) - 3 = 2 * v * v + 364 * v + 16559 := by
      have : (v + 92) * (2 * v + 185) = (2 * v * v + 364 * v + 16559) + (v + 92) + (4 * v + 366) + 3 := by ring
      omega
    rw [hB, hC]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], ?_, ?_⟩
    · have hid : 2 * (4 * v + 366) * (4 * v + 366) * 22 * 22 * (v * v + 185 * v + 8554) =
          (4 * v + 366) * (4 * v + 366) * 22 * 22 * 21 * (4 * v + 366 + 1) +
          22 * (4 * v + 366) * (4 * v + 366 + 1) * (2 * v + 181) * (3 * (4 * v + 366) + 4) +
          2 * (4 * v + 366 + 1) * (4 * v + 366 + 1) * (2 * v + 181) * (2 * v + 181) +
          (6912 * v ^ 4 + 1913984 * v ^ 3 + 177996888 * v ^ 2 + 5680424600 * v + 11258994838) := by ring
      omega
    · have hid : 2 * (4 * v + 366) * 18 * (2 * v * v + 364 * v + 16559) =
          (4 * v + 366) * 18 * 17 * (4 * v + 366 + 1) +
          (4 * v + 366 + 1) * (2 * v + 181) * (7 * (4 * v + 366) + 4) +
          (64 * v ^ 3 + 12520 * v ^ 2 + 682184 * v + 6627170) := by ring
      omega
  · have hd : d = v + 92 := by dsimp only [d]; omega
    have hk : kmax = 2 * v + 182 := by dsimp only [kmax]; omega
    have hqk : q - kmax = 2 * v + 185 := by omega
    have hqkd : q - kmax - d = v + 93 := by omega
    rw [hqkd, hqk, hd, hk, hq']
    have hB : (v + 92) * (v + 93) - 2 = v * v + 185 * v + 8554 := by
      have : (v + 92) * (v + 93) = (v * v + 185 * v + 8554) + 2 := by ring
      omega
    have hC : (v + 92) * (2 * v + 185) - (v + 92) - (4 * v + 367) - 3 = 2 * v * v + 364 * v + 16558 := by
      have : (v + 92) * (2 * v + 185) = (2 * v * v + 364 * v + 16558) + (v + 92) + (4 * v + 367) + 3 := by ring
      omega
    rw [hB, hC]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], ?_, ?_⟩
    · have hid : 2 * (4 * v + 367) * (4 * v + 367) * 22 * 22 * (v * v + 185 * v + 8554) =
          (4 * v + 367) * (4 * v + 367) * 22 * 22 * 21 * (4 * v + 367 + 1) +
          22 * (4 * v + 367) * (4 * v + 367 + 1) * (2 * v + 182) * (3 * (4 * v + 367) + 4) +
          2 * (4 * v + 367 + 1) * (4 * v + 367 + 1) * (2 * v + 182) * (2 * v + 182) +
          (6912 * v ^ 4 + 1910976 * v ^ 3 + 176696504 * v ^ 2 + 5517795592 * v + 4961248208) := by ring
      omega
    · have hid : 2 * (4 * v + 367) * 18 * (2 * v * v + 364 * v + 16558) =
          (4 * v + 367) * 18 * 17 * (4 * v + 367 + 1) +
          (4 * v + 367 + 1) * (2 * v + 182) * (7 * (4 * v + 367) + 4) +
          (64 * v ^ 3 + 12368 * v ^ 2 + 651680 * v + 5107912) := by ring
      omega

set_option maxHeartbeats 600000 in
/-- **Root-Stratified Symbolic Layer Floor (`364 ≤ q`, ANY closed layer sequence `L`, `shift ∈ {0, 1}`):**
For every `1 ≤ s ≤ q - q / 2`, `((Icc 1 s).biUnion L).card ≥ (q + 1) * s - shift - layerFanCount D V q L s`! -/
theorem rootStrat_floor_ge_364 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q shift : ℕ}
    (hq : 364 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ q - q / 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q - q / 2 → 1 ≤ j → j ≤ q - q / 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i < q - q / 2 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1 : q + 1 - shift ≤ (L 1).card)
    (hL12 : 2 * (q + 1) - shift - layerFanCount D V q L 2 ≤ ((Icc 1 2).biUnion L).card) :
    ∀ s, 1 ≤ s → s ≤ q - q / 2 →
      (q + 1) * s - shift - layerFanCount D V q L s ≤ ((Icc 1 s).biUnion L).card := by
  classical
  have hlow_pAlt : ∀ v ∈ V, ∀ s, s ≤ q - q / 2 → pAlt q s ≤ (puncture D V v s).card := fun v hv s hs =>
    subdiag1_collar_floor_ge_236 (by omega) free reg s hs v hv
  have hL1ne : (L 1).Nonempty := card_pos.mp (by omega)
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
      · -- Case A: `(L (k+1), L (k+2))` IS a complete fan ⇒ `fanCount` increments by `1`, `|L (k+2)| = q`!
        have hfc : layerFanCount D V q L (k + 2) = layerFanCount D V q L (k + 1) + 1 :=
          layerFanCount_succ_of_fan D V q L (s := k + 1) (by omega) hfan
        have hT := hfan.2.2.2.2.1
        have hprev := hIH (k + 1) (by omega) le_rfl
        have hstep : ((Icc 1 (k + 2)).biUnion L).card = ((Icc 1 (k + 1)).biUnion L).card + (L (k + 2)).card :=
          hS_step (k + 1) (by omega) le_rfl
        have hmul : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
        have hfc_le : layerFanCount D V q L (k + 1) ≤ (k + 1) / 2 := layerFanCount_le_half D V q L (k + 1)
        have hsub_le : shift + layerFanCount D V q L (k + 1) ≤ (q + 1) * (k + 1) := by
          have : layerFanCount D V q L (k + 1) ≤ k + 1 := by omega
          nlinarith only [hq, hshift, this]
        omega
      · -- Case B: `(L (k+1), L (k+2))` is NOT a complete fan!
        by_cases hlowk : k < q / 4
        · -- Low-depth kill at `dL = q / 2`!
          set fc := layerFanCount D V q L
          have hfc_k2 : fc (k + 2) = fc (k + 1) := layerFanCount_succ_of_not_fan D V q L (by omega) hfan
          rw [hfc_k2]
          by_contra! hfail
          set dTop := if IsCompleteFan D V q (L k) (L (k + 1)) then 1 else 0
          have hfc_top : fc (k + 1) = fc k + dTop := by
            dsimp only [dTop]
            by_cases hf : IsCompleteFan D V q (L k) (L (k + 1))
            · rw [ite_eq_left hf]; exact layerFanCount_succ_of_fan D V q L hk1 hf
            · rw [ite_eq_right hf, add_zero]; exact layerFanCount_succ_of_not_fan D V q L hk1 hf
          have hdTop_N : dTop = 1 → (L (k + 1)).card = q := by
            intro h1
            by_cases hf : IsCompleteFan D V q (L k) (L (k + 1))
            · exact hf.2.2.2.2.1
            · dsimp only [dTop] at h1; rw [ite_eq_right hf] at h1; omega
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
            nlinarith only [hq, hshift, this]
          have hsub_le_k : shift + fc k ≤ (q + 1) * k := by
            have : fc k ≤ k := by omega
            nlinarith only [hq, hshift, hk1, this]
          have hSk2 : ((Icc 1 (k + 2)).biUnion L).card = ((Icc 1 (k + 1)).biUnion L).card + (L (k + 2)).card :=
            hS_step (k + 1) (by omega) le_rfl
          have hSk1 : ((Icc 1 (k + 1)).biUnion L).card = U.card + N.card := hS_step k hk1 (by omega)
          have he : e ≤ q := by omega
          have hshort : (L (k + 2)).card + e < q + 1 := by omega
          have hNcard : N.card + x = (q + 1 - dTop) + e := by omega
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
            nlinarith only [hbig, hUle, he, hk2q, hq]
          have hN2q1 : N.card ≤ 2 * q + 1 := by omega
          have hnq : N.card ≤ q * q := by nlinarith only [hN2q1, hq]
          have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card = q + 1) := by
            by_cases hd1 : dTop = 1
            · left; rw [hdTop_N hd1, Nat.div_eq_of_lt (by omega)]; omega
            · by_cases he0 : e = 0
              · by_cases hNq : N.card ≤ q
                · left; rw [Nat.div_eq_of_lt (by omega)]; omega
                · right; exact ⟨he0, by omega⟩
              · left
                by_cases he1 : e = 1
                · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
                · have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
          set dL := q / 2
          have hshift_b := billSubdiag_rootStrat_le (d := dL) (dTop := dTop)
            (by dsimp only [dL]; omega) (by dsimp only [dL]; omega) he (by dsimp only [dTop]; split_ifs <;> omega)
            hdTop_N hNcard hNpos
          have hbill_le : x + billSubdiag q (q + 1) e N.card dL ≤ dL * dL + 1 := by
            have hdL_ge : 182 ≤ dL := by dsimp only [dL]; omega
            have hq_le : q ≤ 2 * dL + 1 := by dsimp only [dL]; omega
            have hZ : ((x + billSubdiag q (q + 1) e N.card dL : ℕ) : ℤ) ≤ ((dL * dL + 1 : ℕ) : ℤ) := by
              by_cases hm : dL + q + 2 ≤ dL * dL - e * e + 1
              · rw [max_eq_left hm] at hshift_b
                by_cases hed : e ≤ dL
                · have hsq : e * e ≤ dL * dL := Nat.mul_le_mul hed hed
                  have h1 : ((dL * dL - e * e + 1 : ℕ) : ℤ) = (dL : ℤ) * dL - (e : ℤ) * e + 1 := by
                    rw [Nat.cast_add, Nat.cast_sub hsq]; push_cast; ring
                  rw [h1] at hshift_b
                  have h2 : (e : ℤ) ≤ (e : ℤ) * e := by nlinarith only [Nat.zero_le e]
                  push_cast; linarith only [hshift_b, h2]
                · have : dL * dL - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
                  omega
              · rw [max_eq_right (by omega)] at hshift_b
                have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast he
                have hqZ : (q : ℤ) ≤ 2 * (dL : ℤ) + 1 := by exact_mod_cast hq_le
                have hdLZ : (182 : ℤ) ≤ (dL : ℤ) := by exact_mod_cast hdL_ge
                push_cast at hshift_b ⊢; nlinarith only [hshift_b, heZ, hqZ, hdLZ]
            exact_mod_cast hZ
          have hbud : U.card + billSubdiag q (q + 1) e N.card dL ≤ q * dL := by
            have hk_le : k ≤ q / 4 - 1 := by omega
            have hU_le : U.card ≤ (q + 1) * (q / 4 - 1) + x := by
              have := Nat.mul_le_mul_left (q + 1) hk_le; omega
            have hq4_ok : (q + 1) * (q / 4 - 1) + (dL * dL + 1) ≤ q * dL := by
              dsimp only [dL]
              let v := q / 4 - 91
              have hcases : q = 4 * v + 364 ∨ q = 4 * v + 365 ∨ q = 4 * v + 366 ∨ q = 4 * v + 367 := by
                dsimp only [v]; omega
              rcases hcases with hq' | hq' | hq' | hq'
              · rw [show q / 4 - 1 = v + 90 by omega, show q / 2 = 2 * v + 182 by omega, hq']
                have : (4 * v + 364) * (2 * v + 182) = (4 * v + 364 + 1) * (v + 90) + ((2 * v + 182) * (2 * v + 182) + 1) + (3 * v + 273) := by ring
                omega
              · rw [show q / 4 - 1 = v + 90 by omega, show q / 2 = 2 * v + 182 by omega, hq']
                have : (4 * v + 365) * (2 * v + 182) = (4 * v + 365 + 1) * (v + 90) + ((2 * v + 182) * (2 * v + 182) + 1) + (4 * v + 365) := by ring
                omega
              · rw [show q / 4 - 1 = v + 90 by omega, show q / 2 = 2 * v + 183 by omega, hq']
                have : (4 * v + 366) * (2 * v + 183) = (4 * v + 366 + 1) * (v + 90) + ((2 * v + 183) * (2 * v + 183) + 1) + (5 * v + 458) := by ring
                omega
              · rw [show q / 4 - 1 = v + 90 by omega, show q / 2 = 2 * v + 183 by omega, hq']
                have : (4 * v + 367) * (2 * v + 183) = (4 * v + 367 + 1) * (v + 90) + ((2 * v + 183) * (2 * v + 183) + 1) + (6 * v + 551) := by ring
                omega
            omega
          have hcontra := low_depth_noPairFan_layer_step free (by omega) hk1
            (fun i hi1 hik => sub i hi1 (by omega))
            (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
            (fun i hi1 hik => stepL i hi1 (by omega)) (fun v hv => (reg v hv).ge) hfan
            (by dsimp only [dL]; omega) (by dsimp only [dL]; omega) hNpos hnq hsafe_or hbud
          omega
        · -- High-depth `RelV` kill with `d = q / 4 + 1`, `t = 22`, `z = 18`!
          set d := q / 4 + 1
          set kmax := q - q / 2 - 2
          obtain ⟨hB, hC, hm1, hm2⟩ := rootStrat_moments_ge_364 hq
          have hkm : k ≤ kmax := by dsimp only [kmax]; omega
          have hB_k : d * (q - kmax - d) - 2 ≤ d * (q - k - d) - 2 :=
            Nat.sub_le_sub_right (Nat.mul_le_mul_left d (by omega)) 2
          have hC_k : d * (q - kmax) - d - q - 3 ≤ d * (q - k) - d - q - 3 :=
            Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right
              (Nat.mul_le_mul_left d (by omega)) d) q) 3
          have hp1_k : q * q * 22 * 22 * 21 * (q + 1) + 22 * q * (q + 1) * k * (3 * q + 4) +
              2 * (q + 1) * (q + 1) * k * k < 2 * q * q * 22 * 22 * (d * (q - k - d) - 2) := by
            have h1 : 22 * q * (q + 1) * k * (3 * q + 4) ≤ 22 * q * (q + 1) * kmax * (3 * q + 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkm)
            have h2 : 2 * (q + 1) * (q + 1) * k * k ≤ 2 * (q + 1) * (q + 1) * kmax * kmax := by
              have : k * k ≤ kmax * kmax := Nat.mul_le_mul hkm hkm
              calc 2 * (q + 1) * (q + 1) * k * k = 2 * (q + 1) * (q + 1) * (k * k) := by ring
                _ ≤ 2 * (q + 1) * (q + 1) * (kmax * kmax) := Nat.mul_le_mul_left _ this
                _ = 2 * (q + 1) * (q + 1) * kmax * kmax := by ring
            have h3 := Nat.mul_le_mul_left (2 * q * q * 22 * 22) hB_k
            dsimp only [d, kmax] at h1 h2 h3 ⊢; omega
          have hp2_k : q * 18 * 17 * (q + 1) + (q + 1) * k * (7 * q + 4) <
              2 * q * 18 * (d * (q - k) - d - q - 3) := by
            have h1 : (q + 1) * k * (7 * q + 4) ≤ (q + 1) * kmax * (7 * q + 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkm)
            have h2 := Nat.mul_le_mul_left (2 * q * 18) hC_k
            dsimp only [d, kmax] at h1 h2 ⊢; omega
          exact rootStrat_step_of_params (d := d) (t := 22) (z := 18) (by omega) free reg hk1 hsq hshift
            (fun i hi1 hik => sub i hi1 (by omega))
            (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
            (fun i hi1 hik => stepL i hi1 (by omega))
            (fun v hv s hs => hlow_pAlt v hv s (by omega)) hIH hL1ne hfan
            (by dsimp only [d]; omega) (by dsimp only [d]; omega) (by dsimp only [d]; omega) (by dsimp only [d]; omega)
            (by decide) (by omega) (by decide) (by omega)
            (hB.trans hB_k) (hC.trans hC_k) hp1_k hp2_k

/-! ### 3. `T₀`-Rooted Layer System & Grand Unconditional Non-Bi-Regular Closure (`364 ≤ q`) -/

/-- Iterative ball from a seed set `T₀` inside `(D, V)`. -/
private noncomputable def setBall (D : CH.Digraph) (V T₀ : Finset ℕ) : ℕ → Finset ℕ
  | 0 => T₀
  | m + 1 => by
      classical exact setBall D V T₀ m ∪ V.filter (fun y => ∃ x ∈ setBall D V T₀ m, D x y = true)

private theorem setBall_mono (D : CH.Digraph) (V T₀ : Finset ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    setBall D V T₀ m₁ ⊆ setBall D V T₀ m₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro x hx; unfold setBall; exact mem_union_left _ (ih hx)

private theorem setBall_sub {D : CH.Digraph} {V T₀ : Finset ℕ} (hT₀ : T₀ ⊆ V) :
    ∀ m, setBall D V T₀ m ⊆ V
  | 0 => hT₀
  | m + 1 => by
      classical exact union_subset (setBall_sub hT₀ m) (filter_subset _ V)

private theorem setBall_walk {D : CH.Digraph} {V T₀ : Finset ℕ} (hT₀ : T₀ ⊆ V) :
    ∀ m x, x ∈ setBall D V T₀ m → ∃ t ∈ T₀, ∃ l ≤ m, Walk D V t x l
  | 0, x, hx => ⟨x, hx, 0, le_rfl, .refl x⟩
  | m + 1, x, hx => by
      classical
      unfold setBall at hx
      rcases mem_union.mp hx with hprev | hnew
      · obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hT₀ m x hprev
        exact ⟨t, ht, l, by omega, wk⟩
      · obtain ⟨hxV, y, hy, hyx⟩ := mem_filter.mp hnew
        obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hT₀ m y hy
        exact ⟨t, ht, l + 1, by omega, wk.snoc hxV hyx⟩

/-- Disjoint BFS layers starting at `L_T 1 = T₀`, `L_T (m + 2) = setBall (m + 1) \ setBall m`. -/
private noncomputable def setLayer (D : CH.Digraph) (V T₀ : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => T₀
  | m + 2 => by classical exact setBall D V T₀ (m + 1) \ setBall D V T₀ m

private theorem biUnion_setLayer (D : CH.Digraph) (V T₀ : Finset ℕ) :
    ∀ s, 1 ≤ s → (Icc 1 s).biUnion (setLayer D V T₀) = setBall D V T₀ (s - 1) := by
  classical
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => simp [setLayer, setBall]
  | succ s hs ih =>
    have heq : Icc 1 (s + 1) = insert (s + 1) (Icc 1 s) := by ext i; simp only [mem_Icc, mem_insert]; omega
    rw [heq, biUnion_insert, ih]
    have hlayer : setLayer D V T₀ (s + 1) = setBall D V T₀ s \ setBall D V T₀ (s - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      rfl
    rw [hlayer, Nat.add_sub_cancel, sdiff_union_of_subset (setBall_mono D V T₀ (by omega))]

private theorem setLayer_disj (D : CH.Digraph) (V T₀ : Finset ℕ) :
    ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (setLayer D V T₀ i) (setLayer D V T₀ j) := by
  classical
  intro i j hi hj hne
  wlog hlt : i < j generalizing i j
  · exact (this j i hj hi hne.symm (by omega)).symm
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have hsub_i : setLayer D V T₀ i ⊆ setBall D V T₀ m := by
    have h1 : setLayer D V T₀ i ⊆ (Icc 1 i).biUnion (setLayer D V T₀) :=
      subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi, le_rfl⟩)
    rw [biUnion_setLayer D V T₀ i hi] at h1
    exact h1.trans (setBall_mono D V T₀ (by omega))
  exact disjoint_left.mpr fun x hxi hxj => (mem_sdiff.mp hxj).2 (hsub_i hxi)

private theorem setLayer_step {D : CH.Digraph} {V T₀ : Finset ℕ} :
    ∀ i, 1 ≤ i → ∀ v ∈ setLayer D V T₀ i,
      outN D V v ⊆ (Icc 1 (i + 1)).biUnion (setLayer D V T₀) := by
  classical
  intro i hi v hv y hy
  rw [biUnion_setLayer D V T₀ (i + 1) (by omega), Nat.add_sub_cancel]
  have hv_ball : v ∈ setBall D V T₀ (i - 1) := by
    rw [← biUnion_setLayer D V T₀ i hi]
    exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi, le_rfl⟩, hv⟩
  have hv_ball' : v ∈ setBall D V T₀ (i - 1) := hv_ball
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hv_ball'
  unfold setBall
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_outN.mp hy).1, v, hv_ball', (mem_outN.mp hy).2⟩)

private theorem walk_mono_digraph {D₁ D₂ : CH.Digraph} {W : Finset ℕ}
    (hsub : ∀ a b, D₁ a b = true → D₂ a b = true) :
    ∀ {u v m}, Walk D₁ W u v m → Walk D₂ W u v m
  | _, _, _, .refl u => .refl u
  | _, _, _, .step hv hxy w => .step hv (hsub _ _ hxy) (walk_mono_digraph hsub w)

/-- **THE GRAND UNCONDITIONAL ALL-LARGE-`q` NON-BI-REGULAR THEOREM (`364 ≤ q`):**
Every nonempty `q`-free `(q + 1)`-out-regular digraph (`364 ≤ q`, NO bi-regularity hypothesis!)
has strictly more than `q * (q + 1)` vertices (`CHdegAt q (q + 1)`). -/
theorem chdegAt_subdiag1_ge_364 {q : ℕ} (hq : 364 ≤ q) : CHdegAt q (q + 1) := by
  intro D V ne deg free
  classical
  -- Step 1: Reduce `q + 1 ≤ |outN|` to exact `(q + 1)`-out-regularity by thinning excess arcs!
  obtain ⟨D', hD'sub, reg', free'⟩ :
      ∃ D' : CH.Digraph, (∀ u v, D' u v = true → D u v = true) ∧
        (∀ v ∈ V, (outN D' V v).card = q + 1) ∧ QFree D' V q := by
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
    have hfree' : QFree D' V q := by
      intro u m hm1 hmq wk
      exact free u m hm1 hmq (walk_mono_digraph hsub wk)
    exact ⟨D', hsub, hreg, hfree'⟩
  -- Work inside the thinned exact `(q + 1)`-out-regular `q`-free digraph `(D', V)`!
  set b := q / 2
  set b_hi := q - b
  let fanN : Finset ℕ := V.filter (fun w => ∃ N T, IsCompleteFan D' V q N T ∧ w ∈ N)
  have hmem_fanN : ∀ {w N T}, IsCompleteFan D' V q N T → w ∈ N → w ∈ fanN := fun {_ N T} hfan hw =>
    mem_filter.mpr ⟨hfan.1 hw, N, T, hfan, hw⟩
  have hppos : ∀ v ∈ V, 0 < (puncture D' V v b).card := by
    intro v hv
    have h1 : q + 1 ≤ (puncture D' V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free' (by omega) hv, reg' v hv]
    have h2 : (puncture D' V v 1).card ≤ (puncture D' V v b).card := card_le_card (puncture_mono (by omega))
    omega
  refine ballWalk_fan_potential_chdegAt (D := D') (V := V) (fanN := fanN) (q := q)
    (by omega) ne free' hppos ?_ ?_
  · -- Non-fan vertices `v ∉ fanN`: instantiate `rootStrat_floor_ge_364` with `L = bfs D' V v`, `shift = 0`!
    intro v hv _
    set L := bfs D' V v
    have hL1 : q + 1 - 0 ≤ (L 1).card := by
      dsimp only [L]; rw [bfs_one_eq_outN free' (by omega) hv, reg' v hv]; omega
    have hL12 : 2 * (q + 1) - 0 - layerFanCount D' V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      have h1 : (L 1).card = q + 1 := by dsimp only [L]; rw [bfs_one_eq_outN free' (by omega) hv, reg' v hv]
      have h2 : (Icc 1 2).biUnion L = puncture D' V v 2 := rfl
      have hcard2 : (puncture D' V v 2).card = (L 1).card + (L 2).card := by
        rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
      rw [h2, hcard2]
      by_cases hf : IsCompleteFan D' V q (L 1) (L 2)
      · have hfc2 := layerFanCount_succ_of_fan D' V q L (s := 1) le_rfl hf
        rw [layerFanCount_one, Nat.zero_add] at hfc2
        rw [hfc2, hf.2.2.2.2.1]; omega
      · have hfc2 := layerFanCount_succ_of_not_fan D' V q L (s := 1) le_rfl hf
        rw [layerFanCount_one] at hfc2
        rw [hfc2]
        have hL2ge : q + 1 ≤ (L 2).card := by
          by_contra hlt
          have hlt' : (bfs D' V v 2).card < q + 1 := by dsimp only [L] at hlt; omega
          have hcf := (bfs2_lt_implies_completeFan (by omega) free' hv reg' hlt').1
          rw [← bfs_one_eq_outN free' (by omega) hv] at hcf
          exact hf hcf
        omega
    have hfloor := rootStrat_floor_ge_364 (L := L) (shift := 0) hq free' reg' (by decide)
      (fun i _ _ => bfs_sub hv i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
      (fun i hi1 hik x hx y hy => puncture_step (k := i) free' hv (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
      hL1 hL12
    set c := layerFanCount D' V q L b_hi
    have hc_le : c ≤ b_hi / 2 := layerFanCount_le_half D' V q L b_hi
    have hcb_le : layerFanCount D' V q L b ≤ c := by
      dsimp only [c, layerFanCount]
      refine card_le_card (filter_subset_filter _ ?_)
      intro i hi; exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩
    have hfb : (q + 1) * b - 0 - layerFanCount D' V q L b ≤ (puncture D' V v b).card :=
      hfloor b (by omega) (by omega)
    have hfhi : (q + 1) * b_hi - 0 - c ≤ (puncture D' V v b_hi).card :=
      hfloor b_hi (by omega) le_rfl
    let F := (Icc 1 (b_hi - 1)).filter (fun i => IsCompleteFan D' V q (L i) (L (i + 1)))
    have hFsub : F.biUnion L ⊆ puncture D' V v b ∩ fanN := by
      intro x hx
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hiI, hfan⟩ := mem_filter.mp hiF
      have hib : i ≤ b := by have := (mem_Icc.mp hiI).2; dsimp only [b, b_hi] at *; omega
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hiI).1, hib⟩, hxi⟩, hmem_fanN hfan hxi⟩
    have hFdisj : Set.PairwiseDisjoint (F : Set ℕ) L := fun i _ j _ hne => bfs_disj i j hne
    have hFcard : (F.biUnion L).card = (q + 1) * c := by
      rw [card_biUnion hFdisj]
      have hpt : ∀ i ∈ F, (L i).card = q + 1 := fun i hi => (mem_filter.mp hi).2.2.2.2.1
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, Nat.mul_comm]; rfl
    have hcap : (q + 1) * c ≤ (puncture D' V v b ∩ fanN).card := by
      rw [← hFcard]; exact card_le_card hFsub
    exact ⟨c, hc_le, hcap, by change (q + 1) * b - c ≤ (puncture D' V v b).card; omega,
      by change (q + 1) * b_hi - c ≤ (puncture D' V v b_hi).card; omega⟩
  · -- Fan vertices `w ∈ fanN`: instantiate `rootStrat_floor_ge_364` with `L = setLayer D' V T₀`, `shift = 1`!
    intro w _ hwf
    obtain ⟨hwV, N₀, T₀, hfan, hwN⟩ := mem_filter.mp hwf
    set L := setLayer D' V T₀
    have hL1 : q + 1 - 1 ≤ (L 1).card := by simp only [L, setLayer]; rw [hfan.2.2.2.2.1]; omega
    have hL12 : 2 * (q + 1) - 1 - layerFanCount D' V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      have hno : ¬ IsCompleteFan D' V q (L 1) (L 2) := fun hf => by
        have := hf.2.2.2.1; simp only [L, setLayer] at this; rw [hfan.2.2.2.2.1] at this; omega
      have hfc2 := layerFanCount_succ_of_not_fan D' V q L (s := 1) le_rfl hno
      rw [layerFanCount_one] at hfc2
      rw [hfc2, Nat.sub_zero, biUnion_setLayer D' V T₀ 2 (by decide)]
      obtain ⟨t0, ht0, hsink⟩ := exists_sink (q := q) (free'.mono_set hfan.2.1)
        (card_pos.mp (by rw [hfan.2.2.2.2.1]; omega)) (by rw [hfan.2.2.2.2.1])
      have hsub : T₀ ∪ outN D' V t0 ⊆ setBall D' V T₀ 1 := by
        refine union_subset (setBall_mono D' V T₀ (by decide : 0 ≤ 1)) ?_
        intro y hy; unfold setBall
        exact mem_union_right _ (mem_filter.mpr ⟨(mem_outN.mp hy).1, t0, ht0, (mem_outN.mp hy).2⟩)
      have hdisj_t : Disjoint T₀ (outN D' V t0) := disjoint_left.mpr fun y hyT hyo =>
        hsink y hyT (mem_outN.mp hyo).2
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj_t, hfan.2.2.2.2.1, reg' t0 (hfan.2.1 ht0)] at hc
      have h2q : 2 * (q + 1) = (q + 1) + (q + 1) := by ring
      change 2 * (q + 1) - 1 ≤ (setBall D' V T₀ 1).card
      omega
    have hfloor := rootStrat_floor_ge_364 (L := L) (shift := 1) hq free' reg' le_rfl
      (fun i hi1 _ => by
        have h1 : L i ⊆ (Icc 1 i).biUnion L := subset_biUnion_of_mem L (mem_Icc.mpr ⟨hi1, le_rfl⟩)
        rw [biUnion_setLayer D' V T₀ i hi1] at h1
        exact h1.trans (setBall_sub hfan.2.1 (i - 1)))
      (fun i j hi1 _ hj1 _ hne => setLayer_disj D' V T₀ i j hi1 hj1 hne)
      (fun i hi1 _ => setLayer_step i hi1) hL1 hL12
    have hball_disj_N : ∀ s, 1 ≤ s → s ≤ b_hi → Disjoint (setBall D' V T₀ (s - 1)) N₀ := by
      intro s hs1 hsb
      refine disjoint_left.mpr fun x hxb hxN => ?_
      obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hfan.2.1 (s - 1) x hxb
      exact completeFan_no_short_walk_T_to_N free' hfan ht hxN (by omega) wk
    have hball_sub_punc : ∀ s, 1 ≤ s → s ≤ b_hi → setBall D' V T₀ (s - 1) ⊆ puncture D' V w s := by
      intro s hs1 hsb x hxb
      have hx_notN : x ∉ N₀ := disjoint_left.mp (hball_disj_N s hs1 hsb) hxb
      have hx_ne_w : x ≠ w := fun he => hx_notN (he ▸ hwN)
      obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hfan.2.1 (s - 1) x hxb
      have hwt : D' w t = true := (mem_outN.mp ((hfan.2.2.2.2.2 w hwN).2 ht)).2
      have hball : x ∈ ball D' V w s :=
        mem_ball.mpr ⟨setBall_sub hfan.2.1 (s - 1) hxb, l + 1, by omega, .step (hfan.2.1 ht) hwt wk⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
      exact hball.resolve_left hx_ne_w
    let cycNext : ℕ → ℕ := fun u =>
      if h : ∃ y, outN D' N₀ u = {y} then Classical.choose h else u
    have hcyc_step : ∀ u ∈ N₀, cycNext u ∈ N₀ ∧ D' u (cycNext u) = true := by
      intro u hu
      have hex : ∃ y, outN D' N₀ u = {y} := card_eq_one.mp (hfan.2.2.2.2.2 u hu).1
      dsimp only [cycNext]; rw [dite_eq_left hex]
      have hspec : outN D' N₀ u = {Classical.choose hex} := Classical.choose_spec hex
      have hmem : Classical.choose hex ∈ outN D' N₀ u := by
        have : Classical.choose hex ∈ ({Classical.choose hex} : Finset ℕ) := mem_singleton_self _
        rwa [← hspec] at this
      exact mem_outN.mp hmem
    have hcyc_walk : ∀ m u, u ∈ N₀ → cycNext^[m] u ∈ N₀ ∧ Walk D' V u (cycNext^[m] u) m := by
      intro m
      induction m with
      | zero => intro u hu; exact ⟨hu, .refl u⟩
      | succ m ih =>
        intro u hu
        rw [Function.iterate_succ_apply]
        obtain ⟨h1N, h1a⟩ := hcyc_step u hu
        obtain ⟨hmN, hmw⟩ := ih (cycNext u) h1N
        exact ⟨hmN, .step (hfan.1 h1N) h1a hmw⟩
    have hcyc_inj : ∀ s, s ≤ b_hi → Set.InjOn (fun i => cycNext^[i] w) (Icc 1 s : Set ℕ) := by
      intro s hsb i hi j hj heq
      by_contra hne
      have hlt_kill : ∀ a b', a ∈ (Icc 1 s : Set ℕ) → b' ∈ (Icc 1 s : Set ℕ) →
          a < b' → cycNext^[a] w = cycNext^[b'] w → False := by
        intro a b' _ hb' hab hab_eq
        have hdiff : cycNext^[b' - a] (cycNext^[a] w) = cycNext^[a] w := by
          rw [← Function.iterate_add_apply, show b' - a + a = b' by omega]; exact hab_eq.symm
        have haN : cycNext^[a] w ∈ N₀ := (hcyc_walk a w hwN).1
        have hwk := (hcyc_walk (b' - a) (cycNext^[a] w) haN).2
        rw [hdiff] at hwk
        have hb'_le := (mem_Icc.mp hb').2
        exact free' (cycNext^[a] w) (b' - a) (by omega) (by omega) hwk
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_kill i j hi hj hlt heq
      · exact hlt_kill j i hj hi hgt heq.symm
    have hcyc_sub : ∀ s, 1 ≤ s → s ≤ b_hi →
        (Icc 1 s).image (fun i => cycNext^[i] w) ⊆ puncture D' V w s ∩ N₀ := by
      intro s hs1 hsb x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hi1, his⟩ := mem_Icc.mp hi
      obtain ⟨hiN, hiw⟩ := hcyc_walk i w hwN
      have hne_w : cycNext^[i] w ≠ w := by
        intro he; rw [he] at hiw; exact free' w i hi1 (by omega) hiw
      have hball : cycNext^[i] w ∈ ball D' V w s := mem_ball.mpr ⟨hfan.1 hiN, i, his, hiw⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
      exact mem_inter.mpr ⟨hball.resolve_left hne_w, hiN⟩
    have hpunc_ge : ∀ s, 1 ≤ s → s ≤ b_hi →
        s + (setBall D' V T₀ (s - 1)).card ≤ (puncture D' V w s).card := by
      intro s hs1 hsb
      let C := (Icc 1 s).image (fun i => cycNext^[i] w)
      have hCcard : C.card = s := by
        rw [card_image_of_injOn (hcyc_inj s hsb), Nat.card_Icc]; omega
      have hdisj_CB : Disjoint C (setBall D' V T₀ (s - 1)) :=
        (hball_disj_N s hs1 hsb).symm.mono_left fun x hx => (mem_inter.mp (hcyc_sub s hs1 hsb hx)).2
      have hsub : C ∪ setBall D' V T₀ (s - 1) ⊆ puncture D' V w s :=
        union_subset (fun x hx => (mem_inter.mp (hcyc_sub s hs1 hsb hx)).1) (hball_sub_punc s hs1 hsb)
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj_CB, hCcard] at hc; exact hc
    set c := layerFanCount D' V q L b_hi
    have hc_le : c ≤ b_hi / 2 := layerFanCount_le_half D' V q L b_hi
    have hcb_le : layerFanCount D' V q L b ≤ c := by
      dsimp only [c, layerFanCount]
      refine card_le_card (filter_subset_filter _ ?_)
      intro i hi; exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩
    have hfb := hfloor b (by omega) (by omega)
    rw [biUnion_setLayer D' V T₀ b (by omega)] at hfb
    have hfhi := hfloor b_hi (by omega) le_rfl
    rw [biUnion_setLayer D' V T₀ b_hi (by omega)] at hfhi
    have hpb := hpunc_ge b (by omega) (by omega)
    have hphi := hpunc_ge b_hi (by omega) le_rfl
    let Cb := (Icc 1 b).image (fun i => cycNext^[i] w)
    let F := (Icc 1 (b_hi - 1)).filter (fun i => IsCompleteFan D' V q (L i) (L (i + 1)))
    have hCb_sub : Cb ⊆ puncture D' V w b ∩ fanN := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp (hcyc_sub b (by omega) (by omega) hx)).1,
        hmem_fanN hfan (mem_inter.mp (hcyc_sub b (by omega) (by omega) hx)).2⟩
    have hF_sub_ball : F.biUnion L ⊆ setBall D' V T₀ (b - 1) := by
      intro x hx
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hiI, _⟩ := mem_filter.mp hiF
      have hib : i ≤ b := by have := (mem_Icc.mp hiI).2; dsimp only [b, b_hi] at *; omega
      rw [← biUnion_setLayer D' V T₀ b (by omega)]
      exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hiI).1, hib⟩, hxi⟩
    have hF_sub : F.biUnion L ⊆ puncture D' V w b ∩ fanN := fun x hx => by
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨hball_sub_punc b (by omega) (by omega) (hF_sub_ball hx),
        hmem_fanN (mem_filter.mp hiF).2 hxi⟩
    have hdisj_CF : Disjoint Cb (F.biUnion L) :=
      (hball_disj_N b (by omega) (by omega)).symm.mono
        (fun x hx => (mem_inter.mp (hcyc_sub b (by omega) (by omega) hx)).2) hF_sub_ball
    have hCb_card : Cb.card = b := by
      rw [card_image_of_injOn (hcyc_inj b (by omega)), Nat.card_Icc]; omega
    have hFdisj : Set.PairwiseDisjoint (F : Set ℕ) L := fun i hi j hj hne =>
      setLayer_disj D' V T₀ i j (mem_Icc.mp (mem_filter.mp hi).1).1
        (mem_Icc.mp (mem_filter.mp hj).1).1 hne
    have hFcard : (F.biUnion L).card = (q + 1) * c := by
      rw [card_biUnion hFdisj]
      have hpt : ∀ i ∈ F, (L i).card = q + 1 := fun i hi => (mem_filter.mp hi).2.2.2.2.1
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, Nat.mul_comm]; rfl
    have hcap := card_le_card (union_subset hCb_sub hF_sub)
    rw [card_union_of_disjoint hdisj_CF, hCb_card, hFcard] at hcap
    have hb_ge : 182 ≤ b := by dsimp only [b]; omega
    have hbhi_ge : 182 ≤ b_hi := by dsimp only [b, b_hi]; omega
    have hbhi_le_q : b_hi ≤ q := by dsimp only [b_hi]; omega
    have hc_le' : c ≤ b_hi := by omega
    have hgb : (q + 1) * b + (b - 1) - c ≤ (puncture D' V w b).card := by
      have : 1 + c ≤ (q + 1) * b := by nlinarith only [hq, hb_ge, hbhi_le_q, hc_le']
      omega
    have hghi : (q + 1) * b_hi + (b_hi - 1) - c ≤ (puncture D' V w b_hi).card := by
      have : 1 + c ≤ (q + 1) * b_hi := by nlinarith only [hq, hbhi_ge, hbhi_le_q, hc_le']
      omega
    exact ⟨c, hc_le, hcap, hgb, hghi⟩

end LeanCH.Subdiagonal
