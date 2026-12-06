import checkpoints.shen_extension.WeightedHompeAndLichiardopolClosure
import checkpoints.shen_extension.Strike11FlatAndQ3Closure
import checkpoints.shen_extension.WeightedSDExactAlgebraicLaws
import checkpoints.shen_extension.CHFamilyWorklist

/-!
# Unconditional `q = 3` Weighted Independence-3 ("Proof From The Book") &
# Universal All-`q` Centered-Inverse (`C⁻¹ ≥ 0`) Endpoint Laws (`WeightedQ3IndepAndEndpointLaws.lean`, Module #32)

Zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
formalization of Strike 13's breakthroughs:

## Headline Results
1. **Unconditional `q = 3` Weighted Independence-3 (`weighted_indep3_q3_of_not_smallRow`):**
   For EVERY `D : CH.Digraph` and EVERY `V : Finset ℕ`:
   `QFree D V 3 → ¬WeightedSD.SmallRow 3 D V → HasIndepSet D V 3`!
   *(ZERO flatness, ZERO `SmallerSmallRow` precondition, ZERO degree bound!)*
   - Step A (`outN_is_tournament_of_no_outN_subset`): under `QFree 3`, `¬HasIndepSet 3`, `2 ≤ |V|`,
     and `no_outN_subset`, every `outN D V v` is a tournament.
   - Step B (`card_ge_one_plus_three_outdeg_of_antichain`): applying Step A to `D` and `Dʳᵉᵛ` yields
     `1 + 3 * (outN D V v).card ≤ V.card` for EVERY `v ∈ V` (and `1 + 3 * (inN D V x).card ≤ V.card`).
   - Step C (`smallRow_q3_of_no_indep3`): strong induction on `|V|` + `strict_pair_of_proper_smallRow`
     + 3-line sum-of-rows pigeonhole gives `SmallRow 3 D V`!
2. **Unified ALL-`3 ≤ q` Weighted Hompe (`weighted_indep_succ_half_all_q_of_not_smallRow`):**
   Unifies Theorem 1 with Module #28 across **ALL `3 ≤ q`**:
   `3 ≤ q → QFree D V q → ¬WeightedSD.SmallRow q D V → HasIndepSet D V ((q + 1) / 2 + 1)`!
   Plus full `CHGraphFamilies` + `ch_family_split_result` catalog witnesses firing across ALL 16
   open Capstone leaves WITHOUT needing any `q = 3` vs `4 ≤ q` split!
3. **Universal All-`q` Centered-Inverse (`C⁻¹ = (I + q A - J)⁻¹ ≥ 0`) & Schur Laws:**
   - `schur_equalizer_vec_formula`: `(B_v 1)_i = x_i - (x_v / B_{vv}) B_{iv}`
   - `centered_inv_step_identities`: `q A C⁻¹ = I + (1/(c - 1)) 1 pᵀ - C⁻¹` & `q C⁻¹ A = I + (1/(c - 1)) w 1ᵀ - C⁻¹`
   - `centered_inv_entry_box_bounds`: `0 ≤ (C⁻¹)_{ij} ≤ min(w_i, p_j) / (c - 1)` for `i ≠ j` and
     `(C⁻¹)_{ii} ≤ 1 + min(w_i, p_i) / (c - 1)`
   - `centered_inv_trace_sandwich`: `-w·p / (c(c - 1)) ≤ tr(B) ≤ |V| + (1 - w·p / c) / (c - 1)`
   - `qfree_centered_inv_trace_law`: `tr(C⁻¹) - (-q)^q tr(A^q C⁻¹) = |V| + (w·p - (-q)^q pᵀ A^q w) / (c(c - 1))`
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.WeightedQ3IndepAndEndpointLaws

open Finset Matrix BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open Closure.ShortestCycleWeights IndependenceAndGirthCatalog
open HompeAndKernelShellBridge HompeAllQIndependenceClosure
open WeightedHompeAndLichiardopolClosure Closure.Strike11FlatAndQ3Closure
open Closure.WeightedSDExactAlgebraicLaws
open scoped Matrix

private theorem eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

private theorem qfree3_no_cycle3 {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V 3)
    {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : D a b = true) (hbc : D b c = true) (hca : D c a = true) : False :=
  free a 3 (by decide) le_rfl (Walk.step hb hab (Walk.step hc hbc (Walk.step ha hca (Walk.refl a))))

/-- Any 3 distinct pairwise non-adjacent vertices in `V` yield `HasIndepSet D V 3`. -/
private theorem hasIndepSet_three_of_triple {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V 3) {x y z : ℕ}
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxy : D x y ≠ true) (hnyx : D y x ≠ true)
    (hnxz : D x z ≠ true) (hnzx : D z x ≠ true)
    (hnyz : D y z ≠ true) (hnzy : D z y ≠ true) :
    HasIndepSet D V 3 := by
  have hxx : D x x = false := eq_false_of_ne_true (loopfree free (by decide) hx)
  have hyy : D y y = false := eq_false_of_ne_true (loopfree free (by decide) hy)
  have hzz : D z z = false := eq_false_of_ne_true (loopfree free (by decide) hz)
  refine ⟨{x, y, z}, ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu'
    · exact hx
    · rcases mem_insert.mp hu' with rfl | hu''
      · exact hy
      · rw [mem_singleton.mp hu'']; exact hz
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact hxx
    · rcases mem_insert.mp hb' with rfl | hb''
      · exact eq_false_of_ne_true hnxy
      · rw [mem_singleton.mp hb'']; exact eq_false_of_ne_true hnxz
    · rcases mem_insert.mp ha' with rfl | ha''
      · exact eq_false_of_ne_true hnyx
      · rw [mem_singleton.mp ha'']; exact eq_false_of_ne_true hnzx
    · rcases mem_insert.mp ha' with rfl | ha'' <;> rcases mem_insert.mp hb' with rfl | hb''
      · exact hyy
      · rw [mem_singleton.mp hb'']; exact eq_false_of_ne_true hnyz
      · rw [mem_singleton.mp ha'']; exact eq_false_of_ne_true hnzy
      · rw [mem_singleton.mp ha'', mem_singleton.mp hb'']; exact hzz
  · rw [card_insert_of_notMem (by simp [hxy, hxz]), card_insert_of_notMem (by simp [hyz]), card_singleton]

/-- Under `QFree D V 3` and `¬HasIndepSet D V 3`, if `u ∈ V` is non-adjacent to every vertex in `S ⊆ V`,
then `S` is a tournament! -/
private theorem tournament_of_common_nonadj {D : CH.Digraph} {V S : Finset ℕ} {u : ℕ}
    (free : QFree D V 3) (hno3 : ¬HasIndepSet D V 3) (huV : u ∈ V) (hSV : S ⊆ V)
    (hnonadj : ∀ x ∈ S, x ≠ u ∧ D u x ≠ true ∧ D x u ≠ true) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = true ∨ D y x = true := by
  intro x hx y hy hxy
  by_contra hboth
  push Not at hboth
  have hux := hnonadj x hx
  have huy := hnonadj y hy
  exact hno3 (hasIndepSet_three_of_triple free huV (hSV hx) (hSV hy)
    hux.1.symm huy.1.symm hxy hux.2.1 hux.2.2 huy.2.1 huy.2.2 hboth.1 hboth.2)

/-! ### 1. Step A — Local Out-Tournament Lemma (`outN_is_tournament_of_no_outN_subset`) -/

section BookProofQ3

/-- **Step A (`outN_is_tournament_of_no_outN_subset`):**
under `QFree D V 3`, `¬HasIndepSet D V 3`, `2 ≤ V.card`, and `no_outN_subset`,
for EVERY `v ∈ V`, `outN D V v` is a tournament! -/
theorem outN_is_tournament_of_no_outN_subset {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V 3) (hno3 : ¬HasIndepSet D V 3) (hcard2 : 2 ≤ V.card)
    (hHout : ∀ u ∈ V, ∀ w ∈ V, u ≠ w → ¬(outN D V u ⊆ outN D V w))
    {v : ℕ} (hv : v ∈ V) :
    ∀ a₁ ∈ outN D V v, ∀ a₂ ∈ outN D V v, a₁ ≠ a₂ → D a₁ a₂ = true ∨ D a₂ a₁ = true := by
  classical
  -- Step 1: Every x ∈ V has nonempty outN
  have hout_ne : ∀ x ∈ V, (outN D V x).Nonempty := by
    intro x hx
    obtain ⟨y, hyV, hxy⟩ := exists_mem_ne (by omega : 1 < V.card) x
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hHout x hx y hyV hxy.symm (by rw [hemp]; exact empty_subset _)
  let A := outN D V v
  let B := inN D V v
  let C := V \ insert v (A ∪ B)
  have hAV : A ⊆ V := outN_subset
  have hBV : B ⊆ V := fun x hx => (mem_inN.mp hx).1
  have hCV : C ⊆ V := sdiff_subset
  have hC_nonadj_v : ∀ c ∈ C, c ≠ v ∧ D v c ≠ true ∧ D c v ≠ true := by
    intro c hc
    obtain ⟨hcV, hnot⟩ := mem_sdiff.mp hc
    refine ⟨fun heq => hnot (by rw [heq]; exact mem_insert_self _ _),
      fun hvc => hnot (mem_insert_of_mem (mem_union_left _ (mem_outN.mpr ⟨hcV, hvc⟩))),
      fun hcv => hnot (mem_insert_of_mem (mem_union_right _ (mem_inN.mpr ⟨hcV, hcv⟩)))⟩
  have hA_no_B : ∀ a ∈ A, ∀ b ∈ B, D a b ≠ true := fun a ha b hb hab =>
    qfree3_no_cycle3 free hv (hAV ha) (hBV hb) (mem_outN.mp ha).2 hab (mem_inN.mp hb).2
  have hA_no_v : ∀ a ∈ A, D a v ≠ true := fun a ha hav =>
    digonfree free (by decide) hv (hAV ha) (mem_outN.mp ha).2 hav
  have hA_hits_C : ∀ a ∈ A, ∃ c ∈ C, D a c = true := by
    intro a ha
    have haV : a ∈ V := hAV ha
    have hav_ne : a ≠ v := fun heq => loopfree free (by decide) hv (heq ▸ (mem_outN.mp ha).2)
    by_contra hnone
    push Not at hnone
    apply hHout a haV v hv hav_ne
    intro z hz
    obtain ⟨hzV, haz⟩ := mem_outN.mp hz
    by_contra hzA
    have hzv : z ≠ v := fun heq => hA_no_v a ha (heq ▸ haz)
    have hzB : z ∉ B := fun hb => hA_no_B a ha z hb haz
    have hzC : z ∈ C := mem_sdiff.mpr ⟨hzV, fun hins => by
      rcases mem_insert.mp hins with rfl | hAB
      · exact hzv rfl
      · rcases mem_union.mp hAB with hA' | hB'
        · exact hzA hA'
        · exact hzB hB'⟩
    exact hnone z hzC haz
  have hAne : A.Nonempty := hout_ne v hv
  have hCne : C.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨c, hc, _⟩ := hA_hits_C a ha
    exact ⟨c, hc⟩
  -- Step 3: C is a 3-free tournament with unique sink c_r, and outN c_r ⊆ B
  have hC_tourn : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D x y = true ∨ D y x = true :=
    tournament_of_common_nonadj free hno3 hv hCV hC_nonadj_v
  obtain ⟨cr, hcrC, hcr_sink, hcr_in⟩ := tournament_sink free hCV hCne hC_tourn
  have hcrV : cr ∈ V := hCV hcrC
  have hcr_no_A : ∀ a ∈ A, D cr a ≠ true := by
    intro a ha hcra
    obtain ⟨c', hc'C, hac'⟩ := hA_hits_C a ha
    by_cases hceq : c' = cr
    · rw [hceq] at hac'
      exact digonfree free (by decide) hcrV (hAV ha) hcra hac'
    · exact qfree3_no_cycle3 free hcrV (hAV ha) (hCV hc'C) hcra hac' (hcr_in c' hc'C hceq)
  have hcr_out_B : outN D V cr ⊆ B := by
    intro u hu
    obtain ⟨huV, hcru⟩ := mem_outN.mp hu
    by_contra huB
    by_cases huv : u = v
    · exact (hC_nonadj_v cr hcrC).2.2 (huv ▸ hcru)
    · by_cases huA : u ∈ A
      · exact hcr_no_A u huA hcru
      · have huC : u ∈ C := mem_sdiff.mpr ⟨huV, fun hins => by
          rcases mem_insert.mp hins with rfl | hAB
          · exact huv rfl
          · rcases mem_union.mp hAB with h1 | h2
            · exact huA h1
            · exact huB h2⟩
        exact hcr_sink u huC hcru
  obtain ⟨b, hb_outcr⟩ := hout_ne cr hcrV
  have hbB : b ∈ B := hcr_out_B hb_outcr
  have hbV : b ∈ V := hBV hbB
  have hcrb : D cr b = true := (mem_outN.mp hb_outcr).2
  have hbv : D b v = true := (mem_inN.mp hbB).2
  -- Step 4: Partition A = A1 ⊔ A0 where A1 = A ∩ inN cr, A0 = A \ inN cr
  let A1 := A ∩ inN D V cr
  let A0 := A \ inN D V cr
  have hA1_sub : A1 ⊆ A := inter_subset_left
  have hA0_sub : A0 ⊆ A := sdiff_subset
  have hA0_nonadj_cr : ∀ a ∈ A0, a ≠ cr ∧ D cr a ≠ true ∧ D a cr ≠ true := by
    intro a ha
    have haA : a ∈ A := hA0_sub ha
    have hnot_in : a ∉ inN D V cr := (mem_sdiff.mp ha).2
    refine ⟨fun heq => (hC_nonadj_v cr hcrC).2.1 (heq ▸ (mem_outN.mp haA).2), hcr_no_A a haA, ?_⟩
    intro hacr; exact hnot_in (mem_inN.mpr ⟨hAV haA, hacr⟩)
  have hA0_tourn : ∀ x ∈ A0, ∀ y ∈ A0, x ≠ y → D x y = true ∨ D y x = true :=
    tournament_of_common_nonadj free hno3 hcrV (hA0_sub.trans hAV) hA0_nonadj_cr
  have hA1_nonadj_b : ∀ a ∈ A1, a ≠ b ∧ D b a ≠ true ∧ D a b ≠ true := by
    intro a ha
    have haA : a ∈ A := hA1_sub ha
    have hacr : D a cr = true := (mem_inN.mp (mem_inter.mp ha).2).2
    refine ⟨fun heq => digonfree free (by decide) hv hbV (heq ▸ (mem_outN.mp haA).2) hbv,
      fun hba => qfree3_no_cycle3 free (hAV haA) hcrV hbV hacr hcrb hba,
      hA_no_B a haA b hbB⟩
  have hA1_tourn : ∀ x ∈ A1, ∀ y ∈ A1, x ≠ y → D x y = true ∨ D y x = true :=
    tournament_of_common_nonadj free hno3 hbV (hA1_sub.trans hAV) hA1_nonadj_b
  -- Helper: any a ∈ A1 and a' ∈ A0 cannot be non-adjacent!
  have hno_cross_nonadj : ∀ a₁ ∈ A1, ∀ a₂' ∈ A0, D a₁ a₂' = true ∨ D a₂' a₁ = true := by
    intro a₁ ha₁A1 a₂' ha₂'A0
    by_contra hnonadj_pair
    push Not at hnonadj_pair
    have ha₁A : a₁ ∈ A := hA1_sub ha₁A1
    have ha₁V : a₁ ∈ V := hAV ha₁A
    have ha₁cr : D a₁ cr = true := (mem_inN.mp (mem_inter.mp ha₁A1).2).2
    have hb_nonadj_a₁ := hA1_nonadj_b a₁ ha₁A1
    -- Step 5: S0 = {y ∈ A0 : a₁ ≁ y}, pick its sink a₂
    let S0 := A0.filter (fun y => D a₁ y = false ∧ D y a₁ = false)
    have hS0_sub_A0 : S0 ⊆ A0 := filter_subset _ _
    have hS0_ne : S0.Nonempty :=
      ⟨a₂', mem_filter.mpr ⟨ha₂'A0, eq_false_of_ne_true hnonadj_pair.1, eq_false_of_ne_true hnonadj_pair.2⟩⟩
    have hS0_tourn : ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → D x y = true ∨ D y x = true :=
      fun x hx y hy hxy => hA0_tourn x (hS0_sub_A0 hx) y (hS0_sub_A0 hy) hxy
    obtain ⟨a₂, ha₂S0, ha₂_sink, ha₂_in⟩ := tournament_sink free (hS0_sub_A0.trans (hA0_sub.trans hAV)) hS0_ne hS0_tourn
    have ha₂A0 : a₂ ∈ A0 := hS0_sub_A0 ha₂S0
    have ha₂A : a₂ ∈ A := hA0_sub ha₂A0
    have ha₂V : a₂ ∈ V := hAV ha₂A
    have ha₁a₂_f : D a₁ a₂ = false := (mem_filter.mp ha₂S0).2.1
    have ha₂a₁_f : D a₂ a₁ = false := (mem_filter.mp ha₂S0).2.2
    have ha₁_ne_a₂ : a₁ ≠ a₂ := fun heq => (hA0_nonadj_cr a₂ ha₂A0).2.2 (heq ▸ ha₁cr)
    -- Every y ∈ S0 has b → y (else {b, a₁, y} is indep 3-set)
    have hb_to_S0 : ∀ y ∈ S0, D b y = true := by
      intro y hyS0
      have hyA : y ∈ A := hA0_sub (hS0_sub_A0 hyS0)
      have hyV : y ∈ V := hAV hyA
      have hy_ne_b : y ≠ b := fun heq => digonfree free (by decide) hv hbV (heq ▸ (mem_outN.mp hyA).2) hbv
      have hy_ne_a₁ : y ≠ a₁ := fun heq => (hA0_nonadj_cr y (hS0_sub_A0 hyS0)).2.2 (heq ▸ ha₁cr)
      by_contra hby
      exact hno3 (hasIndepSet_three_of_triple free hbV ha₁V hyV
        hb_nonadj_a₁.1.symm hy_ne_b.symm hy_ne_a₁.symm
        hb_nonadj_a₁.2.1 hb_nonadj_a₁.2.2 hby (hA_no_B y hyA b hbB)
        (by rw [(mem_filter.mp hyS0).2.1]; decide) (by rw [(mem_filter.mp hyS0).2.2]; decide))
    have hba₂ : D b a₂ = true := hb_to_S0 a₂ ha₂S0
    -- Step 6: C2 = outN a₂ ∩ C, pick its sink cstar
    let C2 := outN D V a₂ ∩ C
    have hC2_sub_C : C2 ⊆ C := inter_subset_right
    have hC2_ne : C2.Nonempty := by
      obtain ⟨c, hcC, ha₂c⟩ := hA_hits_C a₂ ha₂A
      exact ⟨c, mem_inter.mpr ⟨mem_outN.mpr ⟨hCV hcC, ha₂c⟩, hcC⟩⟩
    have hC2_tourn : ∀ x ∈ C2, ∀ y ∈ C2, x ≠ y → D x y = true ∨ D y x = true :=
      fun x hx y hy hxy => hC_tourn x (hC2_sub_C hx) y (hC2_sub_C hy) hxy
    obtain ⟨cstar, hcsC2, hcs_sink, _⟩ := tournament_sink free (hC2_sub_C.trans hCV) hC2_ne hC2_tourn
    have hcsC : cstar ∈ C := hC2_sub_C hcsC2
    have hcsV : cstar ∈ V := hCV hcsC
    have ha₂cs : D a₂ cstar = true := (mem_outN.mp (mem_inter.mp hcsC2).1).2
    have hcs_ne_cr : cstar ≠ cr := fun heq => (hA0_nonadj_cr a₂ ha₂A0).2.2 (heq ▸ ha₂cs)
    have hcs_cr : D cstar cr = true := hcr_in cstar hcsC hcs_ne_cr
    have hcs_ne_b : cstar ≠ b := fun heq => digonfree free (by decide) hcsV hcrV hcs_cr (heq ▸ hcrb)
    have hb_no_cs : D b cstar ≠ true := fun h => qfree3_no_cycle3 free hcsV hcrV hbV hcs_cr hcrb h
    have hcs_no_b : D cstar b ≠ true := fun h => qfree3_no_cycle3 free hbV ha₂V hcsV hba₂ ha₂cs h
    have ha₁_ne_cs : a₁ ≠ cstar := fun heq => (hC_nonadj_v cstar hcsC).2.1 (heq ▸ (mem_outN.mp ha₁A).2)
    have hcs_adj_a₁ : D a₁ cstar = true ∨ D cstar a₁ = true := by
      by_contra hboth
      push Not at hboth
      exact hno3 (hasIndepSet_three_of_triple free hbV ha₁V hcsV
        hb_nonadj_a₁.1.symm hcs_ne_b.symm ha₁_ne_cs
        hb_nonadj_a₁.2.1 hb_nonadj_a₁.2.2 hb_no_cs hcs_no_b hboth.1 hboth.2)
    -- Step 7 & 8: Case 1 (a₁ → cstar) vs Case 2 (cstar → a₁)
    rcases hcs_adj_a₁ with ha₁cs | hcsa₁
    · -- Case 1: outN cstar ⊆ outN a₁ contradicts hHout
      apply hHout cstar hcsV a₁ ha₁V ha₁_ne_cs.symm
      intro u hu
      obtain ⟨huV, hcsu⟩ := mem_outN.mp hu
      have hu_ne_v : u ≠ v := fun heq => (hC_nonadj_v cstar hcsC).2.2 (heq ▸ hcsu)
      have hu_no_a₁ : D u a₁ ≠ true := fun h => qfree3_no_cycle3 free ha₁V hcsV huV ha₁cs hcsu h
      have hu_no_a₂ : D u a₂ ≠ true := fun h => qfree3_no_cycle3 free ha₂V hcsV huV ha₂cs hcsu h
      have hu_ne_a₁ : u ≠ a₁ := fun heq => digonfree free (by decide) ha₁V hcsV ha₁cs (heq ▸ hcsu)
      have hu_ne_a₂ : u ≠ a₂ := fun heq => digonfree free (by decide) ha₂V hcsV ha₂cs (heq ▸ hcsu)
      refine mem_outN.mpr ⟨huV, ?_⟩
      by_cases huB : u ∈ B
      · exfalso
        exact hno3 (hasIndepSet_three_of_triple free huV ha₁V ha₂V
          hu_ne_a₁ hu_ne_a₂ ha₁_ne_a₂
          hu_no_a₁ (hA_no_B a₁ ha₁A u huB) hu_no_a₂ (hA_no_B a₂ ha₂A u huB)
          (by rw [ha₁a₂_f]; decide) (by rw [ha₂a₁_f]; decide))
      · by_cases huC : u ∈ C
        · have ha₂_no_u : D a₂ u ≠ true := fun ha₂u =>
            hcs_sink u (mem_inter.mpr ⟨mem_outN.mpr ⟨huV, ha₂u⟩, huC⟩) hcsu
          by_contra ha₁u
          exact hno3 (hasIndepSet_three_of_triple free huV ha₁V ha₂V
            hu_ne_a₁ hu_ne_a₂ ha₁_ne_a₂
            hu_no_a₁ ha₁u hu_no_a₂ ha₂_no_u
            (by rw [ha₁a₂_f]; decide) (by rw [ha₂a₁_f]; decide))
        · have huA : u ∈ A := by
            by_contra huNotA
            have huC' : u ∈ C := mem_sdiff.mpr ⟨huV, fun hins => by
              rcases mem_insert.mp hins with rfl | hAB
              · exact hu_ne_v rfl
              · rcases mem_union.mp hAB with h1 | h2
                · exact huNotA h1
                · exact huB h2⟩
            exact huC huC'
          by_contra ha₁u
          have hu_ne_b : u ≠ b := fun heq => digonfree free (by decide) hv hbV (heq ▸ (mem_outN.mp huA).2) hbv
          have hbu : D b u = true := by
            by_contra hnbu
            exact hno3 (hasIndepSet_three_of_triple free hbV ha₁V huV
              hb_nonadj_a₁.1.symm hu_ne_b.symm hu_ne_a₁.symm
              hb_nonadj_a₁.2.1 hb_nonadj_a₁.2.2 hnbu (hA_no_B u huA b hbB) ha₁u hu_no_a₁)
          have hu_not_incr : u ∉ inN D V cr := fun hincr =>
            qfree3_no_cycle3 free huV hcrV hbV (mem_inN.mp hincr).2 hcrb hbu
          have huS0 : u ∈ S0 :=
            mem_filter.mpr ⟨mem_sdiff.mpr ⟨huA, hu_not_incr⟩, eq_false_of_ne_true ha₁u, eq_false_of_ne_true hu_no_a₁⟩
          exact hu_no_a₂ (ha₂_in u huS0 hu_ne_a₂)
    · -- Case 2: cstar → a₁
      let KnoB := (outN D V a₁ ∩ C.erase cr).filter (fun c => Disjoint (outN D V c) B)
      by_cases hK : KnoB.Nonempty
      · -- Subcase 2A: pick unique sink chat of KnoB, show outN chat ⊆ outN a₁
        have hK_sub_C : KnoB ⊆ C := (filter_subset _ _).trans (inter_subset_right.trans (erase_subset cr C))
        have hK_tourn : ∀ x ∈ KnoB, ∀ y ∈ KnoB, x ≠ y → D x y = true ∨ D y x = true :=
          fun x hx y hy hxy => hC_tourn x (hK_sub_C hx) y (hK_sub_C hy) hxy
        obtain ⟨chat, hchK, hch_sink, _⟩ := tournament_sink free (hK_sub_C.trans hCV) hK hK_tourn
        have hch_mem := mem_filter.mp hchK
        have hch_inter := mem_inter.mp hch_mem.1
        have ha₁ch : D a₁ chat = true := (mem_outN.mp hch_inter.1).2
        have hch_ne_cr : chat ≠ cr := (mem_erase.mp hch_inter.2).1
        have hchC : chat ∈ C := (mem_erase.mp hch_inter.2).2
        have hchV : chat ∈ V := hCV hchC
        have hch_disjB : Disjoint (outN D V chat) B := hch_mem.2
        have hch_ne_a₁ : chat ≠ a₁ := fun heq => loopfree free (by decide) ha₁V (heq ▸ ha₁ch)
        have hcs_ne_ch : cstar ≠ chat := fun heq =>
          digonfree free (by decide) hcsV ha₁V hcsa₁ (heq ▸ ha₁ch)
        have hcs_ch : D cstar chat = true :=
          (hC_tourn cstar hcsC chat hchC hcs_ne_ch).resolve_right
            fun h => qfree3_no_cycle3 free ha₁V hchV hcsV ha₁ch h hcsa₁
        apply hHout chat hchV a₁ ha₁V hch_ne_a₁
        intro u hu
        obtain ⟨huV, hchu⟩ := mem_outN.mp hu
        have hu_ne_v : u ≠ v := fun heq => (hC_nonadj_v chat hchC).2.2 (heq ▸ hchu)
        have hu_not_B : u ∉ B := disjoint_left.mp hch_disjB hu
        have hu_no_a₁ : D u a₁ ≠ true := fun h => qfree3_no_cycle3 free ha₁V hchV huV ha₁ch hchu h
        have hu_ne_a₁ : u ≠ a₁ := fun heq => digonfree free (by decide) ha₁V hchV ha₁ch (heq ▸ hchu)
        refine mem_outN.mpr ⟨huV, ?_⟩
        by_cases huC : u ∈ C
        · by_cases hucr : u = cr
          · rw [hucr]; exact ha₁cr
          · by_contra ha₁u
            have hucr_arc : D u cr = true := hcr_in u huC hucr
            have hu_ne_b : u ≠ b := fun heq => digonfree free (by decide) huV hcrV hucr_arc (heq ▸ hcrb)
            have hb_no_u : D b u ≠ true := fun h => qfree3_no_cycle3 free huV hcrV hbV hucr_arc hcrb h
            have hub : D u b = true := by
              by_contra hnub
              exact hno3 (hasIndepSet_three_of_triple free hbV ha₁V huV
                hb_nonadj_a₁.1.symm hu_ne_b.symm hu_ne_a₁.symm
                hb_nonadj_a₁.2.1 hb_nonadj_a₁.2.2 hb_no_u hnub ha₁u hu_no_a₁)
            have ha₂_no_u : D a₂ u ≠ true := fun h => qfree3_no_cycle3 free hbV ha₂V huV hba₂ h hub
            have hu_ne_a₂ : u ≠ a₂ := fun heq => (hC_nonadj_v u huC).2.1 (heq ▸ (mem_outN.mp ha₂A).2)
            have hua₂ : D u a₂ = true := by
              by_contra hnua₂
              exact hno3 (hasIndepSet_three_of_triple free huV ha₁V ha₂V
                hu_ne_a₁ hu_ne_a₂ ha₁_ne_a₂
                hu_no_a₁ ha₁u hnua₂ ha₂_no_u
                (by rw [ha₁a₂_f]; decide) (by rw [ha₂a₁_f]; decide))
            have hcs_ne_u : cstar ≠ u := fun heq =>
              digonfree free (by decide) ha₂V hcsV ha₂cs (heq ▸ hua₂)
            have hcsu : D cstar u = true :=
              (hC_tourn cstar hcsC u huC hcs_ne_u).resolve_right
                fun h => qfree3_no_cycle3 free hcsV hchV huV hcs_ch hchu h
            exact qfree3_no_cycle3 free ha₂V hcsV huV ha₂cs hcsu hua₂
        · have huA : u ∈ A := by
            by_contra huNotA
            have huC' : u ∈ C := mem_sdiff.mpr ⟨huV, fun hins => by
              rcases mem_insert.mp hins with rfl | hAB
              · exact hu_ne_v rfl
              · rcases mem_union.mp hAB with h1 | h2
                · exact huNotA h1
                · exact hu_not_B h2⟩
            exact huC huC'
          by_contra ha₁u
          have hu_ne_b : u ≠ b := fun heq => digonfree free (by decide) hv hbV (heq ▸ (mem_outN.mp huA).2) hbv
          have hbu : D b u = true := by
            by_contra hnbu
            exact hno3 (hasIndepSet_three_of_triple free hbV ha₁V huV
              hb_nonadj_a₁.1.symm hu_ne_b.symm hu_ne_a₁.symm
              hb_nonadj_a₁.2.1 hb_nonadj_a₁.2.2 hnbu (hA_no_B u huA b hbB) ha₁u hu_no_a₁)
          have hu_no_cr : D u cr ≠ true := fun h => qfree3_no_cycle3 free huV hcrV hbV h hcrb hbu
          obtain ⟨cu, hcuC, hucu⟩ := hA_hits_C u huA
          have hcuV : cu ∈ V := hCV hcuC
          have hcu_ne_cr : cu ≠ cr := fun heq => hu_no_cr (heq ▸ hucu)
          have hcucr : D cu cr = true := hcr_in cu hcuC hcu_ne_cr
          have hch_ne_cu : chat ≠ cu := fun heq => digonfree free (by decide) hchV huV hchu (heq ▸ hucu)
          have hchcu : D chat cu = true :=
            (hC_tourn chat hchC cu hcuC hch_ne_cu).resolve_right
              fun h => qfree3_no_cycle3 free hchV huV hcuV hchu hucu h
          have hcu_no_a₁ : D cu a₁ ≠ true := fun h => qfree3_no_cycle3 free ha₁V hchV hcuV ha₁ch hchcu h
          have ha₁cu : D a₁ cu = true := by
            by_contra hna₁cu
            have hcu_ne_b : cu ≠ b := fun heq => digonfree free (by decide) hcuV hcrV hcucr (heq ▸ hcrb)
            have hcu_ne_a₁ : cu ≠ a₁ := fun heq => (hC_nonadj_v cu hcuC).2.1 (heq ▸ (mem_outN.mp ha₁A).2)
            have hb_no_cu : D b cu ≠ true := fun h => qfree3_no_cycle3 free hcuV hcrV hbV hcucr hcrb h
            have hcub : D cu b = true := by
              by_contra hncub
              exact hno3 (hasIndepSet_three_of_triple free hbV ha₁V hcuV
                hb_nonadj_a₁.1.symm hcu_ne_b.symm hcu_ne_a₁.symm
                hb_nonadj_a₁.2.1 hb_nonadj_a₁.2.2 hb_no_cu hncub hna₁cu hcu_no_a₁)
            exact qfree3_no_cycle3 free hbV huV hcuV hbu hucu hcub
          have hcu_not_K : cu ∉ KnoB := fun hcuK => hch_sink cu hcuK hchcu
          have hcu_hits_B : ¬Disjoint (outN D V cu) B := fun hdisj =>
            hcu_not_K (mem_filter.mpr ⟨mem_inter.mpr ⟨mem_outN.mpr ⟨hcuV, ha₁cu⟩, mem_erase.mpr ⟨hcu_ne_cr, hcuC⟩⟩, hdisj⟩)
          rw [Finset.not_disjoint_iff] at hcu_hits_B
          obtain ⟨w', hw'_outcu, hw'B⟩ := hcu_hits_B
          have hw'V : w' ∈ V := hBV hw'B
          have hcuw' : D cu w' = true := (mem_outN.mp hw'_outcu).2
          have hw'_ne_a₁ : w' ≠ a₁ := fun heq => digonfree free (by decide) ha₁V hcuV ha₁cu (heq ▸ hcuw')
          have hw'_ne_u : w' ≠ u := fun heq => digonfree free (by decide) huV hcuV hucu (heq ▸ hcuw')
          have hw'_no_a₁ : D w' a₁ ≠ true := fun h => qfree3_no_cycle3 free ha₁V hcuV hw'V ha₁cu hcuw' h
          have hw'_no_u : D w' u ≠ true := fun h => qfree3_no_cycle3 free huV hcuV hw'V hucu hcuw' h
          exact hno3 (hasIndepSet_three_of_triple free hw'V ha₁V huV
            hw'_ne_a₁ hw'_ne_u hu_ne_a₁.symm
            hw'_no_a₁ (hA_no_B a₁ ha₁A w' hw'B) hw'_no_u (hA_no_B u huA w' hw'B) ha₁u hu_no_a₁)
      · -- Subcase 2B: KnoB = ∅ ⇒ outN a₁ ⊆ outN cstar contradicts hHout
        rw [not_nonempty_iff_eq_empty] at hK
        apply hHout a₁ ha₁V cstar hcsV ha₁_ne_cs
        intro z hz
        obtain ⟨hzV, ha₁z⟩ := mem_outN.mp hz
        have hz_ne_v : z ≠ v := fun heq => hA_no_v a₁ ha₁A (heq ▸ ha₁z)
        have hz_not_B : z ∉ B := fun hzB => hA_no_B a₁ ha₁A z hzB ha₁z
        have hz_no_cs : D z cstar ≠ true := fun h => qfree3_no_cycle3 free hcsV ha₁V hzV hcsa₁ ha₁z h
        have hz_ne_cs : z ≠ cstar := fun heq => digonfree free (by decide) hcsV ha₁V hcsa₁ (heq ▸ ha₁z)
        refine mem_outN.mpr ⟨hzV, ?_⟩
        by_cases hzC : z ∈ C
        · exact (hC_tourn cstar hcsC z hzC hz_ne_cs.symm).resolve_right hz_no_cs
        · have hzA : z ∈ A := by
            by_contra hzNotA
            have hzC' : z ∈ C := mem_sdiff.mpr ⟨hzV, fun hins => by
              rcases mem_insert.mp hins with rfl | hAB
              · exact hz_ne_v rfl
              · rcases mem_union.mp hAB with h1 | h2
                · exact hzNotA h1
                · exact hz_not_B h2⟩
            exact hzC hzC'
          by_cases hzA1 : z ∈ A1
          · have hb_nonadj_z := hA1_nonadj_b z hzA1
            by_contra hcsz
            exact hno3 (hasIndepSet_three_of_triple free hbV hzV hcsV
              hb_nonadj_z.1.symm hcs_ne_b.symm hz_ne_cs
              hb_nonadj_z.2.1 hb_nonadj_z.2.2 hb_no_cs hcs_no_b hz_no_cs hcsz)
          · have hzA0 : z ∈ A0 := mem_sdiff.mpr ⟨hzA, fun hin => hzA1 (mem_inter.mpr ⟨hzA, hin⟩)⟩
            by_contra hcsz
            obtain ⟨cz, hczC, hzcz⟩ := hA_hits_C z hzA
            have hczV : cz ∈ V := hCV hczC
            have hcz_ne_cr : cz ≠ cr := fun heq => (hA0_nonadj_cr z hzA0).2.2 (heq ▸ hzcz)
            have hczcr : D cz cr = true := hcr_in cz hczC hcz_ne_cr
            by_cases ha₁cz : D a₁ cz = true
            · have hcz_hits_B : ¬Disjoint (outN D V cz) B := fun hdisj => by
                have hmem : cz ∈ KnoB :=
                  mem_filter.mpr ⟨mem_inter.mpr ⟨mem_outN.mpr ⟨hczV, ha₁cz⟩, mem_erase.mpr ⟨hcz_ne_cr, hczC⟩⟩, hdisj⟩
                rw [hK] at hmem; exact notMem_empty cz hmem
              rw [Finset.not_disjoint_iff] at hcz_hits_B
              obtain ⟨w', hw'_outcz, hw'B⟩ := hcz_hits_B
              have hw'V : w' ∈ V := hBV hw'B
              have hczw' : D cz w' = true := (mem_outN.mp hw'_outcz).2
              have hcz_ne_cs : cz ≠ cstar := fun heq => hz_no_cs (heq ▸ hzcz)
              have hcs_cz : D cstar cz = true :=
                (hC_tourn cstar hcsC cz hczC hcz_ne_cs.symm).resolve_right
                  fun h => qfree3_no_cycle3 free ha₁V hczV hcsV ha₁cz h hcsa₁
              have hw'_ne_a₁ : w' ≠ a₁ := fun heq => digonfree free (by decide) ha₁V hczV ha₁cz (heq ▸ hczw')
              have hw'_no_a₁ : D w' a₁ ≠ true := fun h => qfree3_no_cycle3 free ha₁V hczV hw'V ha₁cz hczw' h
              have hw'_ne_a₂ : w' ≠ a₂ := fun heq => digonfree free (by decide) hv hw'V (heq ▸ (mem_outN.mp ha₂A).2) (mem_inN.mp hw'B).2
              have hw'a₂ : D w' a₂ = true := by
                by_contra hnw'a₂
                exact hno3 (hasIndepSet_three_of_triple free hw'V ha₁V ha₂V
                  hw'_ne_a₁ hw'_ne_a₂ ha₁_ne_a₂
                  hw'_no_a₁ (hA_no_B a₁ ha₁A w' hw'B) hnw'a₂ (hA_no_B a₂ ha₂A w' hw'B)
                  (by rw [ha₁a₂_f]; decide) (by rw [ha₂a₁_f]; decide))
              have hcs_no_w' : D cstar w' ≠ true := fun h => qfree3_no_cycle3 free hw'V ha₂V hcsV hw'a₂ ha₂cs h
              have hw'_no_cs : D w' cstar ≠ true := fun h => qfree3_no_cycle3 free hcsV hczV hw'V hcs_cz hczw' h
              have hw'_ne_cs : w' ≠ cstar := fun heq => digonfree free (by decide) hcsV hczV hcs_cz (heq ▸ hczw')
              have hw'_ne_z : w' ≠ z := fun heq => digonfree free (by decide) hzV hczV hzcz (heq ▸ hczw')
              have hw'_no_z : D w' z ≠ true := fun h => qfree3_no_cycle3 free hzV hczV hw'V hzcz hczw' h
              exact hno3 (hasIndepSet_three_of_triple free hw'V hcsV hzV
                hw'_ne_cs hw'_ne_z hz_ne_cs.symm
                hw'_no_cs hcs_no_w' hw'_no_z (hA_no_B z hzA w' hw'B) hcsz hz_no_cs)
            · have hcz_no_a₁ : D cz a₁ ≠ true := fun h => qfree3_no_cycle3 free ha₁V hzV hczV ha₁z hzcz h
              have hcz_ne_b : cz ≠ b := fun heq => digonfree free (by decide) hczV hcrV hczcr (heq ▸ hcrb)
              have hcz_ne_a₁ : cz ≠ a₁ := fun heq => (hC_nonadj_v cz hczC).2.1 (heq ▸ (mem_outN.mp ha₁A).2)
              have hb_no_cz : D b cz ≠ true := fun h => qfree3_no_cycle3 free hczV hcrV hbV hczcr hcrb h
              have hczb : D cz b = true := by
                by_contra hnczb
                exact hno3 (hasIndepSet_three_of_triple free hbV ha₁V hczV
                  hb_nonadj_a₁.1.symm hcz_ne_b.symm hcz_ne_a₁.symm
                  hb_nonadj_a₁.2.1 hb_nonadj_a₁.2.2 hb_no_cz hnczb ha₁cz hcz_no_a₁)
              have hb_no_z : D b z ≠ true := fun h => qfree3_no_cycle3 free hbV hzV hczV h hzcz hczb
              have hz_ne_b : z ≠ b := fun heq => digonfree free (by decide) hv hbV (heq ▸ (mem_outN.mp hzA).2) hbv
              exact hno3 (hasIndepSet_three_of_triple free hbV hcsV hzV
                hcs_ne_b.symm hz_ne_b.symm hz_ne_cs.symm
                hb_no_cs hcs_no_b hb_no_z (hA_no_B z hzA b hbB) hcsz hz_no_cs)
  -- Finish Step A: A = A1 ⊔ A0, both tournaments, and no cross non-adjacency!
  intro a₁ ha₁ a₂ ha₂ hne
  by_cases h1 : a₁ ∈ A1 <;> by_cases h2 : a₂ ∈ A1
  · exact hA1_tourn a₁ h1 a₂ h2 hne
  · exact hno_cross_nonadj a₁ h1 a₂ (mem_sdiff.mpr ⟨ha₂, fun hin => h2 (mem_inter.mpr ⟨ha₂, hin⟩)⟩)
  · exact (hno_cross_nonadj a₂ h2 a₁ (mem_sdiff.mpr ⟨ha₁, fun hin => h1 (mem_inter.mpr ⟨ha₁, hin⟩)⟩)).symm
  · exact hA0_tourn a₁ (mem_sdiff.mpr ⟨ha₁, fun hin => h1 (mem_inter.mpr ⟨ha₁, hin⟩)⟩)
      a₂ (mem_sdiff.mpr ⟨ha₂, fun hin => h2 (mem_inter.mpr ⟨ha₂, hin⟩)⟩) hne

/-! ### 2. Step B — Universal Degree Cap `1 + 3 * |outN(v)| ≤ |V|` -/

/-- **Step B (`card_ge_one_plus_three_outdeg_of_antichain`):**
under `QFree D V 3`, `¬HasIndepSet D V 3`, `2 ≤ V.card`, `no_outN_subset`, and `no_inN_subset`,
EVERY `v ∈ V` satisfies **`1 + 3 * (outN D V v).card ≤ V.card`**! -/
theorem card_ge_one_plus_three_outdeg_of_antichain {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V 3) (hno3 : ¬HasIndepSet D V 3) (hcard2 : 2 ≤ V.card)
    (hHout : ∀ u ∈ V, ∀ w ∈ V, u ≠ w → ¬(outN D V u ⊆ outN D V w))
    (hHin : ∀ u ∈ V, ∀ w ∈ V, u ≠ w → ¬(inN D V u ⊆ inN D V w))
    {v : ℕ} (hv : v ∈ V) :
    1 + 3 * (outN D V v).card ≤ V.card := by
  classical
  have hout_tourn : ∀ x ∈ V, ∀ y₁ ∈ outN D V x, ∀ y₂ ∈ outN D V x, y₁ ≠ y₂ →
      D y₁ y₂ = true ∨ D y₂ y₁ = true :=
    fun _ hx => outN_is_tournament_of_no_outN_subset free hno3 hcard2 hHout hx
  have hno3_rev : ¬HasIndepSet (fun x y => D y x) V 3 := by
    rintro ⟨I, ⟨hIV, hind⟩, hcard⟩
    exact hno3 ⟨I, ⟨hIV, fun a ha b hb => hind b hb a ha⟩, hcard⟩
  have hHout_rev : ∀ u ∈ V, ∀ w ∈ V, u ≠ w →
      ¬(outN (fun x y => D y x) V u ⊆ outN (fun x y => D y x) V w) := by
    intro u hu w hw hne hsub
    apply hHin u hu w hw hne
    intro z hz
    have hz' : z ∈ outN (fun x y => D y x) V u := mem_outN.mpr (mem_inN.mp hz)
    exact mem_inN.mpr (mem_outN.mp (hsub hz'))
  have hin_tourn : ∀ x ∈ V, ∀ y₁ ∈ inN D V x, ∀ y₂ ∈ inN D V x, y₁ ≠ y₂ →
      D y₁ y₂ = true ∨ D y₂ y₁ = true := by
    intro x hx y₁ hy₁ y₂ hy₂ hne
    have h1 : y₁ ∈ outN (fun a b => D b a) V x := mem_outN.mpr (mem_inN.mp hy₁)
    have h2 : y₂ ∈ outN (fun a b => D b a) V x := mem_outN.mpr (mem_inN.mp hy₂)
    exact (outN_is_tournament_of_no_outN_subset free.reverse hno3_rev hcard2 hHout_rev hx y₁ h1 y₂ h2 hne).symm
  let A := outN D V v
  let B := inN D V v
  let C := V \ insert v (A ∪ B)
  have hAV : A ⊆ V := outN_subset
  have hBV : B ⊆ V := fun x hx => (mem_inN.mp hx).1
  have hCV : C ⊆ V := sdiff_subset
  -- Partition cardinality: V.card = 1 + A.card + B.card + C.card
  have hv_not_AB : v ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with hA | hB
    · exact loopfree free (by decide) hv (mem_outN.mp hA).2
    · exact loopfree free (by decide) hv (mem_inN.mp hB).2
  have hdisj_AB : Disjoint A B := disjoint_left.mpr fun x hxA hxB =>
    digonfree free (by decide) hv (hAV hxA) (mem_outN.mp hxA).2 (mem_inN.mp hxB).2
  have hV_split : V.card = 1 + A.card + B.card + C.card := by
    have hsub : insert v (A ∪ B) ⊆ V := insert_subset hv (union_subset hAV hBV)
    have h1 : C.card + (insert v (A ∪ B)).card = V.card := card_sdiff_add_card_eq_card hsub
    rw [card_insert_of_notMem hv_not_AB, card_union_of_disjoint hdisj_AB] at h1
    omega
  -- Non-adjacency between v and C
  have hC_nonadj_v : ∀ c ∈ C, c ≠ v ∧ D v c ≠ true ∧ D c v ≠ true := by
    intro c hc
    obtain ⟨hcV, hnot⟩ := mem_sdiff.mp hc
    refine ⟨fun heq => hnot (by rw [heq]; exact mem_insert_self _ _),
      fun hvc => hnot (mem_insert_of_mem (mem_union_left _ (mem_outN.mpr ⟨hcV, hvc⟩))),
      fun hcv => hnot (mem_insert_of_mem (mem_union_right _ (mem_inN.mpr ⟨hcV, hcv⟩)))⟩
  -- 1. C ↛ A, 2. B ↛ C, plus A ↛ B and A ↛ v
  have hC_no_A : ∀ c ∈ C, ∀ a ∈ A, D c a ≠ true := by
    intro c hc a ha hca
    have hcv := hC_nonadj_v c hc
    have ht := hin_tourn a (hAV ha) v (mem_inN.mpr ⟨hv, (mem_outN.mp ha).2⟩) c (mem_inN.mpr ⟨hCV hc, hca⟩) hcv.1.symm
    exact ht.elim hcv.2.1 hcv.2.2
  have hB_no_C : ∀ b ∈ B, ∀ c ∈ C, D b c ≠ true := by
    intro b hb c hc hbc
    have hcv := hC_nonadj_v c hc
    have ht := hout_tourn b (hBV hb) v (mem_outN.mpr ⟨hv, (mem_inN.mp hb).2⟩) c (mem_outN.mpr ⟨hCV hc, hbc⟩) hcv.1.symm
    exact ht.elim hcv.2.1 hcv.2.2
  have hA_no_B : ∀ a ∈ A, ∀ b ∈ B, D a b ≠ true := fun a ha b hb hab =>
    qfree3_no_cycle3 free hv (hAV ha) (hBV hb) (mem_outN.mp ha).2 hab (mem_inN.mp hb).2
  have hA_no_v : ∀ a ∈ A, D a v ≠ true := fun a ha hav =>
    digonfree free (by decide) hv (hAV ha) (mem_outN.mp ha).2 hav
  -- Nonempty A, B, C
  have hAne : A.Nonempty := by
    obtain ⟨y, hyV, hvy⟩ := exists_mem_ne (by omega : 1 < V.card) v
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hHout v hv y hyV hvy.symm (by change A ⊆ outN D V y; rw [hemp]; exact empty_subset _)
  have hA_hits_C : ∀ a ∈ A, ∃ c ∈ C, D a c = true := by
    intro a ha
    have haV := hAV ha
    have hav : a ≠ v := fun heq => loopfree free (by decide) hv (heq ▸ (mem_outN.mp ha).2)
    by_contra hnone; push Not at hnone
    apply hHout a haV v hv hav
    intro z hz; obtain ⟨hzV, haz⟩ := mem_outN.mp hz
    by_contra hzA
    have hzC : z ∈ C := mem_sdiff.mpr ⟨hzV, fun hins => by
      rcases mem_insert.mp hins with rfl | hAB
      · exact hA_no_v a ha haz
      · rcases mem_union.mp hAB with h1 | h2
        · exact hzA h1
        · exact hA_no_B a ha z h2 haz⟩
    exact hnone z hzC haz
  have hCne : C.Nonempty := by
    obtain ⟨a, ha⟩ := hAne; obtain ⟨c, hc, _⟩ := hA_hits_C a ha; exact ⟨c, hc⟩
  -- 3. Topological linear chains for A, C, B
  have hA_tourn := hout_tourn v hv
  have hB_tourn := hin_tourn v hv
  have hC_tourn := tournament_of_common_nonadj free hno3 hv hCV hC_nonadj_v
  obtain ⟨lA, hlA_nd, hlA_len, hlA_mem, hlA_adj⟩ := tournament_linear_chain free hAV hA_tourn
  obtain ⟨lC, hlC_nd, hlC_len, hlC_mem, hlC_adj⟩ := tournament_linear_chain free hCV hC_tourn
  obtain ⟨lB, hlB_nd, hlB_len, hlB_mem, hlB_adj⟩ := tournament_linear_chain free hBV hB_tourn
  -- 4. Prefix law A → C: strictly increasing r(i) = (outN (lA[i]) ∩ C).card
  let r : ℕ → ℕ := fun i => if hi : i < lA.length then (outN D V lA[i] ∩ C).card else 0
  have hA_prefix : ∀ (i : ℕ) (hi : i < lA.length) (j k : ℕ) (hj : j < lC.length) (hk : k < lC.length),
      j < k → D lA[i] lC[k] = true → D lA[i] lC[j] = true := by
    intro i hi j k hj hk hjk hik
    have haiA : lA[i] ∈ A := (hlA_mem _).mp (List.getElem_mem hi)
    have hcjC : lC[j] ∈ C := (hlC_mem _).mp (List.getElem_mem hj)
    have hckC : lC[k] ∈ C := (hlC_mem _).mp (List.getElem_mem hk)
    have hne : lA[i] ≠ lC[j] := fun heq => (hC_nonadj_v lC[j] hcjC).2.1 (heq ▸ (mem_outN.mp haiA).2)
    have ht := hin_tourn lC[k] (hCV hckC) lA[i] (mem_inN.mpr ⟨hAV haiA, hik⟩)
      lC[j] (mem_inN.mpr ⟨hCV hcjC, hlC_adj j k hj hk hjk⟩) hne
    exact ht.resolve_right (hC_no_A lC[j] hcjC lA[i] haiA)
  -- Prefix cardinality comparison: if (outN a1 ∩ C).card ≤ (outN a2 ∩ C).card then (outN a1 ∩ C) ⊆ (outN a2 ∩ C)!
  have hA_prefix_sub : ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < lA.length) (hi₂ : i₂ < lA.length),
      (outN D V lA[i₁] ∩ C).card ≤ (outN D V lA[i₂] ∩ C).card →
      outN D V lA[i₁] ∩ C ⊆ outN D V lA[i₂] ∩ C := by
    intro i₁ i₂ hi₁ hi₂ hle
    by_contra hnsub
    rw [Finset.not_subset] at hnsub
    obtain ⟨x, hx1, hx2⟩ := hnsub
    have hxC : x ∈ C := (mem_inter.mp hx1).2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hlC_mem x).mpr hxC)
    have hi₁k : D lA[i₁] lC[k] = true := (mem_outN.mp (mem_inter.mp hx1).1).2
    have hni₂k : D lA[i₂] lC[k] ≠ true := fun h => hx2 (mem_inter.mpr ⟨mem_outN.mpr ⟨hCV hxC, h⟩, hxC⟩)
    -- Every y ∈ outN lA[i₂] ∩ C has index j < k (else j ≥ k gives lA[i₂] → lC[k]), hence y ∈ (outN lA[i₁] ∩ C).erase lC[k]!
    have hssub : outN D V lA[i₂] ∩ C ⊆ (outN D V lA[i₁] ∩ C).erase lC[k] := by
      intro y hy
      have hyC : y ∈ C := (mem_inter.mp hy).2
      have hi₂y : D lA[i₂] y = true := (mem_outN.mp (mem_inter.mp hy).1).2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hlC_mem y).mpr hyC)
      have hjk : j < k := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hkj
        · exact hni₂k hi₂y
        · exact hni₂k (hA_prefix i₂ hi₂ k j hk hj hkj hi₂y)
      have hne : lC[j] ≠ lC[k] := fun heq => by
        have := (List.Nodup.getElem_inj_iff hlC_nd).mp heq; omega
      exact mem_erase.mpr ⟨hne, mem_inter.mpr ⟨mem_outN.mpr ⟨hCV hyC, hA_prefix i₁ hi₁ j k hj hk hjk hi₁k⟩, hyC⟩⟩
    have hc := card_le_card hssub
    rw [card_erase_of_mem hx1] at hc
    have hpos : 0 < (outN D V lA[i₁] ∩ C).card := card_pos.mpr ⟨lC[k], hx1⟩
    omega
  have hr_strict : ∀ (i : ℕ) (hi1 : i + 1 < lA.length), r i < r (i + 1) := by
    intro i hi1
    have hi : i < lA.length := by omega
    simp only [r, hi, hi1, ↓reduceDIte]
    by_contra hge
    have hle := not_lt.mp hge
    have hCsub := hA_prefix_sub (i + 1) i hi1 hi hle
    have haiA : lA[i] ∈ A := (hlA_mem _).mp (List.getElem_mem hi)
    have hai1A : lA[i + 1] ∈ A := (hlA_mem _).mp (List.getElem_mem hi1)
    have hne : lA[i + 1] ≠ lA[i] := fun heq => by
      have := (List.Nodup.getElem_inj_iff hlA_nd).mp heq; omega
    apply hHout lA[i + 1] (hAV hai1A) lA[i] (hAV haiA) hne
    intro z hz
    obtain ⟨hzV, hi1z⟩ := mem_outN.mp hz
    by_cases hzC : z ∈ C
    · exact (mem_inter.mp (hCsub (mem_inter.mpr ⟨hz, hzC⟩))).1
    · have hzA : z ∈ A := by
        by_contra hzNotA
        have hzC' : z ∈ C := mem_sdiff.mpr ⟨hzV, fun hins => by
          rcases mem_insert.mp hins with rfl | hAB
          · exact hA_no_v lA[i + 1] hai1A hi1z
          · rcases mem_union.mp hAB with h1 | h2
            · exact hzNotA h1
            · exact hA_no_B lA[i + 1] hai1A z h2 hi1z⟩
        exact hzC hzC'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hlA_mem z).mpr hzA)
      have hj_gt : i + 1 < j := by
        rcases lt_trichotomy (i + 1) j with hlt | rfl | hgt
        · exact hlt
        · exact (loopfree free (by decide) (hAV hai1A) hi1z).elim
        · exact (digonfree free (by decide) (hAV hzA) (hAV hai1A) (hlA_adj j (i + 1) hj hi1 hgt) hi1z).elim
      exact mem_outN.mpr ⟨hzV, hlA_adj i j hi hj (by omega)⟩
  have hr_ge : ∀ i < lA.length, i + 1 ≤ r i := by
    intro i
    induction i with
    | zero =>
      intro h0
      simp only [r, h0, ↓reduceDIte]
      obtain ⟨c, hcC, hac⟩ := hA_hits_C lA[0] ((hlA_mem _).mp (List.getElem_mem h0))
      exact card_pos.mpr ⟨c, mem_inter.mpr ⟨mem_outN.mpr ⟨hCV hcC, hac⟩, hcC⟩⟩
    | succ k ih =>
      intro hk1
      have h1 := ih (by omega)
      have h2 := hr_strict k hk1
      omega
  have hd_le_f : A.card ≤ C.card := by
    have hApos : 0 < lA.length := by rw [hlA_len]; exact card_pos.mpr hAne
    have hi_last : lA.length - 1 < lA.length := by omega
    have hlast := hr_ge (lA.length - 1) hi_last
    have hleC : r (lA.length - 1) ≤ C.card := by
      simp only [r, hi_last, ↓reduceDIte]
      exact card_le_card inter_subset_right
    have h1 := hlast.trans hleC
    omega
  -- 5. Prefix law C → B: strictly increasing s(i) = (outN (lC[i]) ∩ B).card
  let s : ℕ → ℕ := fun i => if hi : i < lC.length then (outN D V lC[i] ∩ B).card else 0
  have hC_prefix : ∀ (i : ℕ) (hi : i < lC.length) (j k : ℕ) (hj : j < lB.length) (hk : k < lB.length),
      j < k → D lC[i] lB[k] = true → D lC[i] lB[j] = true := by
    intro i hi j k hj hk hjk hik
    have hciC : lC[i] ∈ C := (hlC_mem _).mp (List.getElem_mem hi)
    have hbjB : lB[j] ∈ B := (hlB_mem _).mp (List.getElem_mem hj)
    have hbkB : lB[k] ∈ B := (hlB_mem _).mp (List.getElem_mem hk)
    have hne : lC[i] ≠ lB[j] := fun heq => (hC_nonadj_v lC[i] hciC).2.2 (heq ▸ (mem_inN.mp hbjB).2)
    have ht := hin_tourn lB[k] (hBV hbkB) lC[i] (mem_inN.mpr ⟨hCV hciC, hik⟩)
      lB[j] (mem_inN.mpr ⟨hBV hbjB, hlB_adj j k hj hk hjk⟩) hne
    exact ht.resolve_right (hB_no_C lB[j] hbjB lC[i] hciC)
  have hC_prefix_sub : ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < lC.length) (hi₂ : i₂ < lC.length),
      (outN D V lC[i₁] ∩ B).card ≤ (outN D V lC[i₂] ∩ B).card →
      outN D V lC[i₁] ∩ B ⊆ outN D V lC[i₂] ∩ B := by
    intro i₁ i₂ hi₁ hi₂ hle
    by_contra hnsub
    rw [Finset.not_subset] at hnsub
    obtain ⟨x, hx1, hx2⟩ := hnsub
    have hxB : x ∈ B := (mem_inter.mp hx1).2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hlB_mem x).mpr hxB)
    have hi₁k : D lC[i₁] lB[k] = true := (mem_outN.mp (mem_inter.mp hx1).1).2
    have hni₂k : D lC[i₂] lB[k] ≠ true := fun h => hx2 (mem_inter.mpr ⟨mem_outN.mpr ⟨hBV hxB, h⟩, hxB⟩)
    have hssub : outN D V lC[i₂] ∩ B ⊆ (outN D V lC[i₁] ∩ B).erase lB[k] := by
      intro y hy
      have hyB : y ∈ B := (mem_inter.mp hy).2
      have hi₂y : D lC[i₂] y = true := (mem_outN.mp (mem_inter.mp hy).1).2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hlB_mem y).mpr hyB)
      have hjk : j < k := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hkj
        · exact hni₂k hi₂y
        · exact hni₂k (hC_prefix i₂ hi₂ k j hk hj hkj hi₂y)
      have hne : lB[j] ≠ lB[k] := fun heq => by
        have := (List.Nodup.getElem_inj_iff hlB_nd).mp heq; omega
      exact mem_erase.mpr ⟨hne, mem_inter.mpr ⟨mem_outN.mpr ⟨hBV hyB, hC_prefix i₁ hi₁ j k hj hk hjk hi₁k⟩, hyB⟩⟩
    have hc := card_le_card hssub
    rw [card_erase_of_mem hx1] at hc
    have hpos : 0 < (outN D V lC[i₁] ∩ B).card := card_pos.mpr ⟨lB[k], hx1⟩
    omega
  have hs_strict : ∀ (i : ℕ) (hi1 : i + 1 < lC.length), s i < s (i + 1) := by
    intro i hi1
    have hi : i < lC.length := by omega
    simp only [s, hi, hi1, ↓reduceDIte]
    by_contra hge
    have hle := not_lt.mp hge
    have hBsub := hC_prefix_sub (i + 1) i hi1 hi hle
    have hciC : lC[i] ∈ C := (hlC_mem _).mp (List.getElem_mem hi)
    have hci1C : lC[i + 1] ∈ C := (hlC_mem _).mp (List.getElem_mem hi1)
    have hne : lC[i + 1] ≠ lC[i] := fun heq => by
      have := (List.Nodup.getElem_inj_iff hlC_nd).mp heq; omega
    apply hHout lC[i + 1] (hCV hci1C) lC[i] (hCV hciC) hne
    intro z hz
    obtain ⟨hzV, hi1z⟩ := mem_outN.mp hz
    by_cases hzB : z ∈ B
    · exact (mem_inter.mp (hBsub (mem_inter.mpr ⟨hz, hzB⟩))).1
    · have hzC : z ∈ C := mem_sdiff.mpr ⟨hzV, fun hins => by
        rcases mem_insert.mp hins with rfl | hAB
        · exact (hC_nonadj_v lC[i + 1] hci1C).2.2 hi1z
        · rcases mem_union.mp hAB with hA' | hB'
          · exact hC_no_A lC[i + 1] hci1C z hA' hi1z
          · exact hzB hB'⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hlC_mem z).mpr hzC)
      have hj_gt : i + 1 < j := by
        rcases lt_trichotomy (i + 1) j with hlt | rfl | hgt
        · exact hlt
        · exact (loopfree free (by decide) (hCV hci1C) hi1z).elim
        · exact (digonfree free (by decide) (hCV hzC) (hCV hci1C) (hlC_adj j (i + 1) hj hi1 hgt) hi1z).elim
      exact mem_outN.mpr ⟨hzV, hlC_adj i j hi hj (by omega)⟩
  have hs_ge : ∀ i < lC.length, s 0 + i ≤ s i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ k ih =>
      intro hk1
      have h1 := ih (by omega)
      have h2 := hs_strict k hk1
      omega
  have hCpos : 0 < lC.length := by rw [hlC_len]; exact card_pos.mpr hCne
  have hs_last_le_e : s (lC.length - 1) ≤ B.card := by
    have hi_c : lC.length - 1 < lC.length := by omega
    simp only [s, hi_c, ↓reduceDIte]
    exact card_le_card inter_subset_right
  have hf_sub1_le_e : C.card - 1 ≤ B.card := by
    have h1 := (hs_ge (lC.length - 1) (by omega)).trans hs_last_le_e
    omega
  -- 6. Closing 2 * A.card ≤ B.card + C.card
  have h2d : 2 * A.card ≤ B.card + C.card := by
    by_cases hgt : A.card + 1 ≤ C.card
    · omega
    · have hfd : C.card = A.card := by omega
      have hApos : 0 < lA.length := by rw [hlA_len]; exact card_pos.mpr hAne
      have hi_last : lA.length - 1 < lA.length := by omega
      have hr_full : (outN D V lA[lA.length - 1] ∩ C).card = C.card := by
        have h1 := hr_ge (lA.length - 1) hi_last
        simp only [r, hi_last, ↓reduceDIte] at h1
        have h2 : (outN D V lA[lA.length - 1] ∩ C).card ≤ C.card := card_le_card inter_subset_right
        omega
      have hC_sub_last : C ⊆ outN D V lA[lA.length - 1] :=
        (eq_of_subset_of_card_le inter_subset_right hr_full.ge).symm ▸ inter_subset_left
      have hs0_pos : 1 ≤ s 0 := by
        by_contra h0
        have hs0_zero : (outN D V lC[0] ∩ B).card = 0 := by
          simp only [s, hCpos, ↓reduceDIte] at h0; omega
        have hc0C : lC[0] ∈ C := (hlC_mem _).mp (List.getElem_mem hCpos)
        have haLastA : lA[lA.length - 1] ∈ A := (hlA_mem _).mp (List.getElem_mem hi_last)
        have hne : lC[0] ≠ lA[lA.length - 1] := fun heq =>
          (hC_nonadj_v lC[0] hc0C).2.1 (heq ▸ (mem_outN.mp haLastA).2)
        apply hHout lC[0] (hCV hc0C) lA[lA.length - 1] (hAV haLastA) hne
        intro z hz
        obtain ⟨hzV, hc0z⟩ := mem_outN.mp hz
        have hz_not_B : z ∉ B := fun hzB => by
          have : 0 < (outN D V lC[0] ∩ B).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hz, hzB⟩⟩
          omega
        have hzC : z ∈ C := mem_sdiff.mpr ⟨hzV, fun hins => by
          rcases mem_insert.mp hins with rfl | hAB
          · exact (hC_nonadj_v lC[0] hc0C).2.2 hc0z
          · rcases mem_union.mp hAB with hA' | hB'
            · exact hC_no_A lC[0] hc0C z hA' hc0z
            · exact hz_not_B hB'⟩
        exact hC_sub_last hzC
      have h1 := (hs_ge (lC.length - 1) (by omega)).trans hs_last_le_e
      omega
  change 1 + 3 * A.card ≤ V.card
  omega

/-! ### 3. Step C — Strong Induction + `strict_pair_of_proper_smallRow` ⇒ Unconditional `q = 3` Weighted Independence-3! -/

/-- **Unconditional `q = 3` SmallRow Forcing (`smallRow_q3_of_no_indep3`):**
every `QFree D V 3` digraph with `¬HasIndepSet D V 3` satisfies `WeightedSD.SmallRow 3 D V`! -/
theorem smallRow_q3_of_no_indep3 {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V 3) (hno3 : ¬HasIndepSet D V 3) :
    WeightedSD.SmallRow 3 D V := by
  classical
  suffices h : ∀ n, ∀ (D : CH.Digraph) (V : Finset ℕ), V.card = n →
      QFree D V 3 → ¬HasIndepSet D V 3 → WeightedSD.SmallRow 3 D V from
    h V.card D V rfl free hno3
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D V hcard free hno3
    by_cases hle1 : V.card ≤ 1
    · intro w _ hVne
      obtain ⟨v, hv⟩ := hVne
      have hVeq : V = {v} := eq_singleton_iff_unique_mem.mpr ⟨hv, fun x hx => by
        by_contra hne
        have : 2 ≤ V.card := one_lt_card.mpr ⟨x, hx, v, hv, hne⟩
        omega⟩
      refine ⟨v, hv, ?_⟩
      rw [hVeq]
      unfold WeightedSD.row outW mass
      simp only [sum_singleton]
      have hloop : D v v ≠ true := loopfree free (by decide) hv
      simp [hloop]
    · have hcard2 : 2 ≤ V.card := by omega
      have hVne : V.Nonempty := card_pos.mp (by omega)
      by_contra hbad
      -- Every proper subset T ⊂ V satisfies SmallRow 3 D T (and SmallRow 3 D^rev T) by strong IH!
      have hproper_D : ∀ T : Finset ℕ, T ⊂ V → WeightedSD.SmallRow 3 D T := fun T hTV =>
        ih T.card (hcard ▸ card_lt_card hTV) D T rfl (free.mono_set hTV.subset)
          fun ⟨I, ⟨hIT, hind⟩, hc⟩ => hno3 ⟨I, ⟨hIT.trans hTV.subset, hind⟩, hc⟩
      have hno3_rev : ¬HasIndepSet (fun x y => D y x) V 3 := by
        rintro ⟨I, ⟨hIV, hind⟩, hc⟩
        exact hno3 ⟨I, ⟨hIV, fun a ha b hb => hind b hb a ha⟩, hc⟩
      have hproper_rev : ∀ T : Finset ℕ, T ⊂ V → WeightedSD.SmallRow 3 (fun x y => D y x) T := fun T hTV =>
        ih T.card (hcard ▸ card_lt_card hTV) (fun x y => D y x) T rfl (free.reverse.mono_set hTV.subset)
          fun ⟨I, ⟨hIT, hind⟩, hc⟩ => hno3_rev ⟨I, ⟨hIT.trans hTV.subset, hind⟩, hc⟩
      -- By strict_pair_of_proper_smallRow, we get a strict col witness p ⇒ ¬SmallRow 3 D^rev V!
      obtain ⟨z, hznn, _, hzstrict⟩ := strict_witness_of_not_smallRow hbad
      obtain ⟨_, p, c, hc, _, hppos, _, hpmass, _, hpcols⟩ :=
        strict_pair_of_proper_smallRow
          (fun T hsub hne => hproper_D T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
          hVne z hznn hzstrict
      have hbad_rev : ¬WeightedSD.SmallRow 3 (fun x y => D y x) V := fun hsr =>
        hsr.no_strict hVne p (fun x hx => (hppos x hx).le) fun x hx => by
          change WeightedSD.mass V p < WeightedSD.col 3 D V p x
          rw [hpcols x hx, hpmass]; exact hc
      -- 8-line one-sided inN antichain from SmallRow on V.erase u + ¬SmallRow on V!
      have h_in_ac : ∀ (E : CH.Digraph), (∀ T ⊂ V, WeightedSD.SmallRow 3 E T) →
          ¬WeightedSD.SmallRow 3 E V →
          ∀ u ∈ V, ∀ w ∈ V, u ≠ w → ¬(inN E V u ⊆ inN E V w) := by
        intro E hprop hEbad u hu w hw huw hsub
        have hw_er : w ∈ V.erase u := mem_erase.mpr ⟨huw.symm, hw⟩
        have hSmall : WeightedSD.SmallRow 3 E (V.erase u) := hprop (V.erase u) (erase_ssubset hu)
        obtain ⟨q_d, hqd⟩ := realDual_of_smallRow hSmall ⟨w, hw_er⟩
        let p' : ℕ → ℝ := fun x => if x = u then 0 else q_d x
        have hp'_nn : ∀ x ∈ V, 0 ≤ p' x := fun x hx => by
          dsimp only [p']; split_ifs with h
          · exact le_rfl
          · exact hqd.nonneg x (mem_erase.mpr ⟨h, hx⟩)
        have hp'_mass : realMass V p' = 1 := by
          unfold realMass; rw [← add_sum_erase V p' hu]
          have h0 : p' u = 0 := by simp [p']
          have hrest : ∑ x ∈ V.erase u, p' x = realMass (V.erase u) q_d :=
            sum_congr rfl fun x hx => by simp [p', (mem_erase.mp hx).1]
          rw [h0, zero_add, hrest, hqd.normalized]
        have hp'_cols : ∀ y ∈ V, realCol 3 E V p' y ≤ 1 := by
          intro y hy
          unfold realCol realInW; rw [← add_sum_erase V _ hu]
          have h0 : (if E u y = true then p' u else 0) = 0 := by simp [p']
          have hrest : ∑ x ∈ V.erase u, (if E x y = true then p' x else 0) = realInW E (V.erase u) q_d y :=
            sum_congr rfl fun x hx => by simp [p', (mem_erase.mp hx).1]
          rw [h0, zero_add, hrest]
          by_cases hyu : y = u
          · subst hyu
            have hpu : p' y = 0 := by simp [p']
            rw [hpu, zero_add]
            have hle_in : realInW E (V.erase y) q_d y ≤ realInW E (V.erase y) q_d w := by
              unfold realInW
              refine sum_le_sum fun x hx => ?_
              by_cases hxy : E x y = true
              · have hxw : E x w = true := (mem_inN.mp (hsub (mem_inN.mpr ⟨mem_of_mem_erase hx, hxy⟩))).2
                simp [hxy, hxw]
              · have hxf : E x y = false := eq_false_of_ne_true hxy
                simp only [hxf, Bool.false_eq_true, ite_false]
                split_ifs
                · exact hqd.nonneg x hx
                · exact le_rfl
            have hw_col := hqd.columns w hw_er
            unfold realCol at hw_col
            have hqw_nn : 0 ≤ q_d w := hqd.nonneg w hw_er
            push_cast at hw_col ⊢
            linarith
          · have hpy : p' y = q_d y := by simp [p', hyu]
            rw [hpy]
            exact hqd.columns y (mem_erase.mpr ⟨hyu, hy⟩)
        exact hEbad (smallRow_of_realDual ⟨hp'_nn, hp'_mass, hp'_cols⟩)
      have hHin : ∀ u ∈ V, ∀ w ∈ V, u ≠ w → ¬(inN D V u ⊆ inN D V w) := h_in_ac D hproper_D hbad
      have hHout : ∀ u ∈ V, ∀ w ∈ V, u ≠ w → ¬(outN D V u ⊆ outN D V w) := by
        intro u hu w hw huw hsub
        apply h_in_ac (fun a b => D b a) hproper_rev hbad_rev u hu w hw huw
        intro x hx
        exact mem_inN.mpr (mem_outN.mp (hsub (mem_outN.mpr (mem_inN.mp hx))))
      -- Apply Step B to D^rev: ∀ x ∈ V, 1 + 3 * (inN D V x).card ≤ V.card!
      have hHout_rev : ∀ u ∈ V, ∀ w ∈ V, u ≠ w →
          ¬(outN (fun a b => D b a) V u ⊆ outN (fun a b => D b a) V w) := by
        intro u hu w hw huw hsub
        apply hHin u hu w hw huw
        intro x hx
        exact mem_inN.mpr (mem_outN.mp (hsub (mem_outN.mpr (mem_inN.mp hx))))
      have hHin_rev : ∀ u ∈ V, ∀ w ∈ V, u ≠ w →
          ¬(inN (fun a b => D b a) V u ⊆ inN (fun a b => D b a) V w) := by
        intro u hu w hw huw hsub
        apply hHout u hu w hw huw
        intro x hx
        exact mem_outN.mpr (mem_inN.mp (hsub (mem_inN.mpr (mem_outN.mp hx))))
      have hin_cap : ∀ x ∈ V, 1 + 3 * (inN D V x).card ≤ V.card := by
        intro x hx
        have h1 := card_ge_one_plus_three_outdeg_of_antichain free.reverse hno3_rev hcard2 hHout_rev hHin_rev hx
        have heq : outN (fun a b => D b a) V x = inN D V x := by ext y; simp [mem_outN, mem_inN]
        rwa [heq] at h1
      -- Step C (3 lines, ZERO RealDual!): ∑_{v ∈ V} row 3 D V w v ≤ V.card * mass V w ⇒ SmallRow 3 D V!
      apply hbad
      intro w hwnn _
      have hsum_rows : ∑ v ∈ V, WeightedSD.row 3 D V w v ≤ (V.card : ℚ) * mass V w := by
        have hswap : ∑ v ∈ V, outW D V w v = ∑ x ∈ V, ((inN D V x).card : ℚ) * w x := by
          have h1 : ∑ v ∈ V, outW D V w v = ∑ v ∈ V, ∑ x ∈ V, if D v x = true then w x else 0 := rfl
          rw [h1, sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          rfl
        have hexp : ∑ v ∈ V, WeightedSD.row 3 D V w v =
            ∑ x ∈ V, (1 + 3 * ((inN D V x).card : ℚ)) * w x := by
          calc ∑ v ∈ V, WeightedSD.row 3 D V w v
              = (∑ v ∈ V, w v) + 3 * ∑ v ∈ V, outW D V w v := by
                unfold WeightedSD.row; rw [sum_add_distrib, ← mul_sum]; push_cast; rfl
            _ = (∑ x ∈ V, w x) + 3 * ∑ x ∈ V, ((inN D V x).card : ℚ) * w x := by rw [hswap]
            _ = ∑ x ∈ V, (1 + 3 * ((inN D V x).card : ℚ)) * w x := by
                rw [mul_sum, ← sum_add_distrib]
                exact sum_congr rfl fun x _ => by ring
        rw [hexp]
        unfold WeightedSD.mass
        rw [mul_sum]
        refine sum_le_sum fun x hx => ?_
        have hcapQ : (1 + 3 * ((inN D V x).card : ℚ)) ≤ (V.card : ℚ) := by exact_mod_cast hin_cap x hx
        exact mul_le_mul_of_nonneg_right hcapQ (hwnn x hx)
      by_contra hnone
      push Not at hnone
      have hgt : (V.card : ℚ) * mass V w < ∑ v ∈ V, WeightedSD.row 3 D V w v := by
        calc (V.card : ℚ) * mass V w
            = ∑ _v ∈ V, mass V w := by rw [sum_const, nsmul_eq_mul]
          _ < ∑ v ∈ V, WeightedSD.row 3 D V w v := sum_lt_sum_of_nonempty hVne hnone
      linarith

/-- **Crown Jewel Theorem (`weighted_indep3_q3_of_not_smallRow`):**
EVERY `QFree D V 3` digraph violating `WeightedSD.SmallRow 3 D V` contains an independent `3`-set!
*(ZERO flatness, ZERO `SmallerSmallRow`, ZERO degree bound!)* -/
theorem weighted_indep3_q3_of_not_smallRow {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V 3) (bad : ¬WeightedSD.SmallRow 3 D V) :
    HasIndepSet D V 3 := by
  by_contra hno3
  exact bad (smallRow_q3_of_no_indep3 free hno3)

/-- **Unified ALL-`3 ≤ q` Weighted Hompe Theorem (`weighted_indep_succ_half_all_q_of_not_smallRow`):**
for EVERY `3 ≤ q`, EVERY `QFree D V q` digraph with `¬WeightedSD.SmallRow q D V` satisfies
**`HasIndepSet D V ((q + 1) / 2 + 1)`**! -/
theorem weighted_indep_succ_half_all_q_of_not_smallRow {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (bad : ¬WeightedSD.SmallRow q D V) :
    HasIndepSet D V ((q + 1) / 2 + 1) := by
  by_cases hq3 : q = 3
  · subst hq3
    exact weighted_indep3_q3_of_not_smallRow free bad
  · exact weighted_hompe_all_q_ge_four (by omega : 4 ≤ q) free bad

end BookProofQ3

/-! ### 4. Pass 5 `CHGraphFamilies` All-`3 ≤ q` Unpacked Catalog Rules (ZERO Split Needed!) -/

section CatalogAllQWeightedHompe

private theorem indep_ne_V_of_not_smallRow_local {D : CH.Digraph} {V I : Finset ℕ} {q : ℕ}
    (bad : ¬WeightedSD.SmallRow q D V) (hind : ∀ x ∈ I, ∀ y ∈ I, D x y = false) :
    I ≠ V := by
  intro heq
  subst heq
  apply bad
  intro w hwnn hne
  obtain ⟨u, hu⟩ := hne
  refine ⟨u, hu, ?_⟩
  unfold WeightedSD.row outW
  have hzero : ∑ y ∈ I, (if D u y = true then w y else 0) = 0 :=
    sum_eq_zero fun y hy => by rw [hind u hu y hy]; simp
  rw [hzero, mul_zero, add_zero]
  exact single_le_sum (fun x hx => hwnn x hx) hu

/-- **All-`3 ≤ q` Unconditional Weighted Hompe (`CHGraphFamilies`):**
fires directly on `dualSource`, `selectedFamily`, `dualFamily`, `weightedSource`, `feederReverseSource`
across ALL 16 leaves WITHOUT needing any `q = 3` vs `4 ≤ q` split! -/
theorem carrier_bad_hompe_all_q_indep {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (bad : ¬WeightedSD.SmallRow q D V) :
    HasIndepSet D V ((q + 1) / 2 + 1) :=
  weighted_indep_succ_half_all_q_of_not_smallRow hq free bad

/-- **All-`3 ≤ q` Unpacked Weighted Hompe Witness (`ch_family_split_result`, ZERO branching!):**
supplies `I ⊆ V`, `(q + 1)/2 + 1 ≤ I.card`, `3 ≤ I.card`, `2 ≤ I.card`, `I ≠ V`, independence, and
explicit non-adjacent `a ≠ b ∈ I` directly into `OutForkDefect` & `ClusterNonModularity`! -/
theorem carrier_bad_hompe_all_q_indep_witness {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (bad : ¬WeightedSD.SmallRow q D V) :
    ∃ I : Finset ℕ, I ⊆ V ∧ (q + 1) / 2 + 1 ≤ I.card ∧ 3 ≤ I.card ∧ 2 ≤ I.card ∧ I ≠ V ∧
      (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ a ∈ I, ∃ b ∈ I, a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ D a b = false ∧ D b a = false := by
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := weighted_indep_succ_half_all_q_of_not_smallRow hq free bad
  have hI3 : 3 ≤ I.card := by omega
  have hI2 : 2 ≤ I.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < I.card)
  have hproper : I ≠ V := indep_ne_V_of_not_smallRow_local bad hind
  exact ⟨I, hIV, hcard, hI3, hI2, hproper, hind,
    a, ha, b, hb, hIV ha, hIV hb, hab, hind a ha b hb, hind b hb a ha⟩

/-- **All-`3 ≤ q` Unpacked Weighted Hompe Witness on EVERY `Model q budget` (`ch_family_split_result`):**
ALSO emits exterior strictness `∀ x ∈ X.V \ I, mass < row`! -/
theorem model_hompe_all_q_indep_witness {q budget : ℕ} (X : Model q budget) (hq : 3 ≤ q) :
    ∃ I : Finset ℕ, I ⊆ X.V ∧ (q + 1) / 2 + 1 ≤ I.card ∧ 3 ≤ I.card ∧ 2 ≤ I.card ∧ I ≠ X.V ∧
      (∀ x ∈ I, ∀ y ∈ I, X.D x y = false) ∧
      (∀ x ∈ X.V \ I, WeightedSD.mass X.V (fun v => (X.weights v : ℚ)) <
        WeightedSD.row q X.D X.V (fun v => (X.weights v : ℚ)) x) ∧
      ∃ a ∈ I, ∃ b ∈ I, a ∈ X.V ∧ b ∈ X.V ∧ a ≠ b ∧ X.D a b = false ∧ X.D b a = false := by
  have hbad : ¬WeightedSD.SmallRow q X.D X.V := by
    intro hsr
    obtain ⟨i, hiV, hle⟩ := hsr (fun v => (X.weights v : ℚ)) (fun _ _ => Nat.cast_nonneg _) X.live
    exact (X.strict i hiV).not_ge hle
  obtain ⟨I, hIV, hcard, hI3, hI2, hproper, hind, a, ha, b, hb, haV, hbV, hab, h1, h2⟩ :=
    carrier_bad_hompe_all_q_indep_witness hq X.free hbad
  exact ⟨I, hIV, hcard, hI3, hI2, hproper, hind,
    fun x hx => X.strict x (mem_sdiff.mp hx).1,
    a, ha, b, hb, haV, hbV, hab, h1, h2⟩

/-- **All-`3 ≤ q` Shortest-`(q + 1)`-Cycle Exterior Independent Vertex on EVERY `¬SmallRow q`!** -/
theorem carrier_bad_cycle_exterior_indep_all_q {D : CH.Digraph} {V C : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (hC : Cycle D V q C) (free : QFree D V q) (bad : ¬WeightedSD.SmallRow q D V) :
    ∃ I : Finset ℕ, I ⊆ V ∧ (q + 1) / 2 + 1 ≤ I.card ∧ (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ x ∈ I, x ∈ V \ C := by
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := weighted_indep_succ_half_all_q_of_not_smallRow hq free bad
  obtain ⟨x, hxI, hxOut, _⟩ := cycle_exists_exterior_indep_vertex hC hIV hind hcard
  exact ⟨I, hIV, hcard, hind, x, hxI, hxOut⟩

end CatalogAllQWeightedHompe

/-! ### 5. Target 3 — Five Universal All-`q` Centered-Inverse (`C⁻¹ ≥ 0`) & Schur Laws -/

section CenteredInverseLaws

/-- **Theorem 3.1 (Schur Equalizer Vector Formula):**
if `M * B = 1`, `B * M = 1`, `B v v ≠ 0`, and `B_v` is the submatrix inverse on `V \ {v}`,
then for every `i ≠ v`: `(∑ j ∈ univ.erase v, B_v i j) = (∑ j, B i j) - (∑ j, B v j) / B v v * B i v`! -/
theorem schur_equalizer_vec_formula {V : Finset ℕ} (M B B_v : Matrix V V ℝ) (v : V)
    (_hMB : M * B = 1) (hBM : B * M = 1) (hBvv : B v v ≠ 0)
    (hBv : ∀ i : V, i ≠ v → ∀ j : V, j ≠ v →
      ∑ k ∈ univ.erase v, M i k * B_v k j = if i = j then 1 else 0) :
    ∀ i : V, i ≠ v →
      ∑ j ∈ univ.erase v, B_v i j = (∑ j : V, B i j) - ((∑ j : V, B v j) / B v v) * B i v := by
  classical
  let S : Matrix V V ℝ := fun i j => B i j - B i v * B v j / B v v
  have hS_left : ∀ i : V, i ≠ v → ∀ k : V, k ≠ v →
      ∑ l ∈ univ.erase v, S i l * M l k = if i = k then 1 else 0 := by
    intro i hi k hk
    have h1 := congrFun (congrFun hBM i) k
    have h2 := congrFun (congrFun hBM v) k
    simp only [Matrix.mul_apply, Matrix.one_apply, hk.symm, ite_false] at h1 h2
    have h1' : B i v * M v k + ∑ l ∈ univ.erase v, B i l * M l k = if i = k then 1 else 0 := by
      rw [add_sum_erase univ (fun l => B i l * M l k) (mem_univ v)]; exact h1
    have h2' : B v v * M v k + ∑ l ∈ univ.erase v, B v l * M l k = 0 := by
      rw [add_sum_erase univ (fun l => B v l * M l k) (mem_univ v)]; exact h2
    calc ∑ l ∈ univ.erase v, S i l * M l k
        = (∑ l ∈ univ.erase v, B i l * M l k) -
            (B i v / B v v) * ∑ l ∈ univ.erase v, B v l * M l k := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun l _ => by dsimp only [S]; ring
      _ = ((if i = k then (1 : ℝ) else 0) - B i v * M v k) -
            (B i v / B v v) * (-(B v v * M v k)) := by
          rw [show ∑ l ∈ univ.erase v, B i l * M l k = (if i = k then 1 else 0) - B i v * M v k by linarith,
              show ∑ l ∈ univ.erase v, B v l * M l k = -(B v v * M v k) by linarith]
      _ = if i = k then 1 else 0 := by field_simp [hBvv]; ring
  have hBv_eq : ∀ i ∈ univ.erase v, ∀ j ∈ univ.erase v, B_v i j = S i j := by
    intro i hi j hj
    have hiv : i ≠ v := (mem_erase.mp hi).1
    have hjv : j ≠ v := (mem_erase.mp hj).1
    have h1 : ∑ k ∈ univ.erase v, (∑ l ∈ univ.erase v, S i l * M l k) * B_v k j = B_v i j := by
      calc _ = ∑ k ∈ univ.erase v, (if i = k then 1 else 0) * B_v k j :=
            sum_congr rfl fun k hk => by rw [hS_left i hiv k (mem_erase.mp hk).1]
        _ = ∑ k ∈ univ.erase v, if i = k then B_v k j else 0 :=
            sum_congr rfl fun k _ => by split_ifs <;> simp
        _ = B_v i j := by rw [sum_ite_eq (univ.erase v) i (fun k => B_v k j)]; simp [hiv]
    have h2 : ∑ l ∈ univ.erase v, S i l * (∑ k ∈ univ.erase v, M l k * B_v k j) = S i j := by
      calc _ = ∑ l ∈ univ.erase v, S i l * (if l = j then 1 else 0) :=
            sum_congr rfl fun l hl => by rw [hBv l (mem_erase.mp hl).1 j hjv]
        _ = ∑ l ∈ univ.erase v, if l = j then S i l else 0 :=
            sum_congr rfl fun l _ => by split_ifs <;> simp
        _ = S i j := by rw [sum_ite_eq' (univ.erase v) j (fun l => S i l)]; simp [hjv]
    have hcomm : ∑ k ∈ univ.erase v, (∑ l ∈ univ.erase v, S i l * M l k) * B_v k j =
        ∑ l ∈ univ.erase v, S i l * (∑ k ∈ univ.erase v, M l k * B_v k j) := by
      calc _ = ∑ k ∈ univ.erase v, ∑ l ∈ univ.erase v, S i l * M l k * B_v k j :=
            sum_congr rfl fun k _ => sum_mul _ _ _
        _ = ∑ l ∈ univ.erase v, ∑ k ∈ univ.erase v, S i l * (M l k * B_v k j) := by
            rw [sum_comm]; exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => mul_assoc _ _ _
        _ = _ := sum_congr rfl fun l _ => (mul_sum _ _ _).symm
    rw [← h1, hcomm, h2]
  intro i hiv
  have hi : i ∈ univ.erase v := mem_erase.mpr ⟨hiv, mem_univ i⟩
  have hS_row : ∑ j : V, S i j = ∑ j ∈ univ.erase v, B_v i j := by
    rw [← add_sum_erase univ _ (mem_univ v)]
    have hcol_v : S i v = 0 := by dsimp only [S]; field_simp [hBvv]; ring
    rw [hcol_v, zero_add]
    exact sum_congr rfl fun j hj => (hBv_eq i hi j hj).symm
  rw [← hS_row]
  calc ∑ j : V, S i j
      = (∑ j : V, B i j) - ∑ j : V, (B i v * B v j / B v v) := by
        rw [← sum_sub_distrib]
    _ = (∑ j : V, B i j) - ((∑ j : V, B v j) / B v v) * B i v := by
        congr 1
        rw [← sum_div, ← mul_sum]
        ring

/-- **Theorem 3.2 (Exact Centered-Inverse Step Identities, ALL `q`):**
letting `Cinv i j = B i j + w i * p j / (c * (c - 1))` where `(1 + q • A) * B = 1`, `B * (1 + q • A) = 1`,
`(1 + q • A) *ᵥ w = c • 1`, `p ᵥ* (1 + q • A) = c • 1`, `∑ w = 1`, `∑ p = 1`, `1 < c`:
1. `q * (A * Cinv) i j = (if i = j then 1 else 0) + p j / (c - 1) - Cinv i j`,
2. `q * (Cinv * A) i j = (if i = j then 1 else 0) + w i / (c - 1) - Cinv i j`! -/
theorem centered_inv_step_identities {V : Finset ℕ} {q : ℕ} {c : ℝ} (hc : 1 < c)
    (A B : Matrix V V ℝ) (w p : V → ℝ)
    (hMB : (1 + (q : ℝ) • A) * B = 1) (hBM : B * (1 + (q : ℝ) • A) = 1)
    (hw_row : ∀ i : V, w i + (q : ℝ) * ∑ k : V, A i k * w k = c)
    (hp_col : ∀ j : V, p j + (q : ℝ) * ∑ k : V, p k * A k j = c) :
    let Cinv : Matrix V V ℝ := fun i j => B i j + w i * p j / (c * (c - 1))
    (∀ i j : V, (q : ℝ) * (A * Cinv) i j = (if i = j then 1 else 0) + p j / (c - 1) - Cinv i j) ∧
    (∀ i j : V, (q : ℝ) * (Cinv * A) i j = (if i = j then 1 else 0) + w i / (c - 1) - Cinv i j) := by
  intro Cinv
  have hc0 : c ≠ 0 := by linarith
  have hcm1 : c - 1 ≠ 0 := by linarith
  constructor
  · intro i j
    have h1 := congrFun (congrFun hMB i) j
    have hAB : B i j + (q : ℝ) * (A * B) i j = if i = j then 1 else 0 := by
      simpa [add_mul, one_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] using h1
    have hAC : (A * Cinv) i j = (A * B) i j + (∑ k : V, A i k * w k) * (p j / (c * (c - 1))) := by
      calc (A * Cinv) i j
          = ∑ k : V, (A i k * B k j + A i k * w k * (p j / (c * (c - 1)))) := by
            simp only [Matrix.mul_apply]
            exact sum_congr rfl fun k _ => by dsimp only [Cinv]; ring
        _ = (A * B) i j + (∑ k : V, A i k * w k) * (p j / (c * (c - 1))) := by
            rw [sum_add_distrib, ← sum_mul]; rfl
    have hqAw : (q : ℝ) * ∑ k : V, A i k * w k = c - w i := by linarith [hw_row i]
    rw [hAC, mul_add, ← mul_assoc, hqAw]
    dsimp only [Cinv]
    have halg : (c - w i) * (p j / (c * (c - 1))) = p j / (c - 1) - w i * p j / (c * (c - 1)) := by
      field_simp [hc0, hcm1]
    linarith
  · intro i j
    have h1 := congrFun (congrFun hBM i) j
    have hBA : B i j + (q : ℝ) * (B * A) i j = if i = j then 1 else 0 := by
      simpa [mul_add, mul_one, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] using h1
    have hCA : (Cinv * A) i j = (B * A) i j + (w i / (c * (c - 1))) * (∑ k : V, p k * A k j) := by
      calc (Cinv * A) i j
          = ∑ k : V, (B i k * A k j + (w i / (c * (c - 1))) * (p k * A k j)) := by
            simp only [Matrix.mul_apply]
            exact sum_congr rfl fun k _ => by dsimp only [Cinv]; ring
        _ = (B * A) i j + (w i / (c * (c - 1))) * (∑ k : V, p k * A k j) := by
            rw [sum_add_distrib, ← mul_sum]; rfl
    have hqpA : (q : ℝ) * ∑ k : V, p k * A k j = c - p j := by linarith [hp_col j]
    rw [hCA, mul_add]
    have hrew : (q : ℝ) * ((w i / (c * (c - 1))) * ∑ k : V, p k * A k j) =
        (w i / (c * (c - 1))) * ((q : ℝ) * ∑ k : V, p k * A k j) := by ring
    rw [hrew, hqpA]
    dsimp only [Cinv]
    have halg : (w i / (c * (c - 1))) * (c - p j) = w i / (c - 1) - w i * p j / (c * (c - 1)) := by
      field_simp [hc0, hcm1]
    linarith

/-- **Theorem 3.3 & 3.4 (Universal Centered-Inverse Box Bounds & Inverse-Trace Sandwich, ALL `q`):**
under entrywise `A ≥ 0` and `Cinv ≥ 0`:
1. For `i ≠ j`: `0 ≤ Cinv i j ≤ min (w i) (p j) / (c - 1)`,
2. For all `i`: `0 ≤ Cinv i i ≤ 1 + min (w i) (p i) / (c - 1)`,
3. Trace sandwich: `-(∑ i, w i * p i) / (c * (c - 1)) ≤ Matrix.trace B ≤ |V| + (1 - (∑ i, w i * p i) / c) / (c - 1)`! -/
theorem centered_inv_entry_box_bounds {V : Finset ℕ} {q : ℕ} {c : ℝ} (hc : 1 < c)
    (A B : Matrix V V ℝ) (w p : V → ℝ)
    (hAnn : ∀ i j : V, 0 ≤ A i j)
    (hMB : (1 + (q : ℝ) • A) * B = 1) (hBM : B * (1 + (q : ℝ) • A) = 1)
    (hw_row : ∀ i : V, w i + (q : ℝ) * ∑ k : V, A i k * w k = c)
    (hp_col : ∀ j : V, p j + (q : ℝ) * ∑ k : V, p k * A k j = c)
    (hw_sum : ∑ i : V, w i = 1)
    (hCnn : ∀ i j : V, 0 ≤ B i j + w i * p j / (c * (c - 1))) :
    let Cinv : Matrix V V ℝ := fun i j => B i j + w i * p j / (c * (c - 1))
    (∀ i j : V, i ≠ j → Cinv i j ≤ min (w i) (p j) / (c - 1)) ∧
    (∀ i : V, Cinv i i ≤ 1 + min (w i) (p i) / (c - 1)) ∧
    (-(∑ i : V, w i * p i) / (c * (c - 1)) ≤ Matrix.trace B ∧
      Matrix.trace B ≤ (V.card : ℝ) + (1 - (∑ i : V, w i * p i) / c) / (c - 1)) := by
  intro Cinv
  have hcm1_pos : 0 < c - 1 := by linarith
  have hc0 : c ≠ 0 := by linarith
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  obtain ⟨hAC, hCA⟩ := centered_inv_step_identities hc A B w p hMB hBM hw_row hp_col
  have hAC_nn : ∀ i j : V, 0 ≤ (q : ℝ) * (A * Cinv) i j := fun i j =>
    mul_nonneg hqnn (sum_nonneg fun k _ => mul_nonneg (hAnn i k) (hCnn k j))
  have hCA_nn : ∀ i j : V, 0 ≤ (q : ℝ) * (Cinv * A) i j := fun i j =>
    mul_nonneg hqnn (sum_nonneg fun k _ => mul_nonneg (hCnn i k) (hAnn k j))
  have hoff : ∀ i j : V, i ≠ j → Cinv i j ≤ min (w i) (p j) / (c - 1) := by
    intro i j hij
    have h1 := hAC i j; simp only [hij, ite_false] at h1
    have h2 := hCA i j; simp only [hij, ite_false] at h2
    have hle_p : Cinv i j ≤ p j / (c - 1) := by linarith [hAC_nn i j]
    have hle_w : Cinv i j ≤ w i / (c - 1) := by linarith [hCA_nn i j]
    rcases min_cases (w i) (p j) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · exact hle_w
    · exact hle_p
  have hdiag : ∀ i : V, Cinv i i ≤ 1 + min (w i) (p i) / (c - 1) := by
    intro i
    have h1 := hAC i i; simp only [ite_true] at h1
    have h2 := hCA i i; simp only [ite_true] at h2
    have hle_p : Cinv i i ≤ 1 + p i / (c - 1) := by linarith [hAC_nn i i]
    have hle_w : Cinv i i ≤ 1 + w i / (c - 1) := by linarith [hCA_nn i i]
    rcases min_cases (w i) (p i) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · exact hle_w
    · exact hle_p
  have htr_C : Matrix.trace Cinv = Matrix.trace B + (∑ i : V, w i * p i) / (c * (c - 1)) := by
    unfold Matrix.trace Matrix.diag
    simp only [Cinv, sum_add_distrib, sum_div]
  have htr_lo : -(∑ i : V, w i * p i) / (c * (c - 1)) ≤ Matrix.trace B := by
    have hnn : 0 ≤ Matrix.trace Cinv := sum_nonneg fun i _ => hCnn i i
    linarith [show -(∑ i : V, w i * p i) / (c * (c - 1)) = -((∑ i : V, w i * p i) / (c * (c - 1))) by ring]
  have htr_hi : Matrix.trace B ≤ (V.card : ℝ) + (1 - (∑ i : V, w i * p i) / c) / (c - 1) := by
    have hsum_hi : Matrix.trace Cinv ≤ (V.card : ℝ) + 1 / (c - 1) := by
      unfold Matrix.trace Matrix.diag
      calc ∑ i : V, Cinv i i
          ≤ ∑ i : V, (1 + w i / (c - 1)) := sum_le_sum fun i _ => by
              have := hCA i i; simp only [ite_true] at this; linarith [hCA_nn i i]
        _ = (V.card : ℝ) + (∑ i : V, w i) / (c - 1) := by
              rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one, ← sum_div]
        _ = (V.card : ℝ) + 1 / (c - 1) := by rw [hw_sum]
    have halg : (1 - (∑ i : V, w i * p i) / c) / (c - 1) =
        1 / (c - 1) - (∑ i : V, w i * p i) / (c * (c - 1)) := by
      field_simp [hc0, hcm1_pos.ne']
    linarith
  exact ⟨hoff, hdiag, htr_lo, htr_hi⟩

/-- **Theorem 3.5 (Exact `QFree q` Centered-Inverse Trace Law, ALL `1 ≤ q`):**
combining Module #30's `qfree_all_q_trace_inv_identity` with `Cinv = B + w pᵀ / (c(c - 1))`:
`tr(Cinv) - (-q)^q tr(A^q Cinv) = |V| + (∑ w_i p_i - (-q)^q ∑_i ∑_j p_i (A^q)_{ij} w_j) / (c(c - 1))`!
For EVERY ODD `q` (including `q = 3`), BOTH terms on the LHS are nonnegative (`Cinv ≥ 0, A ≥ 0`)! -/
theorem qfree_centered_inv_trace_law {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {c : ℝ}
    (hq : 1 ≤ q) (_hc : 1 < c) (free : QFree D V q)
    (A B : Matrix V V ℝ) (w p : V → ℝ)
    (hA : ∀ i j : V, A i j = if D i.1 j.1 = true then 1 else 0)
    (hMB : (1 + (q : ℝ) • A) * B = 1) :
    let Cinv : Matrix V V ℝ := fun i j => B i j + w i * p j / (c * (c - 1))
    Matrix.trace Cinv - (-(q : ℝ)) ^ q * Matrix.trace (A ^ q * Cinv) =
      (V.card : ℝ) +
        ((∑ i : V, w i * p i) - (-(q : ℝ)) ^ q * ∑ i : V, ∑ j : V, p i * (A ^ q) i j * w j) /
          (c * (c - 1)) := by
  intro Cinv
  have htrB := qfree_all_q_trace_inv_identity hq free A B hA hMB
  have htrC : Matrix.trace Cinv = Matrix.trace B + (∑ i : V, w i * p i) / (c * (c - 1)) := by
    unfold Matrix.trace Matrix.diag
    simp only [Cinv, sum_add_distrib, sum_div]
  have htrAqC : Matrix.trace (A ^ q * Cinv) =
      Matrix.trace (A ^ q * B) + (∑ i : V, ∑ j : V, p i * (A ^ q) i j * w j) / (c * (c - 1)) := by
    unfold Matrix.trace Matrix.diag
    have hexp : ∀ i : V, (A ^ q * Cinv) i i =
        (A ^ q * B) i i + (∑ j : V, p i * (A ^ q) i j * w j) / (c * (c - 1)) := fun i => by
      calc (A ^ q * Cinv) i i
          = ∑ j : V, ((A ^ q) i j * B j i + p i * (A ^ q) i j * w j / (c * (c - 1))) := by
            simp only [Matrix.mul_apply]
            exact sum_congr rfl fun j _ => by dsimp only [Cinv]; ring
        _ = (A ^ q * B) i i + (∑ j : V, p i * (A ^ q) i j * w j) / (c * (c - 1)) := by
            rw [sum_add_distrib, ← sum_div]; rfl
    rw [sum_congr rfl fun i _ => hexp i, sum_add_distrib, ← sum_div]
  rw [htrC, htrAqC, htrB]
  ring

end CenteredInverseLaws

/-! ### 6. Pass 5 `CHGraphFamilies` Catalog Registrations & Axiom Audits -/

-- Pass 5 canonical registration: keep ONLY `model_hompe_all_q_indep_witness` (+ split) to prevent
-- multi-witness independent-set collision while preserving full all-`3 ≤ q` Weighted Hompe power!
ch_catalog_forward model_hompe_all_q_indep_witness [X, hq]
ch_family_split_result model_hompe_all_q_indep_witness

ch_catalog_axioms outN_is_tournament_of_no_outN_subset
ch_catalog_axioms card_ge_one_plus_three_outdeg_of_antichain
ch_catalog_axioms smallRow_q3_of_no_indep3
ch_catalog_axioms weighted_indep3_q3_of_not_smallRow
ch_catalog_axioms weighted_indep_succ_half_all_q_of_not_smallRow
ch_catalog_axioms carrier_bad_hompe_all_q_indep
ch_catalog_axioms carrier_bad_hompe_all_q_indep_witness
ch_catalog_axioms model_hompe_all_q_indep_witness
ch_catalog_axioms carrier_bad_cycle_exterior_indep_all_q
ch_catalog_axioms schur_equalizer_vec_formula
ch_catalog_axioms centered_inv_step_identities
ch_catalog_axioms centered_inv_entry_box_bounds
ch_catalog_axioms qfree_centered_inv_trace_law

end LeanCH.BR.Closure.WeightedQ3IndepAndEndpointLaws
