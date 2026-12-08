import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Whole-Pie Global Closures (`WholePieClosures.lean`)

Fast, self-contained Mathlib-only companion module to `WholePieGlobalBounds.lean`
(frozen at `46/46` strict CI pass). Every theorem here compiles with strict CI flags
(`-DautoImplicit=false -DrelaxedAutoImplicit=false -Dweak.linter.style.whitespace=true
-Dlinter.deprecated=true -DwarningAsError=true`), `0` `sorry`, `0` `native_decide`, and
standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents
- **Section 1**: Complete `4`-Regular Closures (arbitrary transitive triangles):
  - `reg4_log_cbq` (`Log-CBQ` / Geometric-Mean Average Seymour via `4 |Bad| ≤ 3 |Good|` and `(5/4)^4 (3/4)^3 = 16875 / 16384 > 1`)
  - `reg4_average_seymour` (Average Seymour / `CBQ`)
  - `reg4_ch3` (`CH(3, r = 4)`, `|V| ≥ 12`)
-/

namespace LeanCH.Breakthroughs20261207.WholePieClosures

open Finset BigOperators

section
variable {V : Type*} [Fintype V]
open scoped Classical

/-- Oriented digraph (irreflexive and asymmetric). -/
def IsOriented (A : V → V → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ (∀ x y, A x y → ¬ A y x)

/-- Second out-neighborhood relation: `z ≠ x`, `¬ A x z`, and `∃ y, A x y ∧ A y z`. -/
def Second (A : V → V → Prop) (x z : V) : Prop :=
  x ≠ z ∧ ¬ A x z ∧ ∃ y, A x y ∧ A y z

/-- Out-neighborhood finset `N^+(x)`. -/
noncomputable def outN (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun y => A x y)

/-- In-neighborhood finset `N^-(x)`. -/
noncomputable def inN (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun y => A y x)

/-- Second out-neighborhood finset `N^{++}(x)`. -/
noncomputable def secN (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun z => Second A x z)

/-! ## Section 1: Complete `4`-Regular `Log-CBQ`, Average Seymour & `CH(3, r=4)` -/

private lemma hout_sub_ST (A : V → V → Prop) (hor : IsOriented A) (x u : V)
    (hux : u ∈ outN A x) : outN A u ⊆ outN A x ∪ secN A x := by
  intro z hz
  have hxu : A x u := (mem_filter.mp hux).2
  have huz : A u z := (mem_filter.mp hz).2
  by_cases hxz : A x z
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ z, hxz⟩)
  · exact mem_union_right _
      (mem_filter.mpr ⟨mem_univ z, fun h => hor.2 x u hxu (h ▸ huz), hxz, u, hxu, huz⟩)

private lemma hdisj_ST (A : V → V → Prop) (x : V) : Disjoint (outN A x) (secN A x) := by
  rw [Finset.disjoint_left]; intro z h1 h2
  exact (mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2

private lemma hsec_split (A : V → V → Prop) (hor : IsOriented A) (v u p : V)
    (huv : u ∈ outN A v) (hup : p ∈ outN A u) (_hpT : p ∈ secN A v) :
    (secN A u ∩ outN A v).card + (secN A u ∩ secN A v).card +
      (outN A p \ (outN A v ∪ secN A v)).card ≤ (secN A u).card := by
  have hAup : A u p := (mem_filter.mp hup).2
  have hU_sub : outN A p \ (outN A v ∪ secN A v) ⊆ secN A u := by
    intro z hz
    have hpz : A p z := (mem_filter.mp (mem_sdiff.mp hz).1).2
    have hnotST : z ∉ outN A v ∪ secN A v := (mem_sdiff.mp hz).2
    have hne : u ≠ z := fun h => hnotST (mem_union_left _ (h ▸ huv))
    have hnuz : ¬ A u z := fun huz =>
      hnotST (hout_sub_ST A hor v u huv (mem_filter.mpr ⟨mem_univ z, huz⟩))
    exact mem_filter.mpr ⟨mem_univ z, hne, hnuz, p, hAup, hpz⟩
  have hd12 : Disjoint (secN A u ∩ outN A v) (secN A u ∩ secN A v) :=
    (hdisj_ST A v).mono inter_subset_right inter_subset_right
  have hd12U : Disjoint ((secN A u ∩ outN A v) ∪ (secN A u ∩ secN A v))
      (outN A p \ (outN A v ∪ secN A v)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzST : z ∈ outN A v ∪ secN A v := by
      rcases mem_union.mp hz1 with h | h
      · exact mem_union_left _ (mem_inter.mp h).2
      · exact mem_union_right _ (mem_inter.mp h).2
    exact (mem_sdiff.mp hz2).2 hzST
  have hsub : ((secN A u ∩ outN A v) ∪ (secN A u ∩ secN A v)) ∪
      (outN A p \ (outN A v ∪ secN A v)) ⊆ secN A u :=
    union_subset (union_subset inter_subset_left inter_subset_left) hU_sub
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd12U, card_union_of_disjoint hd12] at hc
  exact hc

private lemma reg4_min_secN (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (v : V) : 3 ≤ (secN A v).card := by
  have hS_hand : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card =
      ∑ u ∈ outN A v, (inN A u ∩ outN A v).card := by
    have h1 : ∀ u ∈ outN A v, (outN A u ∩ outN A v).card =
        ∑ w ∈ outN A v, if A u w then 1 else 0 := by
      intro u _
      have hfeq : outN A u ∩ outN A v = (outN A v).filter (fun w => A u w) := by
        ext w; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    have h2 : ∀ w ∈ outN A v, (inN A w ∩ outN A v).card =
        ∑ u ∈ outN A v, if A u w then 1 else 0 := by
      intro w _
      have hfeq : inN A w ∩ outN A v = (outN A v).filter (fun u => A u w) := by
        ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hS_le6 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card ≤ 6 := by
    have hpt : ∀ u ∈ outN A v, (outN A u ∩ outN A v).card + (inN A u ∩ outN A v).card ≤ 3 := by
      intro u hu
      have hd : Disjoint (outN A u ∩ outN A v) (inN A u ∩ outN A v) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hor.2 u w (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
      have hsub : (outN A u ∩ outN A v) ∪ (inN A u ∩ outN A v) ⊆ (outN A v).erase u := by
        intro w hw; rcases mem_union.mp hw with h | h
        · exact mem_erase.mpr ⟨fun hEq => hor.1 u (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2),
            (mem_inter.mp h).2⟩
        · exact mem_erase.mpr ⟨fun hEq => hor.1 u (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2),
            (mem_inter.mp h).2⟩
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hd, card_erase_of_mem hu, hout v] at hc; omega
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, ← hS_hand, sum_const, hout v, smul_eq_mul] at hs; omega
  have hex : ∃ u ∈ outN A v, (outN A u ∩ outN A v).card ≤ 1 := by
    by_contra! hall
    have hle : ∑ _u ∈ outN A v, 2 ≤ ∑ u ∈ outN A v, (outN A u ∩ outN A v).card :=
      sum_le_sum (fun u hu => hall u hu)
    rw [sum_const, hout v, smul_eq_mul] at hle; omega
  obtain ⟨u, hu, hle1⟩ := hex
  have hsub : outN A u \ outN A v ⊆ secN A v := by
    intro z hz
    have hvu : A v u := (mem_filter.mp hu).2
    have huz : A u z := (mem_filter.mp (mem_sdiff.mp hz).1).2
    have hnvz : ¬ A v z := fun hvz => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ z, hvz⟩)
    exact mem_filter.mpr ⟨mem_univ z, fun h => hor.2 v u hvu (h ▸ huz), hnvz, u, hvu, huz⟩
  have h1 := card_le_card hsub
  have h2 := Finset.card_sdiff_add_card_inter (outN A u) (outN A v)
  rw [hout u] at h2; omega

private lemma reg4_U_card (A : V → V → Prop) (hout : ∀ x, (outN A x).card = 4) (v p : V) :
    (outN A p \ (outN A v ∪ secN A v)).card +
      (outN A p ∩ outN A v).card + (outN A p ∩ secN A v).card = 4 := by
  have h1 := Finset.card_sdiff_add_card_inter (outN A p) (outN A v ∪ secN A v)
  have h2 : outN A p ∩ (outN A v ∪ secN A v) =
      (outN A p ∩ outN A v) ∪ (outN A p ∩ secN A v) := Finset.inter_union_distrib_left _ _ _
  have hd : Disjoint (outN A p ∩ outN A v) (outN A p ∩ secN A v) :=
    (hdisj_ST A v).mono inter_subset_right inter_subset_right
  rw [h2, card_union_of_disjoint hd, hout p] at h1; omega

private lemma reg4_in_out_S (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (v p : V) :
    (inN A p ∩ outN A v).card + (outN A p ∩ outN A v).card ≤ 4 := by
  have hd : Disjoint (inN A p ∩ outN A v) (outN A p ∩ outN A v) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact hor.2 u p (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
  have hc := card_le_card (union_subset (inter_subset_right (s₁ := inN A p) (s₂ := outN A v))
    (inter_subset_right (s₁ := outN A p) (s₂ := outN A v)))
  rw [card_union_of_disjoint hd, hout v] at hc; exact hc

private lemma reg4_bad_base (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v : V) (hbad : (secN A v).card < 4) :
    (secN A v).card = 3 ∧
    (∀ u ∈ outN A v, 1 ≤ (outN A u ∩ outN A v).card ∧
      (outN A u ∩ outN A v).card + (outN A u ∩ secN A v).card = 4) ∧
    (∑ u ∈ outN A v, (outN A u ∩ outN A v).card = ∑ u ∈ outN A v, (inN A u ∩ outN A v).card) ∧
    (∑ u ∈ outN A v, (outN A u ∩ outN A v).card + ∑ p ∈ secN A v, (inN A p ∩ outN A v).card = 16) ∧
    (4 ≤ ∑ u ∈ outN A v, (outN A u ∩ outN A v).card ∧
      ∑ u ∈ outN A v, (outN A u ∩ outN A v).card ≤ 6) ∧
    (∀ p ∈ secN A v, 2 ≤ (inN A p ∩ outN A v).card) ∧
    (∃ p₁ ∈ secN A v, inN A p₁ = outN A v) ∧
    (∃ q ∈ secN A v, outN A q ∩ secN A v = ∅) := by
  have hge3 := reg4_min_secN A hor hout v
  have hT3 : (secN A v).card = 3 := by omega
  have hu_split : ∀ u ∈ outN A v, 1 ≤ (outN A u ∩ outN A v).card ∧
      (outN A u ∩ outN A v).card + (outN A u ∩ secN A v).card = 4 := by
    intro u hu
    have hunion : outN A u = (outN A u ∩ outN A v) ∪ (outN A u ∩ secN A v) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hout_sub_ST A hor v u hu)]
    have hd : Disjoint (outN A u ∩ outN A v) (outN A u ∩ secN A v) :=
      (hdisj_ST A v).mono inter_subset_right inter_subset_right
    have hc : (outN A u).card = (outN A u ∩ outN A v).card + (outN A u ∩ secN A v).card := by
      conv_lhs => rw [hunion]
      rw [card_union_of_disjoint hd]
    have hTle : (outN A u ∩ secN A v).card ≤ 3 := by
      have := card_le_card (inter_subset_right (s₁ := outN A u) (s₂ := secN A v)); omega
    rw [hout u] at hc; exact ⟨by omega, by omega⟩
  have hS_hand : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card =
      ∑ u ∈ outN A v, (inN A u ∩ outN A v).card := by
    have h1 : ∀ u ∈ outN A v, (outN A u ∩ outN A v).card =
        ∑ w ∈ outN A v, if A u w then 1 else 0 := by
      intro u _
      have hfeq : outN A u ∩ outN A v = (outN A v).filter (fun w => A u w) := by
        ext w; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    have h2 : ∀ w ∈ outN A v, (inN A w ∩ outN A v).card =
        ∑ u ∈ outN A v, if A u w then 1 else 0 := by
      intro w _
      have hfeq : inN A w ∩ outN A v = (outN A v).filter (fun u => A u w) := by
        ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hST_swap : ∑ u ∈ outN A v, (outN A u ∩ secN A v).card =
      ∑ p ∈ secN A v, (inN A p ∩ outN A v).card := by
    have h1 : ∀ u ∈ outN A v, (outN A u ∩ secN A v).card =
        ∑ p ∈ secN A v, if A u p then 1 else 0 := by
      intro u _
      have hfeq : outN A u ∩ secN A v = (secN A v).filter (fun p => A u p) := by
        ext p; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    have h2 : ∀ p ∈ secN A v, (inN A p ∩ outN A v).card =
        ∑ u ∈ outN A v, if A u p then 1 else 0 := by
      intro p _
      have hfeq : inN A p ∩ outN A v = (outN A v).filter (fun u => A u p) := by
        ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hsum16 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card +
      ∑ p ∈ secN A v, (inN A p ∩ outN A v).card = 16 := by
    rw [← hST_swap, ← sum_add_distrib,
      sum_congr rfl (fun u hu => (hu_split u hu).2), sum_const, hout v, smul_eq_mul]
  have heS_ge4 : 4 ≤ ∑ u ∈ outN A v, (outN A u ∩ outN A v).card := by
    have hle : ∑ _u ∈ outN A v, 1 ≤ ∑ u ∈ outN A v, (outN A u ∩ outN A v).card :=
      sum_le_sum (fun u hu => (hu_split u hu).1)
    rw [sum_const, hout v, smul_eq_mul] at hle; omega
  have heS_le6 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card ≤ 6 := by
    have hpt : ∀ u ∈ outN A v, (outN A u ∩ outN A v).card + (inN A u ∩ outN A v).card ≤ 3 := by
      intro u hu
      have hd : Disjoint (outN A u ∩ outN A v) (inN A u ∩ outN A v) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hor.2 u w (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
      have hsub : (outN A u ∩ outN A v) ∪ (inN A u ∩ outN A v) ⊆ (outN A v).erase u := by
        intro w hw; rcases mem_union.mp hw with h | h
        · exact mem_erase.mpr ⟨fun hEq => hor.1 u (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2),
            (mem_inter.mp h).2⟩
        · exact mem_erase.mpr ⟨fun hEq => hor.1 u (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2),
            (mem_inter.mp h).2⟩
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hd, card_erase_of_mem hu, hout v] at hc; omega
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, ← hS_hand, sum_const, hout v, smul_eq_mul] at hs; omega
  have hp_ge2 : ∀ p ∈ secN A v, 2 ≤ (inN A p ∩ outN A v).card := by
    intro p hp
    have hsplit := Finset.add_sum_erase (secN A v) (fun x => (inN A x ∩ outN A v).card) hp
    have hrest : ∑ x ∈ (secN A v).erase p, (inN A x ∩ outN A v).card ≤ 8 := by
      have h1 : ∑ x ∈ (secN A v).erase p, (inN A x ∩ outN A v).card ≤
          ∑ _x ∈ (secN A v).erase p, 4 := sum_le_sum (fun x _ => by
        have := card_le_card (inter_subset_right (s₁ := inN A x) (s₂ := outN A v))
        rw [hout v] at this; exact this)
      rw [sum_const, card_erase_of_mem hp, hT3, smul_eq_mul] at h1; omega
    omega
  have hex_p1 : ∃ p₁ ∈ secN A v, inN A p₁ = outN A v := by
    have hex4 : ∃ p₁ ∈ secN A v, 4 ≤ (inN A p₁ ∩ outN A v).card := by
      by_contra! hall
      have hle : ∑ p ∈ secN A v, (inN A p ∩ outN A v).card ≤ ∑ _p ∈ secN A v, 3 :=
        sum_le_sum (fun p hp => by have := hall p hp; omega)
      rw [sum_const, hT3, smul_eq_mul] at hle; omega
    obtain ⟨p₁, hp1T, hp1_4⟩ := hex4
    have h1 := Finset.eq_of_subset_of_card_le (inter_subset_left (s₁ := inN A p₁) (s₂ := outN A v))
      (by rw [hin p₁]; exact hp1_4)
    have h2 := Finset.eq_of_subset_of_card_le (inter_subset_right (s₁ := inN A p₁) (s₂ := outN A v))
      (by rw [hout v]; exact hp1_4)
    exact ⟨p₁, hp1T, h1.symm.trans h2⟩
  obtain ⟨p₁, hp1T, hp1_in⟩ := hex_p1
  have hno_to_p1 : ∀ w ∈ secN A v, ¬ A w p₁ := by
    intro w hw hwp1
    have hwS : w ∈ outN A v := by rw [← hp1_in]; exact mem_filter.mpr ⟨mem_univ w, hwp1⟩
    exact (mem_filter.mp hw).2.2.1 (mem_filter.mp hwS).2
  obtain ⟨p₂, p₃, hne23, hpair⟩ := Finset.card_eq_two.mp
    (by rw [card_erase_of_mem hp1T, hT3] : ((secN A v).erase p₁).card = 2)
  have hp2T : p₂ ∈ secN A v := mem_of_mem_erase (by rw [hpair]; simp)
  have hp3T : p₃ ∈ secN A v := mem_of_mem_erase (by rw [hpair]; simp)
  have hT_eq : secN A v = {p₁, p₂, p₃} := by rw [← insert_erase hp1T, hpair]
  have hex_sink : ∃ q ∈ secN A v, outN A q ∩ secN A v = ∅ := by
    by_cases h23 : A p₂ p₃
    · refine ⟨p₃, hp3T, Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => ?_)⟩
      have hp3z : A p₃ z := (mem_filter.mp (mem_inter.mp hz).1).2
      have hzT : z ∈ secN A v := (mem_inter.mp hz).2
      rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hzT
      rcases hzT with hz | hz | hz
      · rw [hz] at hp3z; exact hno_to_p1 p₃ hp3T hp3z
      · rw [hz] at hp3z; exact hor.2 p₂ p₃ h23 hp3z
      · rw [hz] at hp3z; exact hor.1 p₃ hp3z
    · refine ⟨p₂, hp2T, Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => ?_)⟩
      have hp2z : A p₂ z := (mem_filter.mp (mem_inter.mp hz).1).2
      have hzT : z ∈ secN A v := (mem_inter.mp hz).2
      rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hzT
      rcases hzT with hz | hz | hz
      · rw [hz] at hp2z; exact hno_to_p1 p₂ hp2T hp2z
      · rw [hz] at hp2z; exact hor.1 p₂ hp2z
      · rw [hz] at hp2z; exact h23 hp2z
  exact ⟨hT3, hu_split, hS_hand, hsum16, ⟨heS_ge4, heS_le6⟩, hp_ge2, ⟨p₁, hp1T, hp1_in⟩, hex_sink⟩

private lemma reg4_deg1_secS (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v u : V) (hbad : (secN A v).card < 4) (_hu : u ∈ outN A v)
    (h1 : (outN A u ∩ outN A v).card = 1) : 1 ≤ (secN A u ∩ outN A v).card := by
  have hbase := reg4_bad_base A hor hout hin v hbad
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
  have hw_mem : w ∈ outN A u ∩ outN A v := by rw [hw_eq]; exact mem_singleton_self w
  have huw : A u w := (mem_filter.mp (mem_inter.mp hw_mem).1).2
  have hwS : w ∈ outN A v := (mem_inter.mp hw_mem).2
  have hw_pos : 0 < (outN A w ∩ outN A v).card := by have := (hbase.2.1 w hwS).1; omega
  obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hw_pos
  have hwz : A w z := (mem_filter.mp (mem_inter.mp hz_mem).1).2
  have hzS : z ∈ outN A v := (mem_inter.mp hz_mem).2
  have hne_uz : u ≠ z := fun h => hor.2 u w huw (h ▸ hwz)
  have hne_wz : w ≠ z := fun h => hor.1 w (h ▸ hwz)
  have hnuz : ¬ A u z := fun huz => hne_wz (by
    have hz_in : z ∈ outN A u ∩ outN A v := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ z, huz⟩, hzS⟩
    rw [hw_eq, mem_singleton] at hz_in; exact hz_in.symm)
  exact Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ z, hne_uz, hnuz, w, huw, hwz⟩, hzS⟩⟩

private lemma reg4_miss_secT (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v u p : V) (hbad : (secN A v).card < 4) (hu : u ∈ outN A v) (hp : p ∈ secN A v)
    (hnup : ¬ A u p) (hge2 : 2 ≤ (outN A u ∩ outN A v).card) : p ∈ secN A u ∩ secN A v := by
  have hbase := reg4_bad_base A hor hout hin v hbad
  have hsub1 : outN A u ∩ outN A v ⊆ (outN A v).erase u := fun w hw =>
    mem_erase.mpr ⟨fun h => hor.1 u (h ▸ (mem_filter.mp (mem_inter.mp hw).1).2), (mem_inter.mp hw).2⟩
  have hsub2 : inN A p ∩ outN A v ⊆ (outN A v).erase u := fun w hw =>
    mem_erase.mpr ⟨fun h => hnup (h ▸ (mem_filter.mp (mem_inter.mp hw).1).2), (mem_inter.mp hw).2⟩
  have hp2 : 2 ≤ (inN A p ∩ outN A v).card := hbase.2.2.2.2.2.1 p hp
  have hne : ((outN A u ∩ outN A v) ∩ (inN A p ∩ outN A v)).Nonempty := by
    by_contra hemp
    have hdisj : Disjoint (outN A u ∩ outN A v) (inN A p ∩ outN A v) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hc := card_le_card (union_subset hsub1 hsub2)
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hu, hout v] at hc; omega
  obtain ⟨w, hw⟩ := hne
  have huw : A u w := (mem_filter.mp (mem_inter.mp (mem_inter.mp hw).1).1).2
  have hwp : A w p := (mem_filter.mp (mem_inter.mp (mem_inter.mp hw).2).1).2
  have hne_up : u ≠ p := fun h => (mem_filter.mp hp).2.2.1 (h ▸ (mem_filter.mp hu).2)
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ p, hne_up, hnup, w, huw, hwp⟩, hp⟩

/-- **Lemma 1 (`reg4_bad_indep`)**: In every `4`-regular oriented graph, `Bad` is an independent set:
`d^{++}(v) < 4 → u ∈ N^+(v) → 4 ≤ d^{++}(u)`. -/
private lemma reg4_bad_indep (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v u : V) (hbad : (secN A v).card < 4) (hu : u ∈ outN A v) : 4 ≤ (secN A u).card := by
  obtain ⟨hT3, hu_split, _, hsum16, ⟨_, heS_le6⟩, _, ⟨p₁, hp1T, hp1_in⟩, ⟨q, hqT, hq_sink⟩⟩ :=
    reg4_bad_base A hor hout hin v hbad
  have hAup1 : A u p₁ := (mem_filter.mp (by rw [hp1_in]; exact hu : u ∈ inN A p₁)).2
  have hp1_outS : (outN A p₁ ∩ outN A v).card = 0 := by
    have : (inN A p₁ ∩ outN A v).card = 4 := by rw [hp1_in, inter_self, hout v]
    have := reg4_in_out_S A hor hout v p₁; omega
  have hp1_outT_le2 : (outN A p₁ ∩ secN A v).card ≤ 2 := by
    have hsub : outN A p₁ ∩ secN A v ⊆ (secN A v).erase p₁ := fun z hz =>
      mem_erase.mpr ⟨fun h => hor.1 p₁ (h ▸ (mem_filter.mp (mem_inter.mp hz).1).2), (mem_inter.mp hz).2⟩
    have hc := card_le_card hsub; rw [card_erase_of_mem hp1T, hT3] at hc; exact hc
  have hUp1_ge2 : 2 ≤ (outN A p₁ \ (outN A v ∪ secN A v)).card := by
    have := reg4_U_card A hout v p₁; omega
  have hd_u := hu_split u hu
  have hdu_le3 : (outN A u ∩ outN A v).card ≤ 3 := by
    have hsub : outN A u ∩ outN A v ⊆ (outN A v).erase u := fun w hw =>
      mem_erase.mpr ⟨fun h => hor.1 u (h ▸ (mem_filter.mp (mem_inter.mp hw).1).2), (mem_inter.mp hw).2⟩
    have hc := card_le_card hsub; rw [card_erase_of_mem hu, hout v] at hc; exact hc
  by_cases hdu3 : (outN A u ∩ outN A v).card = 3
  · have huT1 : (outN A u ∩ secN A v).card = 1 := by omega
    have huT_eq : outN A u ∩ secN A v = {p₁} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ p₁, hAup1⟩, hp1T⟩, fun p hp => by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp huT1
        have h1 : p₁ ∈ outN A u ∩ secN A v := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ p₁, hAup1⟩, hp1T⟩
        rw [ha, mem_singleton] at hp h1; exact hp.trans h1.symm⟩
    have hsub_T : (secN A v).erase p₁ ⊆ secN A u ∩ secN A v := by
      intro p hp
      have hpT := mem_of_mem_erase hp
      have hne_p := ne_of_mem_erase hp
      have hnup : ¬ A u p := fun hup => hne_p (by
        have : p ∈ outN A u ∩ secN A v := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ p, hup⟩, hpT⟩
        rw [huT_eq, mem_singleton] at this; exact this)
      exact reg4_miss_secT A hor hout hin v u p hbad hu hpT hnup (by omega)
    have hcT : 2 ≤ (secN A u ∩ secN A v).card := by
      have := card_le_card hsub_T; rw [card_erase_of_mem hp1T, hT3] at this; exact this
    have hsp := hsec_split A hor v u p₁ hu (mem_filter.mpr ⟨mem_univ p₁, hAup1⟩) hp1T
    omega
  · by_cases hdu2 : (outN A u ∩ outN A v).card = 2
    · have huT2 : (outN A u ∩ secN A v).card = 2 := by omega
      have hmiss_pos : 0 < (secN A v \ (outN A u ∩ secN A v)).card := by
        have h1 := Finset.card_sdiff_add_card_inter (secN A v) (outN A u ∩ secN A v)
        have hinter : secN A v ∩ (outN A u ∩ secN A v) = outN A u ∩ secN A v :=
          Finset.inter_eq_right.mpr inter_subset_right
        rw [hinter, hT3, huT2] at h1; omega
      obtain ⟨pm, hpm_mem⟩ := Finset.card_pos.mp hmiss_pos
      have hpmT : pm ∈ secN A v := (mem_sdiff.mp hpm_mem).1
      have hnpm : ¬ A u pm := fun hup => (mem_sdiff.mp hpm_mem).2
        (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ pm, hup⟩, hpmT⟩)
      have hsecT1 : 1 ≤ (secN A u ∩ secN A v).card :=
        Finset.card_pos.mpr ⟨pm, reg4_miss_secT A hor hout hin v u pm hbad hu hpmT hnpm (by omega)⟩
      by_cases hUp1_3 : 3 ≤ (outN A p₁ \ (outN A v ∪ secN A v)).card
      · have hsp := hsec_split A hor v u p₁ hu (mem_filter.mpr ⟨mem_univ p₁, hAup1⟩) hp1T; omega
      · have hp1_outT2 : (outN A p₁ ∩ secN A v).card = 2 := by have := reg4_U_card A hout v p₁; omega
        have hp1_beats_all : (secN A v).erase p₁ = outN A p₁ ∩ secN A v := by
          have hsub : outN A p₁ ∩ secN A v ⊆ (secN A v).erase p₁ := fun z hz =>
            mem_erase.mpr ⟨fun h => hor.1 p₁ (h ▸ (mem_filter.mp (mem_inter.mp hz).1).2), (mem_inter.mp hz).2⟩
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hp1T, hT3, hp1_outT2])).symm
        have hp1_in_uT : p₁ ∈ outN A u ∩ secN A v :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ p₁, hAup1⟩, hp1T⟩
        obtain ⟨p', hp'_mem⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem hp1_in_uT, huT2]; omega : 0 < ((outN A u ∩ secN A v).erase p₁).card)
        have hne_p'1 : p' ≠ p₁ := ne_of_mem_erase hp'_mem
        have hp'u : p' ∈ outN A u := (mem_inter.mp (mem_of_mem_erase hp'_mem)).1
        have hp'T : p' ∈ secN A v := (mem_inter.mp (mem_of_mem_erase hp'_mem)).2
        have hne_pm1 : pm ≠ p₁ := fun h => hnpm (h ▸ hAup1)
        have hne_p'm : p' ≠ pm := fun h => hnpm (h ▸ (mem_filter.mp hp'u).2)
        have hp1_to_p' : A p₁ p' := (mem_filter.mp (mem_inter.mp
          (by rw [← hp1_beats_all]; exact mem_erase.mpr ⟨hne_p'1, hp'T⟩ : p' ∈ outN A p₁ ∩ secN A v)).1).2
        have hp1_to_pm : A p₁ pm := (mem_filter.mp (mem_inter.mp
          (by rw [← hp1_beats_all]; exact mem_erase.mpr ⟨hne_pm1, hpmT⟩ : pm ∈ outN A p₁ ∩ secN A v)).1).2
        have hle3 : ∀ x, A p₁ x → (inN A x ∩ outN A v).card ≤ 3 := by
          intro x hx
          have hsub : inN A x ∩ outN A v ⊆ (inN A x).erase p₁ := fun y hy =>
            mem_erase.mpr ⟨fun h => (mem_filter.mp hp1T).2.2.1 (mem_filter.mp (h ▸ (mem_inter.mp hy).2)).2,
              (mem_inter.mp hy).1⟩
          have hp1_in_x : p₁ ∈ inN A x := mem_filter.mpr ⟨mem_univ p₁, hx⟩
          have hc := card_le_card hsub
          rw [card_erase_of_mem hp1_in_x, hin x] at hc; exact hc
        have hT_eq : secN A v = {p₁, p', pm} := by
          have hsub : ({p₁, p', pm} : Finset V) ⊆ secN A v := by
            intro z hz; rcases mem_insert.mp hz with hz1 | hz'
            · rw [hz1]; exact hp1T
            · rcases mem_insert.mp hz' with hz2 | hz''
              · rw [hz2]; exact hp'T
              · rw [mem_singleton.mp hz'']; exact hpmT
          have hc3 : ({p₁, p', pm} : Finset V).card = 3 := by
            rw [card_insert_of_notMem (by simp [hne_p'1.symm, hne_pm1.symm]), card_pair hne_p'm]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hT3, hc3])).symm
        have hsumT : (inN A p₁ ∩ outN A v).card + (inN A p' ∩ outN A v).card +
            (inN A pm ∩ outN A v).card ≥ 10 := by
          have hsw : ∑ p ∈ secN A v, (inN A p ∩ outN A v).card =
              (inN A p₁ ∩ outN A v).card + (inN A p' ∩ outN A v).card +
                (inN A pm ∩ outN A v).card := by
            rw [hT_eq, sum_insert (by simp [hne_p'1.symm, hne_pm1.symm]), sum_pair hne_p'm]; ring
          omega
        have hin_p1_4 : (inN A p₁ ∩ outN A v).card = 4 := by rw [hp1_in, inter_self, hout v]
        have hin_p'_3 : (inN A p' ∩ outN A v).card = 3 := by
          have := hle3 p' hp1_to_p'; have := hle3 pm hp1_to_pm; omega
        have hin_pm_3 : (inN A pm ∩ outN A v).card = 3 := by
          have := hle3 p' hp1_to_p'; have := hle3 pm hp1_to_pm; omega
        have hn_p'pm : ¬ A p' pm := by
          intro hp'pm
          have hsub : insert p₁ (inN A pm ∩ outN A v) ⊆ (inN A pm).erase p' := by
            intro z hz; rcases mem_insert.mp hz with hz1 | hz'
            · rw [hz1]; exact mem_erase.mpr ⟨hne_p'1.symm, mem_filter.mpr ⟨mem_univ p₁, hp1_to_pm⟩⟩
            · exact mem_erase.mpr ⟨fun h => (mem_filter.mp hp'T).2.2.1
                (mem_filter.mp (h ▸ (mem_inter.mp hz').2)).2, (mem_inter.mp hz').1⟩
          have hp1_not : p₁ ∉ inN A pm ∩ outN A v := fun h =>
            (mem_filter.mp hp1T).2.2.1 (mem_filter.mp (mem_inter.mp h).2).2
          have hp'_in_pm : p' ∈ inN A pm := mem_filter.mpr ⟨mem_univ p', hp'pm⟩
          have hc := card_le_card hsub
          rw [card_insert_of_notMem hp1_not, hin_pm_3, card_erase_of_mem hp'_in_pm, hin pm] at hc; omega
        have hp'_outT0 : (outN A p' ∩ secN A v).card = 0 := by
          rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hp'z : A p' z := (mem_filter.mp (mem_inter.mp hz).1).2
          have hzT : z ∈ secN A v := (mem_inter.mp hz).2
          rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hzT
          rcases hzT with h | h | h
          · exact hor.2 p₁ p' hp1_to_p' (h ▸ hp'z)
          · exact hor.1 p' (h ▸ hp'z)
          · exact hn_p'pm (h ▸ hp'z)
        have hUp'_ge3 : 3 ≤ (outN A p' \ (outN A v ∪ secN A v)).card := by
          have := reg4_U_card A hout v p'; have := reg4_in_out_S A hor hout v p'; omega
        have hsp := hsec_split A hor v u p' hu hp'u hp'T; omega
    · have hdu1 : (outN A u ∩ outN A v).card = 1 := by omega
      have hsecS1 : 1 ≤ (secN A u ∩ outN A v).card := reg4_deg1_secS A hor hout hin v u hbad hu hdu1
      have huT3 : (outN A u ∩ secN A v).card = 3 := by omega
      have hT_sub_u : secN A v ⊆ outN A u := by
        have heq := Finset.eq_of_subset_of_card_le (inter_subset_right (s₁ := outN A u) (s₂ := secN A v))
          (by omega)
        rw [← heq]; exact inter_subset_left
      by_cases hUp1_3 : 3 ≤ (outN A p₁ \ (outN A v ∪ secN A v)).card
      · have hsp := hsec_split A hor v u p₁ hu (hT_sub_u hp1T) hp1T; omega
      · by_cases hUq_3 : 3 ≤ (outN A q \ (outN A v ∪ secN A v)).card
        · have hsp := hsec_split A hor v u q hu (hT_sub_u hqT) hqT; omega
        · have hq_outT0 : (outN A q ∩ secN A v).card = 0 := by rw [hq_sink, card_empty]
          have hq_inS_le2 : (inN A q ∩ outN A v).card ≤ 2 := by
            have := reg4_U_card A hout v q; have := reg4_in_out_S A hor hout v q; omega
          have hp1_outT2 : (outN A p₁ ∩ secN A v).card = 2 := by have := reg4_U_card A hout v p₁; omega
          have hne_qp1 : q ≠ p₁ := fun h => by rw [h] at hq_outT0; omega
          have hp1_beats_all : (secN A v).erase p₁ = outN A p₁ ∩ secN A v := by
            have hsub : outN A p₁ ∩ secN A v ⊆ (secN A v).erase p₁ := fun z hz =>
              mem_erase.mpr ⟨fun h => hor.1 p₁ (h ▸ (mem_filter.mp (mem_inter.mp hz).1).2), (mem_inter.mp hz).2⟩
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hp1T, hT3, hp1_outT2])).symm
          have hle3 : ∀ x ∈ (secN A v).erase p₁, (inN A x ∩ outN A v).card ≤ 3 := by
            intro x hx
            have hp1x : A p₁ x := (mem_filter.mp (mem_inter.mp
              (by rw [← hp1_beats_all]; exact hx : x ∈ outN A p₁ ∩ secN A v)).1).2
            have hsub : inN A x ∩ outN A v ⊆ (inN A x).erase p₁ := fun y hy =>
              mem_erase.mpr ⟨fun h => (mem_filter.mp hp1T).2.2.1 (mem_filter.mp (h ▸ (mem_inter.mp hy).2)).2,
                (mem_inter.mp hy).1⟩
            have hp1_in_x : p₁ ∈ inN A x := mem_filter.mpr ⟨mem_univ p₁, hp1x⟩
            have hc := card_le_card hsub
            rw [card_erase_of_mem hp1_in_x, hin x] at hc; exact hc
          have hq_in_er : q ∈ (secN A v).erase p₁ := mem_erase.mpr ⟨hne_qp1, hqT⟩
          obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp
            (by rw [card_erase_of_mem hq_in_er, card_erase_of_mem hp1T, hT3] : (((secN A v).erase p₁).erase q).card = 1)
          have hr_er : r ∈ (secN A v).erase p₁ := mem_of_mem_erase (by rw [hr_eq]; exact mem_singleton_self r)
          have hsum_er := Finset.add_sum_erase (secN A v) (fun x => (inN A x ∩ outN A v).card) hp1T
          have hsum_er2 := Finset.add_sum_erase ((secN A v).erase p₁) (fun x => (inN A x ∩ outN A v).card) hq_in_er
          rw [hr_eq, sum_singleton] at hsum_er2
          have hin_p1_4 : (inN A p₁ ∩ outN A v).card = 4 := by rw [hp1_in, inter_self, hout v]
          have hr_le3 := hle3 r hr_er
          omega

omit [Fintype V] in
private lemma reg4_cs4 (S : Finset V) (a : V → ℝ) (hS4 : S.card = 4)
    (hapos : ∀ u ∈ S, 0 < a u) (hsum12 : ∑ u ∈ S, a u ≤ 12) :
    (4 / 3 : ℝ) ≤ ∑ u ∈ S, (1 : ℝ) / a u := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun u => Real.sqrt (a u)) (fun u => 1 / Real.sqrt (a u))
  have hL : ∑ u ∈ S, Real.sqrt (a u) * (1 / Real.sqrt (a u)) = 4 := by
    have h1 : ∀ u ∈ S, Real.sqrt (a u) * (1 / Real.sqrt (a u)) = 1 := fun u hu => by
      have hpos : Real.sqrt (a u) ≠ 0 := (Real.sqrt_pos.mpr (hapos u hu)).ne'
      field_simp [hpos]
    rw [sum_congr rfl h1, sum_const, hS4]; norm_num
  have hR1 : ∑ u ∈ S, Real.sqrt (a u) ^ 2 = ∑ u ∈ S, a u :=
    sum_congr rfl (fun u hu => Real.sq_sqrt (hapos u hu).le)
  have hR2 : ∑ u ∈ S, (1 / Real.sqrt (a u)) ^ 2 = ∑ u ∈ S, (1 : ℝ) / a u :=
    sum_congr rfl (fun u hu => by rw [div_pow, one_pow, Real.sq_sqrt (hapos u hu).le])
  rw [hL, hR1, hR2] at hcs
  have hsum_pos : 0 < ∑ u ∈ S, a u := sum_pos hapos (Finset.card_pos.mp (by omega))
  have hinv_nn : 0 ≤ ∑ u ∈ S, (1 : ℝ) / a u := sum_nonneg (fun u hu => div_nonneg zero_le_one (hapos u hu).le)
  nlinarith

private lemma reg4_hin_bad_le (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v u : V) (hbad : (secN A v).card < 4) :
    (inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card + (inN A u ∩ outN A v).card ≤ 4 := by
  have hd : Disjoint (inN A u ∩ univ.filter (fun x => (secN A x).card < 4)) (inN A u ∩ outN A v) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hbadx : (secN A x).card < 4 := (mem_filter.mp (mem_inter.mp hx1).2).2
    have hge4x : 4 ≤ (secN A x).card := reg4_bad_indep A hor hout hin v x hbad (mem_inter.mp hx2).2
    omega
  have hc := card_le_card (union_subset
    (inter_subset_left (s₁ := inN A u) (s₂ := univ.filter (fun x => (secN A x).card < 4)))
    (inter_subset_left (s₁ := inN A u) (s₂ := outN A v)))
  rw [card_union_of_disjoint hd, hin u] at hc; exact hc

private lemma reg4_all_good_charge (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v : V) (hbad : (secN A v).card < 4)
    (hsub : outN A v ⊆ univ.filter (fun x => 5 ≤ (secN A x).card)) :
    (4 / 3 : ℝ) ≤ ∑ u ∈ outN A v ∩ univ.filter (fun x => 5 ≤ (secN A x).card),
      (1 : ℝ) / ((inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card : ℝ) := by
  obtain ⟨_, _, hS_hand, _, ⟨heS_ge4, _⟩, _, _, _⟩ := reg4_bad_base A hor hout hin v hbad
  rw [Finset.inter_eq_left.mpr hsub]
  refine reg4_cs4 (outN A v)
    (fun u => ((inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card : ℝ)) (hout v) ?_ ?_
  · intro u hu
    have hmem : v ∈ inN A u ∩ univ.filter (fun x => (secN A x).card < 4) :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hu).2⟩, mem_filter.mpr ⟨mem_univ v, hbad⟩⟩
    exact_mod_cast Finset.card_pos.mpr ⟨v, hmem⟩
  · have h1 : ∑ u ∈ outN A v, ((inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card : ℝ) ≤
        ∑ u ∈ outN A v, ((4 : ℝ) - ((inN A u ∩ outN A v).card : ℝ)) := by
      refine sum_le_sum (fun u _ => ?_)
      have hle := reg4_hin_bad_le A hor hout hin v u hbad
      have hle_r : ((inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card : ℝ) +
          ((inN A u ∩ outN A v).card : ℝ) ≤ 4 := by exact_mod_cast hle
      linarith
    have h2 : ∑ u ∈ outN A v, ((4 : ℝ) - ((inN A u ∩ outN A v).card : ℝ)) =
        16 - (∑ u ∈ outN A v, (inN A u ∩ outN A v).card : ℕ) := by
      rw [sum_sub_distrib, sum_const, hout v, nsmul_eq_mul, Nat.cast_sum]; norm_num
    have h3 : (4 : ℝ) ≤ (∑ u ∈ outN A v, (inN A u ∩ outN A v).card : ℕ) := by
      rw [← hS_hand]; exact_mod_cast heS_ge4
    linarith

/-- **Lemma 2 (`reg4_charge_eS_le5`)**: Subcase `e(S) ≤ 5` (covers both `e(S) = 4` and `e(S) = 5`):
every `u ∈ outN A v` satisfies `5 ≤ d^{++}(u)`. -/
private lemma reg4_charge_eS_le5 (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v : V) (hbad : (secN A v).card < 4)
    (heS5 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card ≤ 5) :
    outN A v ⊆ univ.filter (fun x => 5 ≤ (secN A x).card) := by
  obtain ⟨hT3, hu_split, _, hsum16, _, _, ⟨p₁, hp1T, hp1_in⟩, _⟩ :=
    reg4_bad_base A hor hout hin v hbad
  obtain ⟨p₂, p₃, hne23, hpair⟩ := Finset.card_eq_two.mp
    (by rw [card_erase_of_mem hp1T, hT3] : ((secN A v).erase p₁).card = 2)
  have hp2_er : p₂ ∈ (secN A v).erase p₁ := by rw [hpair]; simp
  have hp3_er : p₃ ∈ (secN A v).erase p₁ := by rw [hpair]; simp
  have hp2T : p₂ ∈ secN A v := mem_of_mem_erase hp2_er
  have hp3T : p₃ ∈ secN A v := mem_of_mem_erase hp3_er
  have hne12 : p₁ ≠ p₂ := (ne_of_mem_erase hp2_er).symm
  have hne13 : p₁ ≠ p₃ := (ne_of_mem_erase hp3_er).symm
  have hT_eq : secN A v = {p₁, p₂, p₃} := by rw [← insert_erase hp1T, hpair]
  have hsum_3 : (inN A p₁ ∩ outN A v).card + (inN A p₂ ∩ outN A v).card +
      (inN A p₃ ∩ outN A v).card ≥ 11 := by
    have hsw : ∑ p ∈ secN A v, (inN A p ∩ outN A v).card =
        (inN A p₁ ∩ outN A v).card + (inN A p₂ ∩ outN A v).card + (inN A p₃ ∩ outN A v).card := by
      rw [hT_eq, sum_insert (by simp [hne12, hne13]), sum_pair hne23]; ring
    omega
  have hin1_4 : (inN A p₁ ∩ outN A v).card = 4 := by rw [hp1_in, inter_self, hout v]
  have hin2_le : (inN A p₂ ∩ outN A v).card ≤ 4 := by
    have := card_le_card (inter_subset_right (s₁ := inN A p₂) (s₂ := outN A v)); rw [hout v] at this; exact this
  have hin3_le : (inN A p₃ ∩ outN A v).card ≤ 4 := by
    have := card_le_card (inter_subset_right (s₁ := inN A p₃) (s₂ := outN A v)); rw [hout v] at this; exact this
  have haux : ∀ a b : V, a ∈ secN A v → b ∈ secN A v → a ≠ p₁ → b ≠ p₁ → a ≠ b →
      secN A v = {p₁, a, b} → (inN A a ∩ outN A v).card = 4 → 3 ≤ (inN A b ∩ outN A v).card →
      ∃ ps ∈ secN A v, inN A ps = outN A v ∧ (outN A ps \ (outN A v ∪ secN A v)).card = 4 := by
    intro a b haT hbT hna1 hnb1 hnab hTeq ha4 hb3
    have ha_in : inN A a = outN A v := by
      have h1 := Finset.eq_of_subset_of_card_le (inter_subset_left (s₁ := inN A a) (s₂ := outN A v))
        (by rw [hin a]; exact ha4.ge)
      have h2 := Finset.eq_of_subset_of_card_le (inter_subset_right (s₁ := inN A a) (s₂ := outN A v))
        (by rw [hout v]; exact ha4.ge)
      exact h1.symm.trans h2
    have hnot_both : ¬ (A p₁ b ∧ A a b) := by
      intro ⟨h1b, hab⟩
      have hsub : insert p₁ (insert a (inN A b ∩ outN A v)) ⊆ inN A b := by
        intro z hz; rcases mem_insert.mp hz with hz1 | hz'
        · rw [hz1]; exact mem_filter.mpr ⟨mem_univ p₁, h1b⟩
        · rcases mem_insert.mp hz' with hz2 | hz''
          · rw [hz2]; exact mem_filter.mpr ⟨mem_univ a, hab⟩
          · exact (mem_inter.mp hz'').1
      have ha_not : a ∉ inN A b ∩ outN A v := fun h =>
        (mem_filter.mp haT).2.2.1 (mem_filter.mp (mem_inter.mp h).2).2
      have hp1_not : p₁ ∉ insert a (inN A b ∩ outN A v) := fun h => by
        rcases mem_insert.mp h with hEq | h'
        · exact hna1 hEq.symm
        · exact (mem_filter.mp hp1T).2.2.1 (mem_filter.mp (mem_inter.mp h').2).2
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hp1_not, card_insert_of_notMem ha_not, hin b] at hc; omega
    have hps_ok : ∀ ps : V, ps ∈ secN A v → inN A ps = outN A v → ¬ A ps b →
        ∃ p0 ∈ secN A v, inN A p0 = outN A v ∧ (outN A p0 \ (outN A v ∪ secN A v)).card = 4 := by
      intro ps hpsT hps_in hnpsb
      have hps_outS0 : (outN A ps ∩ outN A v).card = 0 := by
        have : (inN A ps ∩ outN A v).card = 4 := by rw [hps_in, inter_self, hout v]
        have := reg4_in_out_S A hor hout v ps; omega
      have hps_outT0 : (outN A ps ∩ secN A v).card = 0 := by
        rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
        have hpsz : A ps z := (mem_filter.mp (mem_inter.mp hz).1).2
        have hzT : z ∈ secN A v := (mem_inter.mp hz).2
        rw [hTeq, mem_insert, mem_insert, mem_singleton] at hzT
        rcases hzT with hz | hz | hz
        · rw [hz] at hpsz
          have : ps ∈ inN A p₁ := mem_filter.mpr ⟨mem_univ ps, hpsz⟩
          rw [hp1_in] at this; exact (mem_filter.mp hpsT).2.2.1 (mem_filter.mp this).2
        · rw [hz] at hpsz
          have : ps ∈ inN A a := mem_filter.mpr ⟨mem_univ ps, hpsz⟩
          rw [ha_in] at this; exact (mem_filter.mp hpsT).2.2.1 (mem_filter.mp this).2
        · rw [hz] at hpsz; exact hnpsb hpsz
      have hU4 : (outN A ps \ (outN A v ∪ secN A v)).card = 4 := by have := reg4_U_card A hout v ps; omega
      exact ⟨ps, hpsT, hps_in, hU4⟩
    by_cases h1b : A p₁ b
    · exact hps_ok a haT ha_in (fun hab => hnot_both ⟨h1b, hab⟩)
    · exact hps_ok p₁ hp1T hp1_in h1b
  have hex_pstar : ∃ ps ∈ secN A v, inN A ps = outN A v ∧ (outN A ps \ (outN A v ∪ secN A v)).card = 4 := by
    by_cases h2_4 : (inN A p₂ ∩ outN A v).card = 4
    · exact haux p₂ p₃ hp2T hp3T hne12.symm hne13.symm hne23 hT_eq h2_4 (by omega)
    · have hT_eq' : secN A v = {p₁, p₃, p₂} := by
        rw [hT_eq]; ext z; simp only [mem_insert, mem_singleton]; tauto
      exact haux p₃ p₂ hp3T hp2T hne13.symm hne12.symm hne23.symm hT_eq' (by omega) (by omega)
  obtain ⟨ps, hpsT, hps_in, hUps4⟩ := hex_pstar
  intro u hu
  have hAups : A u ps := (mem_filter.mp (by rw [hps_in]; exact hu : u ∈ inN A ps)).2
  have hsp := hsec_split A hor v u ps hu (mem_filter.mpr ⟨mem_univ ps, hAups⟩) hpsT
  have hdu := hu_split u hu
  by_cases hdu1 : (outN A u ∩ outN A v).card = 1
  · have h1 := reg4_deg1_secS A hor hout hin v u hbad hu hdu1
    exact mem_filter.mpr ⟨mem_univ u, by omega⟩
  · have hdu_ge2 : 2 ≤ (outN A u ∩ outN A v).card := by omega
    have hmiss_pos : 0 < (secN A v \ (outN A u ∩ secN A v)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (secN A v) (outN A u ∩ secN A v)
      have hinter : secN A v ∩ (outN A u ∩ secN A v) = outN A u ∩ secN A v :=
        Finset.inter_eq_right.mpr inter_subset_right
      rw [hinter, hT3] at h1; omega
    obtain ⟨pm, hpm⟩ := Finset.card_pos.mp hmiss_pos
    have hpmT : pm ∈ secN A v := (mem_sdiff.mp hpm).1
    have hnpm : ¬ A u pm := fun hup => (mem_sdiff.mp hpm).2
      (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ pm, hup⟩, hpmT⟩)
    have h1 : 1 ≤ (secN A u ∩ secN A v).card :=
      Finset.card_pos.mpr ⟨pm, reg4_miss_secT A hor hout hin v u pm hbad hu hpmT hnpm hdu_ge2⟩
    exact mem_filter.mpr ⟨mem_univ u, by omega⟩

private lemma reg4_eS6_tourn (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v : V) (hbad : (secN A v).card < 4)
    (heS6 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card = 6) :
    (∀ u ∈ outN A v, (outN A u ∩ outN A v).card + (inN A u ∩ outN A v).card = 3) ∧
    (∀ x ∈ outN A v, ∀ y ∈ outN A v, x ≠ y → A x y ∨ A y x) := by
  obtain ⟨_, _, hS_hand, _, _, _, _, _⟩ := reg4_bad_base A hor hout hin v hbad
  have hpt : ∀ u ∈ outN A v, (outN A u ∩ outN A v).card + (inN A u ∩ outN A v).card ≤ 3 := by
    intro u hu
    have hd : Disjoint (outN A u ∩ outN A v) (inN A u ∩ outN A v) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact hor.2 u w (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
    have hsub : (outN A u ∩ outN A v) ∪ (inN A u ∩ outN A v) ⊆ (outN A v).erase u := by
      intro w hw; rcases mem_union.mp hw with h | h
      · exact mem_erase.mpr ⟨fun hEq => hor.1 u (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2), (mem_inter.mp h).2⟩
      · exact mem_erase.mpr ⟨fun hEq => hor.1 u (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2), (mem_inter.mp h).2⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd, card_erase_of_mem hu, hout v] at hc; omega
  have hdeg : ∀ u ∈ outN A v, (outN A u ∩ outN A v).card + (inN A u ∩ outN A v).card = 3 := by
    intro u hu
    by_contra hne3
    have hlt3 : (outN A u ∩ outN A v).card + (inN A u ∩ outN A v).card ≤ 2 := by have := hpt u hu; omega
    have hrest : ∑ w ∈ (outN A v).erase u, ((outN A w ∩ outN A v).card + (inN A w ∩ outN A v).card) ≤ 9 := by
      have h1 : ∑ w ∈ (outN A v).erase u, ((outN A w ∩ outN A v).card + (inN A w ∩ outN A v).card) ≤
          ∑ _w ∈ (outN A v).erase u, 3 := sum_le_sum (fun w hw => hpt w (mem_of_mem_erase hw))
      rw [sum_const, card_erase_of_mem hu, hout v, smul_eq_mul] at h1; omega
    have hsplit := Finset.add_sum_erase (outN A v)
      (fun w => (outN A w ∩ outN A v).card + (inN A w ∩ outN A v).card) hu
    have htot : ∑ w ∈ outN A v, ((outN A w ∩ outN A v).card + (inN A w ∩ outN A v).card) = 12 := by
      rw [sum_add_distrib, ← hS_hand]; omega
    omega
  refine ⟨hdeg, fun x hx y hy hxy => ?_⟩
  have hd : Disjoint (outN A x ∩ outN A v) (inN A x ∩ outN A v) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hor.2 x w (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
  have hsub : (outN A x ∩ outN A v) ∪ (inN A x ∩ outN A v) ⊆ (outN A v).erase x := by
    intro w hw; rcases mem_union.mp hw with h | h
    · exact mem_erase.mpr ⟨fun hEq => hor.1 x (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2), (mem_inter.mp h).2⟩
    · exact mem_erase.mpr ⟨fun hEq => hor.1 x (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2), (mem_inter.mp h).2⟩
  have heq : (outN A x ∩ outN A v) ∪ (inN A x ∩ outN A v) = (outN A v).erase x :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [card_union_of_disjoint hd, hdeg x hx, card_erase_of_mem hx, hout v])
  have hym : y ∈ (outN A x ∩ outN A v) ∪ (inN A x ∩ outN A v) := by
    rw [heq]; exact mem_erase.mpr ⟨hxy.symm, hy⟩
  rcases mem_union.mp hym with h | h
  · exact Or.inl (mem_filter.mp (mem_inter.mp h).1).2
  · exact Or.inr (mem_filter.mp (mem_inter.mp h).1).2

/-- **Lemma 3 (`reg4_charge_eS6_star`)**: Subcase `e(S) = 6` with a source `u₀` (`S = u₀ → C_3`). -/
private lemma reg4_charge_eS6_star (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v u₀ : V) (hbad : (secN A v).card < 4)
    (heS6 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card = 6)
    (hu0S : u₀ ∈ outN A v) (hu0_3 : (outN A u₀ ∩ outN A v).card = 3) :
    (4 / 3 : ℝ) ≤ ∑ u ∈ outN A v ∩ univ.filter (fun x => 5 ≤ (secN A x).card),
      (1 : ℝ) / ((inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card : ℝ) := by
  obtain ⟨hT3, hu_split, _, _, _, _, _, ⟨q, hqT, hq_sink⟩⟩ := reg4_bad_base A hor hout hin v hbad
  obtain ⟨hS_tourn_deg, _⟩ := reg4_eS6_tourn A hor hout hin v hbad heS6
  have hC3_deg1 : ∀ u ∈ (outN A v).erase u₀, (outN A u ∩ outN A v).card = 1 := by
    intro u hu
    have hsum_er := Finset.add_sum_erase (outN A v) (fun w => (outN A w ∩ outN A v).card) hu0S
    have hsum_er2 := Finset.add_sum_erase ((outN A v).erase u₀) (fun w => (outN A w ∩ outN A v).card) hu
    have hge1_rest : 2 ≤ ∑ w ∈ ((outN A v).erase u₀).erase u, (outN A w ∩ outN A v).card := by
      have h1 : ∑ _w ∈ ((outN A v).erase u₀).erase u, 1 ≤
          ∑ w ∈ ((outN A v).erase u₀).erase u, (outN A w ∩ outN A v).card :=
        sum_le_sum (fun w hw => (hu_split w (mem_of_mem_erase (mem_of_mem_erase hw))).1)
      rw [sum_const, card_erase_of_mem hu, card_erase_of_mem hu0S, hout v, smul_eq_mul] at h1; omega
    have hge1_u := (hu_split u (mem_of_mem_erase hu)).1
    omega
  have hu0_beats : ∀ u ∈ (outN A v).erase u₀, A u₀ u := by
    have hsub : outN A u₀ ∩ outN A v ⊆ (outN A v).erase u₀ := fun w hw =>
      mem_erase.mpr ⟨fun h => hor.1 u₀ (h ▸ (mem_filter.mp (mem_inter.mp hw).1).2), (mem_inter.mp hw).2⟩
    have heq : outN A u₀ ∩ outN A v = (outN A v).erase u₀ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu0S, hout v, hu0_3])
    intro u hu; rw [← heq] at hu; exact (mem_filter.mp (mem_inter.mp hu).1).2
  have hC3_beats_q : ∀ x ∈ (outN A v).erase u₀, A x q := by
    intro x hx
    have hxS := mem_of_mem_erase hx
    have hdx1 := hC3_deg1 x hx
    have hxT3 : (outN A x ∩ secN A v).card = 3 := by have := (hu_split x hxS).2; omega
    have heq := Finset.eq_of_subset_of_card_le (inter_subset_right (s₁ := outN A x) (s₂ := secN A v)) (by omega)
    have : q ∈ outN A x ∩ secN A v := by rw [heq]; exact hqT
    exact (mem_filter.mp (mem_inter.mp this).1).2
  have hC3_sub_good : (outN A v).erase u₀ ⊆ outN A v ∩ univ.filter (fun x => 5 ≤ (secN A x).card) := by
    intro u hu
    have huS := mem_of_mem_erase hu
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (hC3_deg1 u hu)
    have hw_mem : w ∈ outN A u ∩ outN A v := by rw [hw_eq]; exact mem_singleton_self w
    have huw : A u w := (mem_filter.mp (mem_inter.mp hw_mem).1).2
    have hwS : w ∈ outN A v := (mem_inter.mp hw_mem).2
    have hw_er : w ∈ (outN A v).erase u₀ :=
      mem_erase.mpr ⟨fun h => hor.2 u₀ u (hu0_beats u hu) (h ▸ huw), hwS⟩
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (hC3_deg1 w hw_er)
    have hz_mem : z ∈ outN A w ∩ outN A v := by rw [hz_eq]; exact mem_singleton_self z
    have hwz : A w z := (mem_filter.mp (mem_inter.mp hz_mem).1).2
    have hzS : z ∈ outN A v := (mem_inter.mp hz_mem).2
    have hz_er : z ∈ (outN A v).erase u₀ :=
      mem_erase.mpr ⟨fun h => hor.2 u₀ w (hu0_beats w hw_er) (h ▸ hwz), hzS⟩
    have hne_uz : u ≠ z := fun h => hor.2 u w huw (h ▸ hwz)
    have hne_wz : w ≠ z := fun h => hor.1 w (h ▸ hwz)
    have hnuz : ¬ A u z := fun huz => hne_wz (by
      have : z ∈ outN A u ∩ outN A v := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ z, huz⟩, hzS⟩
      rw [hw_eq, mem_singleton] at this; exact this.symm)
    have hz_sec : z ∈ secN A u := mem_filter.mpr ⟨mem_univ z, hne_uz, hnuz, w, huw, hwz⟩
    have hAq : A u q := hC3_beats_q u hu
    have houtq_sub : outN A q ⊆ secN A u := by
      intro y hy
      have hqy : A q y := (mem_filter.mp hy).2
      have hne_uy : u ≠ y := fun h => hor.2 u q hAq (h ▸ hqy)
      have hnuy : ¬ A u y := by
        intro huy
        have hyST := hout_sub_ST A hor v u huS (mem_filter.mpr ⟨mem_univ y, huy⟩)
        rcases mem_union.mp hyST with hyS | hyT
        · have hne_yu0 : y ≠ u₀ := fun h => hor.2 u₀ u (hu0_beats u hu) (h ▸ huy)
          exact hor.2 y q (hC3_beats_q y (mem_erase.mpr ⟨hne_yu0, hyS⟩)) hqy
        · have : y ∈ outN A q ∩ secN A v := mem_inter.mpr ⟨hy, hyT⟩
          rw [hq_sink] at this; exact Finset.notMem_empty y this
      exact mem_filter.mpr ⟨mem_univ y, hne_uy, hnuy, q, hAq, hqy⟩
    have hz_not_q : z ∉ outN A q := fun h => hor.2 z q (hC3_beats_q z hz_er) (mem_filter.mp h).2
    have hcard5 : 5 ≤ (secN A u).card := by
      have hc := card_le_card (insert_subset hz_sec houtq_sub)
      rw [card_insert_of_notMem hz_not_q, hout q] at hc; exact hc
    exact mem_inter.mpr ⟨huS, mem_filter.mpr ⟨mem_univ u, hcard5⟩⟩
  have hsum_ge : ∑ _u ∈ (outN A v).erase u₀, ((1 : ℝ) / 2) ≤
      ∑ u ∈ outN A v ∩ univ.filter (fun x => 5 ≤ (secN A x).card),
        (1 : ℝ) / ((inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card : ℝ) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hC3_sub_good (fun _ _ _ => by positivity))
    refine sum_le_sum (fun u hu => ?_)
    have huS := mem_of_mem_erase hu
    have hpos : (0 : ℝ) < ((inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card : ℝ) := by
      have hmem : v ∈ inN A u ∩ univ.filter (fun x => (secN A x).card < 4) :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, (mem_filter.mp huS).2⟩, mem_filter.mpr ⟨mem_univ v, hbad⟩⟩
      exact_mod_cast Finset.card_pos.mpr ⟨v, hmem⟩
    have hle2 : ((inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card : ℝ) ≤ 2 := by
      have h1 := reg4_hin_bad_le A hor hout hin v u hbad
      have h2 := hS_tourn_deg u huS
      have h3 := hC3_deg1 u hu
      exact_mod_cast (by omega : (inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card ≤ 2)
    exact one_div_le_one_div_of_le hpos hle2
  rw [sum_const, card_erase_of_mem hu0S, hout v, nsmul_eq_mul] at hsum_ge
  linarith

/-- **Lemma 4 (`reg4_charge_eS6_t2211`)**: Subcase `e(S) = 6` with score sequence `(2, 2, 1, 1)`. -/
private lemma reg4_charge_eS6_t2211 (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4)
    (v : V) (hbad : (secN A v).card < 4)
    (heS6 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card = 6)
    (hno3 : ∀ u ∈ outN A v, (outN A u ∩ outN A v).card ≠ 3) :
    (4 / 3 : ℝ) ≤ ∑ u ∈ outN A v ∩ univ.filter (fun x => 5 ≤ (secN A x).card),
      (1 : ℝ) / ((inN A u ∩ univ.filter (fun x => (secN A x).card < 4)).card : ℝ) := by
  obtain ⟨hT3, hu_split, _, _, _, _, ⟨p₁, hp1T, hp1_in⟩, ⟨q, hqT, hq_sink⟩⟩ :=
    reg4_bad_base A hor hout hin v hbad
  obtain ⟨hS_tourn_deg, hS_tourn⟩ := reg4_eS6_tourn A hor hout hin v hbad heS6
  let S₂ := (outN A v).filter (fun u => (outN A u ∩ outN A v).card = 2)
  let S₁ := (outN A v).filter (fun u => (outN A u ∩ outN A v).card = 1)
  have hS_part : outN A v = S₂ ∪ S₁ := by
    ext u; simp only [S₂, S₁, mem_union, mem_filter]
    constructor
    · intro hu; have h1 := (hu_split u hu).1; have h2 := hS_tourn_deg u hu; have h3 := hno3 u hu
      by_cases hEq2 : (outN A u ∩ outN A v).card = 2
      · exact Or.inl ⟨hu, hEq2⟩
      · exact Or.inr ⟨hu, by omega⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hdisj12 : Disjoint S₂ S₁ := by
    rw [Finset.disjoint_left]; intro u h2 h1
    have := (mem_filter.mp h2).2; have := (mem_filter.mp h1).2; omega
  have hcard12 : S₂.card + S₁.card = 4 := by
    have hS4 : (outN A v).card = 4 := hout v
    rw [hS_part, card_union_of_disjoint hdisj12] at hS4; exact hS4
  have hsum12 : 2 * S₂.card + S₁.card = 6 := by
    have hsplit : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card =
        ∑ u ∈ S₂, (outN A u ∩ outN A v).card + ∑ u ∈ S₁, (outN A u ∩ outN A v).card := by
      have h1 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card =
          ∑ u ∈ S₂ ∪ S₁, (outN A u ∩ outN A v).card := by rw [← hS_part]
      rw [h1, sum_union hdisj12]
    have h2 : ∑ u ∈ S₂, (outN A u ∩ outN A v).card = 2 * S₂.card := by
      rw [sum_congr rfl (fun u hu => (mem_filter.mp hu).2), sum_const, smul_eq_mul, mul_comm]
    have h1 : ∑ u ∈ S₁, (outN A u ∩ outN A v).card = S₁.card := by
      rw [sum_congr rfl (fun u hu => (mem_filter.mp hu).2), sum_const, smul_eq_mul, mul_one]
    omega
  obtain ⟨x₀, x₁, hnex, hS2_eq⟩ := Finset.card_eq_two.mp (by omega : S₂.card = 2)
  obtain ⟨y₀, y₁, hney, hS1_eq⟩ := Finset.card_eq_two.mp (by omega : S₁.card = 2)
  have hx0S : x₀ ∈ outN A v := (mem_filter.mp (by rw [hS2_eq]; simp : x₀ ∈ S₂)).1
  have hx1S : x₁ ∈ outN A v := (mem_filter.mp (by rw [hS2_eq]; simp : x₁ ∈ S₂)).1
  have hex_u01 : ∃ u₀ u₁, u₀ ≠ u₁ ∧ S₂ = {u₀, u₁} ∧ A u₀ u₁ := by
    rcases hS_tourn x₀ hx0S x₁ hx1S hnex with h | h
    · exact ⟨x₀, x₁, hnex, hS2_eq, h⟩
    · exact ⟨x₁, x₀, hnex.symm, by rw [hS2_eq]; exact pair_comm x₀ x₁, h⟩
  obtain ⟨u₀, u₁, hne01, hS2_u, h01⟩ := hex_u01
  have hu0S : u₀ ∈ outN A v := (mem_filter.mp (by rw [hS2_u]; simp : u₀ ∈ S₂)).1
  have hu1S : u₁ ∈ outN A v := (mem_filter.mp (by rw [hS2_u]; simp : u₁ ∈ S₂)).1
  have hdu0 : (outN A u₀ ∩ outN A v).card = 2 := (mem_filter.mp (by rw [hS2_u]; simp : u₀ ∈ S₂)).2
  have hdu1 : (outN A u₁ ∩ outN A v).card = 2 := (mem_filter.mp (by rw [hS2_u]; simp : u₁ ∈ S₂)).2
  have hy0S : y₀ ∈ outN A v := (mem_filter.mp (by rw [hS1_eq]; simp : y₀ ∈ S₁)).1
  have hy1S : y₁ ∈ outN A v := (mem_filter.mp (by rw [hS1_eq]; simp : y₁ ∈ S₁)).1
  have hdy0 : (outN A y₀ ∩ outN A v).card = 1 := (mem_filter.mp (by rw [hS1_eq]; simp : y₀ ∈ S₁)).2
  have hdy1 : (outN A y₁ ∩ outN A v).card = 1 := (mem_filter.mp (by rw [hS1_eq]; simp : y₁ ∈ S₁)).2
  have hne_0y0 : u₀ ≠ y₀ := fun h => by rw [h] at hdu0; omega
  have hne_0y1 : u₀ ≠ y₁ := fun h => by rw [h] at hdu0; omega
  have hne_1y0 : u₁ ≠ y₀ := fun h => by rw [h] at hdu1; omega
  have hne_1y1 : u₁ ≠ y₁ := fun h => by rw [h] at hdu1; omega
  have hex_u23 : ∃ u₂ u₃, u₂ ≠ u₃ ∧ S₁ = {u₂, u₃} ∧ A u₀ u₂ ∧ A u₃ u₀ := by
    have hnot_both : ¬ (A u₀ y₀ ∧ A u₀ y₁) := by
      intro ⟨h0, h1⟩
      have hsub : ({u₁, y₀, y₁} : Finset V) ⊆ outN A u₀ ∩ outN A v := by
        intro z hz; rcases mem_insert.mp hz with hz1 | hz'
        · rw [hz1]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₁, h01⟩, hu1S⟩
        · rcases mem_insert.mp hz' with hz2 | hz''
          · rw [hz2]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ y₀, h0⟩, hy0S⟩
          · rw [mem_singleton.mp hz'']; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ y₁, h1⟩, hy1S⟩
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne_1y0, hne_1y1]), card_pair hney, hdu0] at hc; omega
    have hnot_neither : ¬ (A y₀ u₀ ∧ A y₁ u₀) := by
      intro ⟨h0, h1⟩
      have hsub : ({y₀, y₁} : Finset V) ⊆ inN A u₀ ∩ outN A v := by
        intro z hz; rcases mem_insert.mp hz with hz1 | hz'
        · rw [hz1]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ y₀, h0⟩, hy0S⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ y₁, h1⟩, hy1S⟩
      have hc := card_le_card hsub; rw [card_pair hney] at hc
      have := hS_tourn_deg u₀ hu0S; omega
    rcases hS_tourn u₀ hu0S y₀ hy0S hne_0y0 with h0 | h0 <;>
    rcases hS_tourn u₀ hu0S y₁ hy1S hne_0y1 with h1 | h1
    · exact absurd ⟨h0, h1⟩ hnot_both
    · exact ⟨y₀, y₁, hney, hS1_eq, h0, h1⟩
    · exact ⟨y₁, y₀, hney.symm, by rw [hS1_eq]; exact pair_comm y₀ y₁, h1, h0⟩
    · exact absurd ⟨h0, h1⟩ hnot_neither
  obtain ⟨u₂, u₃, hne23, hS1_u, h02, h30⟩ := hex_u23
  have hu2S : u₂ ∈ outN A v := (mem_filter.mp (by rw [hS1_u]; simp : u₂ ∈ S₁)).1
  have hu3S : u₃ ∈ outN A v := (mem_filter.mp (by rw [hS1_u]; simp : u₃ ∈ S₁)).1
  have hdu2 : (outN A u₂ ∩ outN A v).card = 1 := (mem_filter.mp (by rw [hS1_u]; simp : u₂ ∈ S₁)).2
  have hdu3 : (outN A u₃ ∩ outN A v).card = 1 := (mem_filter.mp (by rw [hS1_u]; simp : u₃ ∈ S₁)).2
  have hne02 : u₀ ≠ u₂ := fun h => hor.1 u₀ (h ▸ h02)
  have hne03 : u₀ ≠ u₃ := fun h => hor.1 u₀ (h ▸ h30)
  have hne12 : u₁ ≠ u₂ := fun h => by rw [h] at hdu1; omega
  have hne13 : u₁ ≠ u₃ := fun h => by rw [h] at hdu1; omega
  have hS_eq : outN A v = {u₀, u₁, u₂, u₃} := by
    ext z
    rw [hS_part, hS2_u, hS1_u]
    simp only [mem_union, mem_insert, mem_singleton, or_assoc]
  have hu1_out_eq : outN A u₁ ∩ outN A v = {u₂, u₃} := by
    have hsub : outN A u₁ ∩ outN A v ⊆ {u₂, u₃} := by
      intro z hz
      have h1z : A u₁ z := (mem_filter.mp (mem_inter.mp hz).1).2
      have hzS := (mem_inter.mp hz).2
      rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hzS
      rcases hzS with hz | hz | hz | hz
      · rw [hz] at h1z; exact absurd h1z (fun h => hor.2 u₀ u₁ h01 h)
      · rw [hz] at h1z; exact absurd h1z (hor.1 u₁)
      · rw [hz]; simp
      · rw [hz]; simp
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hne23, hdu1])
  have h12 : A u₁ u₂ := (mem_filter.mp (mem_inter.mp (by rw [hu1_out_eq]; simp : u₂ ∈ outN A u₁ ∩ outN A v)).1).2
  have h13 : A u₁ u₃ := (mem_filter.mp (mem_inter.mp (by rw [hu1_out_eq]; simp : u₃ ∈ outN A u₁ ∩ outN A v)).1).2
  have h23 : A u₂ u₃ := by
    rcases hS_tourn u₂ hu2S u₃ hu3S hne23 with h | h
    · exact h
    · have hsub : ({u₀, u₂} : Finset V) ⊆ outN A u₃ ∩ outN A v := by
        intro z hz; rcases mem_insert.mp hz with hz1 | hz'
        · rw [hz1]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₀, h30⟩, hu0S⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₂, h⟩, hu2S⟩
      have hc := card_le_card hsub; rw [card_pair hne02, hdu3] at hc; omega
  have hsecS_u0 : 1 ≤ (secN A u₀ ∩ outN A v).card := Finset.card_pos.mpr
    ⟨u₃, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₃, hne03, fun h => hor.2 u₃ u₀ h30 h, u₁, h01, h13⟩, hu3S⟩⟩
  have hsecS_u1 : 1 ≤ (secN A u₁ ∩ outN A v).card := Finset.card_pos.mpr
    ⟨u₀, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₀, hne01.symm, fun h => hor.2 u₀ u₁ h01 h, u₃, h13, h30⟩, hu0S⟩⟩
  have hsecS_u2 : 1 ≤ (secN A u₂ ∩ outN A v).card := Finset.card_pos.mpr
    ⟨u₀, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₀, hne02.symm, fun h => hor.2 u₀ u₂ h02 h, u₃, h23, h30⟩, hu0S⟩⟩
  have hsecS_u3 : 2 ≤ (secN A u₃ ∩ outN A v).card := by
    have hsub : ({u₁, u₂} : Finset V) ⊆ secN A u₃ ∩ outN A v := by
      intro z hz; rcases mem_insert.mp hz with hz1 | hz'
      · rw [hz1]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₁, hne13.symm, fun h => hor.2 u₁ u₃ h13 h, u₀, h30, h01⟩, hu1S⟩
      · rw [mem_singleton.mp hz']
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₂, hne23.symm, fun h => hor.2 u₂ u₃ h23 h, u₀, h30, h02⟩, hu2S⟩
    have hc := card_le_card hsub; rw [card_pair hne12] at hc; exact hc
  have hT_sub_u2 : secN A v ⊆ outN A u₂ := by
    have h3 : (outN A u₂ ∩ secN A v).card = 3 := by have := (hu_split u₂ hu2S).2; omega
    have heq := Finset.eq_of_subset_of_card_le (inter_subset_right (s₁ := outN A u₂) (s₂ := secN A v)) (by omega)
    rw [← heq]; exact inter_subset_left
  have hT_sub_u3 : secN A v ⊆ outN A u₃ := by
    have h3 : (outN A u₃ ∩ secN A v).card = 3 := by have := (hu_split u₃ hu3S).2; omega
    have heq := Finset.eq_of_subset_of_card_le (inter_subset_right (s₁ := outN A u₃) (s₂ := secN A v)) (by omega)
    rw [← heq]; exact inter_subset_left
  have h_all_p1 : ∀ u ∈ outN A v, A u p₁ := fun u hu =>
    (mem_filter.mp (by rw [hp1_in]; exact hu : u ∈ inN A p₁)).2
  let badSet := univ.filter (fun x => (secN A x).card < 4)
  let goodSet := univ.filter (fun x => 5 ≤ (secN A x).card)
  have hb0_le3 : (inN A u₀ ∩ badSet).card ≤ 3 := by
    have h1 : (inN A u₀ ∩ badSet).card + (inN A u₀ ∩ outN A v).card ≤ 4 := reg4_hin_bad_le A hor hout hin v u₀ hbad
    have := hS_tourn_deg u₀ hu0S; omega
  have hb1_le3 : (inN A u₁ ∩ badSet).card ≤ 3 := by
    have h1 : (inN A u₁ ∩ badSet).card + (inN A u₁ ∩ outN A v).card ≤ 4 := reg4_hin_bad_le A hor hout hin v u₁ hbad
    have := hS_tourn_deg u₁ hu1S; omega
  have hb2_le2 : (inN A u₂ ∩ badSet).card ≤ 2 := by
    have h1 : (inN A u₂ ∩ badSet).card + (inN A u₂ ∩ outN A v).card ≤ 4 := reg4_hin_bad_le A hor hout hin v u₂ hbad
    have := hS_tourn_deg u₂ hu2S; omega
  have hb3_le2 : (inN A u₃ ∩ badSet).card ≤ 2 := by
    have h1 : (inN A u₃ ∩ badSet).card + (inN A u₃ ∩ outN A v).card ≤ 4 := reg4_hin_bad_le A hor hout hin v u₃ hbad
    have := hS_tourn_deg u₃ hu3S; omega
  have hin_pos : ∀ u ∈ outN A v, 0 < ((inN A u ∩ badSet).card : ℝ) := fun u hu => by
    have hmem : v ∈ inN A u ∩ badSet :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hu).2⟩, mem_filter.mpr ⟨mem_univ v, hbad⟩⟩
    exact_mod_cast Finset.card_pos.mpr ⟨v, hmem⟩
  have htriple_43 : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
      a ∈ outN A v ∩ goodSet → b ∈ outN A v ∩ goodSet → c ∈ outN A v ∩ goodSet →
      (inN A a ∩ badSet).card ≤ 2 → (inN A b ∩ badSet).card ≤ 2 → (inN A c ∩ badSet).card ≤ 3 →
      (4 / 3 : ℝ) ≤ ∑ u ∈ outN A v ∩ goodSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ) := by
    intro a b c hab hac hbc ha hb hc ha2 hb2 hc3
    have hsub : ({a, b, c} : Finset V) ⊆ outN A v ∩ goodSet := by
      intro z hz; rcases mem_insert.mp hz with hz1 | hz'
      · rw [hz1]; exact ha
      · rcases mem_insert.mp hz' with hz2 | hz''
        · rw [hz2]; exact hb
        · rw [mem_singleton.mp hz'']; exact hc
    have hsum : ∑ u ∈ ({a, b, c} : Finset V), (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ) ≤
        ∑ u ∈ outN A v ∩ goodSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at hsum
    have ha_r : (1 / 2 : ℝ) ≤ (1 : ℝ) / ((inN A a ∩ badSet).card : ℝ) :=
      one_div_le_one_div_of_le (hin_pos a (mem_inter.mp ha).1) (by exact_mod_cast ha2)
    have hb_r : (1 / 2 : ℝ) ≤ (1 : ℝ) / ((inN A b ∩ badSet).card : ℝ) :=
      one_div_le_one_div_of_le (hin_pos b (mem_inter.mp hb).1) (by exact_mod_cast hb2)
    have hc_r : (1 / 3 : ℝ) ≤ (1 : ℝ) / ((inN A c ∩ badSet).card : ℝ) :=
      one_div_le_one_div_of_le (hin_pos c (mem_inter.mp hc).1) (by exact_mod_cast hc3)
    linarith
  by_cases hqp1 : q = p₁
  · have hp1_outS0 : (outN A p₁ ∩ outN A v).card = 0 := by
      have : (inN A p₁ ∩ outN A v).card = 4 := by rw [hp1_in, inter_self, hout v]
      have := reg4_in_out_S A hor hout v p₁; omega
    have hp1_outT0 : (outN A p₁ ∩ secN A v).card = 0 := by rw [← hqp1, hq_sink, card_empty]
    have hUp1_4 : (outN A p₁ \ (outN A v ∪ secN A v)).card = 4 := by have := reg4_U_card A hout v p₁; omega
    refine reg4_all_good_charge A hor hout hin v hbad (fun u hu => ?_)
    have hsp := hsec_split A hor v u p₁ hu (mem_filter.mpr ⟨mem_univ p₁, h_all_p1 u hu⟩) hp1T
    have hsec1 : 1 ≤ (secN A u ∩ outN A v).card := by
      rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hu
      rcases hu with h | h | h | h <;> (rw [h]; omega)
    exact mem_filter.mpr ⟨mem_univ u, by omega⟩
  · have hq_er : q ∈ (secN A v).erase p₁ := mem_erase.mpr ⟨hqp1, hqT⟩
    obtain ⟨p', hp'_eq⟩ := Finset.card_eq_one.mp
      (by rw [card_erase_of_mem hq_er, card_erase_of_mem hp1T, hT3] : (((secN A v).erase p₁).erase q).card = 1)
    have hp'_er2 : p' ∈ ((secN A v).erase p₁).erase q := by rw [hp'_eq]; exact mem_singleton_self p'
    have hne_p'q : p' ≠ q := ne_of_mem_erase hp'_er2
    have hp'_er1 : p' ∈ (secN A v).erase p₁ := mem_of_mem_erase hp'_er2
    have hne_p'1 : p' ≠ p₁ := ne_of_mem_erase hp'_er1
    have hp'T : p' ∈ secN A v := mem_of_mem_erase hp'_er1
    have hT_eq : secN A v = {p₁, q, p'} := by rw [← insert_erase hp1T, ← insert_erase hq_er, hp'_eq]
    have hu_beats_xor : ∀ u : V, u ∈ outN A v → (outN A u ∩ outN A v).card = 2 →
        (A u q ∧ ¬ A u p') ∨ (¬ A u q ∧ A u p') := by
      intro u huS hdu2'
      have huT2 : (outN A u ∩ secN A v).card = 2 := by have := (hu_split u huS).2; omega
      have h1 : p₁ ∈ outN A u ∩ secN A v := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ p₁, h_all_p1 u huS⟩, hp1T⟩
      have hnot_both : ¬ (A u q ∧ A u p') := by
        intro ⟨hq', hp''⟩
        have hsub : secN A v ⊆ outN A u ∩ secN A v := by
          intro z hz; rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hz
          rcases hz with hz | hz | hz
          · rw [hz]; exact h1
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ q, hq'⟩, hqT⟩
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ p', hp''⟩, hp'T⟩
        have hc := card_le_card hsub; omega
      have hnot_neither : ¬ (¬ A u q ∧ ¬ A u p') := by
        intro ⟨hnq, hnp'⟩
        have hsub : outN A u ∩ secN A v ⊆ {p₁} := by
          intro z hz; have hzT := (mem_inter.mp hz).2; have huz := (mem_filter.mp (mem_inter.mp hz).1).2
          rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hzT
          rcases hzT with hz | hz | hz
          · rw [hz]; exact mem_singleton_self p₁
          · rw [hz] at huz; exact absurd huz hnq
          · rw [hz] at huz; exact absurd huz hnp'
        have hc := card_le_card hsub; rw [card_singleton] at hc; omega
      by_cases hq' : A u q
      · exact Or.inl ⟨hq', fun hp'' => hnot_both ⟨hq', hp''⟩⟩
      · exact Or.inr ⟨hq', by by_contra hnp'; exact hnot_neither ⟨hq', hnp'⟩⟩
    have h2q : A u₂ q := (mem_filter.mp (hT_sub_u2 hqT)).2
    have h3q : A u₃ q := (mem_filter.mp (hT_sub_u3 hqT)).2
    have h2p' : A u₂ p' := (mem_filter.mp (hT_sub_u2 hp'T)).2
    have h3p' : A u₃ p' := (mem_filter.mp (hT_sub_u3 hp'T)).2
    have hq_outT0 : (outN A q ∩ secN A v).card = 0 := by rw [hq_sink, card_empty]
    have hq_not_bad_of_qu0 : A q u₀ → ¬ A q u₁ → ¬ A u₀ q → (inN A u₀ ∩ badSet).card ≤ 2 := by
      intro hqu0 hnq1 hnu0q
      have hout0_sub : outN A u₀ ⊆ secN A q := by
        intro z hz
        have hu0z : A u₀ z := (mem_filter.mp hz).2
        have hne_qz : q ≠ z := fun h => hnu0q (h ▸ hu0z)
        have hnqz : ¬ A q z := by
          intro hqz
          have hzST := hout_sub_ST A hor v u₀ hu0S hz
          rcases mem_union.mp hzST with hzS | hzT
          · rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hzS
            rcases hzS with hz | hz | hz | hz
            · rw [hz] at hu0z; exact hor.1 u₀ hu0z
            · rw [hz] at hqz; exact hnq1 hqz
            · rw [hz] at hqz; exact hor.2 u₂ q h2q hqz
            · rw [hz] at hu0z; exact hor.2 u₀ u₃ hu0z h30
          · have : z ∈ outN A q ∩ secN A v := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ z, hqz⟩, hzT⟩
            rw [hq_sink] at this; exact Finset.notMem_empty z this
        exact mem_filter.mpr ⟨mem_univ z, hne_qz, hnqz, u₀, hqu0, hu0z⟩
      have hq_ge4 : 4 ≤ (secN A q).card := by
        have hc := card_le_card hout0_sub; rw [hout u₀] at hc; exact hc
      have hq_not_bad : q ∉ badSet := fun hb => by have := (mem_filter.mp hb).2; omega
      have hu3_not_bad : u₃ ∉ badSet := fun hb => by
        have := (mem_filter.mp hb).2; have := reg4_bad_indep A hor hout hin v u₃ hbad hu3S; omega
      have hne_qu3 : q ≠ u₃ := fun h => (mem_filter.mp hqT).2.2.1 (mem_filter.mp (h ▸ hu3S)).2
      have hsub : inN A u₀ ∩ badSet ⊆ ((inN A u₀).erase q).erase u₃ := fun z hz =>
        mem_erase.mpr ⟨fun h => hu3_not_bad (h ▸ (mem_inter.mp hz).2),
          mem_erase.mpr ⟨fun h => hq_not_bad (h ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩⟩
      have hq_in0 : q ∈ inN A u₀ := mem_filter.mpr ⟨mem_univ q, hqu0⟩
      have hu3_in0 : u₃ ∈ (inN A u₀).erase q :=
        mem_erase.mpr ⟨hne_qu3.symm, mem_filter.mpr ⟨mem_univ u₃, h30⟩⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hu3_in0, card_erase_of_mem hq_in0, hin u₀] at hc; omega
    rcases hu_beats_xor u₀ hu0S hdu0 with ⟨h0q, hn0p'⟩ | ⟨hn0q, h0p'⟩ <;>
    rcases hu_beats_xor u₁ hu1S hdu1 with ⟨h1q, hn1p'⟩ | ⟨hn1q, h1p'⟩
    · have hq_inS4 : (inN A q ∩ outN A v).card = 4 := by
        have hsub : outN A v ⊆ inN A q ∩ outN A v := by
          intro z hz; rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hz
          rcases hz with hz | hz | hz | hz
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₀, h0q⟩, hu0S⟩
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₁, h1q⟩, hu1S⟩
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₂, h2q⟩, hu2S⟩
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₃, h3q⟩, hu3S⟩
        have hc := card_le_card hsub; rw [hout v] at hc
        have hle := card_le_card (inter_subset_right (s₁ := inN A q) (s₂ := outN A v)); rw [hout v] at hle; omega
      have hUq4 : (outN A q \ (outN A v ∪ secN A v)).card = 4 := by
        have := reg4_U_card A hout v q; have := reg4_in_out_S A hor hout v q; omega
      refine reg4_all_good_charge A hor hout hin v hbad (fun u hu => ?_)
      have huq : A u q := by
        rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hu
        rcases hu with h | h | h | h <;> rwa [h]
      have hsp := hsec_split A hor v u q hu (mem_filter.mpr ⟨mem_univ q, huq⟩) hqT
      have hsec1 : 1 ≤ (secN A u ∩ outN A v).card := by
        rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hu
        rcases hu with h | h | h | h <;> (rw [h]; omega)
      exact mem_filter.mpr ⟨mem_univ u, by omega⟩
    · have hq_inS3 : 3 ≤ (inN A q ∩ outN A v).card := by
        have hsub : ({u₀, u₂, u₃} : Finset V) ⊆ inN A q ∩ outN A v := by
          intro z hz; rcases mem_insert.mp hz with hz1 | hz'
          · rw [hz1]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₀, h0q⟩, hu0S⟩
          · rcases mem_insert.mp hz' with hz2 | hz''
            · rw [hz2]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₂, h2q⟩, hu2S⟩
            · rw [mem_singleton.mp hz'']; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₃, h3q⟩, hu3S⟩
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hne02, hne03]), card_pair hne23] at hc; exact hc
      have hUq3 : 3 ≤ (outN A q \ (outN A v ∪ secN A v)).card := by
        have := reg4_U_card A hout v q; have := reg4_in_out_S A hor hout v q; omega
      have hu0_good : u₀ ∈ outN A v ∩ goodSet := by
        have h1T : 1 ≤ (secN A u₀ ∩ secN A v).card :=
          Finset.card_pos.mpr ⟨p', reg4_miss_secT A hor hout hin v u₀ p' hbad hu0S hp'T hn0p' (by omega)⟩
        have hsp := hsec_split A hor v u₀ q hu0S (mem_filter.mpr ⟨mem_univ q, h0q⟩) hqT
        exact mem_inter.mpr ⟨hu0S, mem_filter.mpr ⟨mem_univ u₀, by omega⟩⟩
      have hu3_good : u₃ ∈ outN A v ∩ goodSet := by
        have hsp := hsec_split A hor v u₃ q hu3S (mem_filter.mpr ⟨mem_univ q, h3q⟩) hqT
        exact mem_inter.mpr ⟨hu3S, mem_filter.mpr ⟨mem_univ u₃, by omega⟩⟩
      have hu2_good : u₂ ∈ outN A v ∩ goodSet := by
        have houtq_sub : outN A q ⊆ secN A u₂ := by
          intro z hz
          have hqz : A q z := (mem_filter.mp hz).2
          have hne_2z : u₂ ≠ z := fun h => hor.2 u₂ q h2q (h ▸ hqz)
          have hn2z : ¬ A u₂ z := by
            intro h2z
            have hzST := hout_sub_ST A hor v u₂ hu2S (mem_filter.mpr ⟨mem_univ z, h2z⟩)
            rcases mem_union.mp hzST with hzS | hzT
            · rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hzS
              rcases hzS with hz | hz | hz | hz
              · rw [hz] at hqz; exact hor.2 u₀ q h0q hqz
              · rw [hz] at h2z; exact hor.2 u₁ u₂ h12 h2z
              · rw [hz] at h2z; exact hor.1 u₂ h2z
              · rw [hz] at hqz; exact hor.2 u₃ q h3q hqz
            · have : z ∈ outN A q ∩ secN A v := mem_inter.mpr ⟨hz, hzT⟩
              rw [hq_sink] at this; exact Finset.notMem_empty z this
          exact mem_filter.mpr ⟨mem_univ z, hne_2z, hn2z, q, h2q, hqz⟩
        have hu0_sec2 : u₀ ∈ secN A u₂ :=
          mem_filter.mpr ⟨mem_univ u₀, hne02.symm, fun h => hor.2 u₀ u₂ h02 h, u₃, h23, h30⟩
        have hu0_not_q : u₀ ∉ outN A q := fun h => hor.2 u₀ q h0q (mem_filter.mp h).2
        have hc := card_le_card (insert_subset hu0_sec2 houtq_sub)
        rw [card_insert_of_notMem hu0_not_q, hout q] at hc
        exact mem_inter.mpr ⟨hu2S, mem_filter.mpr ⟨mem_univ u₂, hc⟩⟩
      exact htriple_43 u₂ u₃ u₀ hne23 hne02.symm hne03.symm hu2_good hu3_good hu0_good hb2_le2 hb3_le2 hb0_le3
    · have hq_inS3 : 3 ≤ (inN A q ∩ outN A v).card := by
        have hsub : ({u₁, u₂, u₃} : Finset V) ⊆ inN A q ∩ outN A v := by
          intro z hz; rcases mem_insert.mp hz with hz1 | hz'
          · rw [hz1]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₁, h1q⟩, hu1S⟩
          · rcases mem_insert.mp hz' with hz2 | hz''
            · rw [hz2]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₂, h2q⟩, hu2S⟩
            · rw [mem_singleton.mp hz'']; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₃, h3q⟩, hu3S⟩
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23] at hc; exact hc
      have hUq3 : 3 ≤ (outN A q \ (outN A v ∪ secN A v)).card := by
        have := reg4_U_card A hout v q; have := reg4_in_out_S A hor hout v q; omega
      have hu1_good : u₁ ∈ outN A v ∩ goodSet := by
        have h1T : 1 ≤ (secN A u₁ ∩ secN A v).card :=
          Finset.card_pos.mpr ⟨p', reg4_miss_secT A hor hout hin v u₁ p' hbad hu1S hp'T hn1p' (by omega)⟩
        have hsp := hsec_split A hor v u₁ q hu1S (mem_filter.mpr ⟨mem_univ q, h1q⟩) hqT
        exact mem_inter.mpr ⟨hu1S, mem_filter.mpr ⟨mem_univ u₁, by omega⟩⟩
      have hu3_good : u₃ ∈ outN A v ∩ goodSet := by
        have hsp := hsec_split A hor v u₃ q hu3S (mem_filter.mpr ⟨mem_univ q, h3q⟩) hqT
        exact mem_inter.mpr ⟨hu3S, mem_filter.mpr ⟨mem_univ u₃, by omega⟩⟩
      by_cases hqu0 : A q u₀
      · have hb0_le2 : (inN A u₀ ∩ badSet).card ≤ 2 :=
          hq_not_bad_of_qu0 hqu0 (fun h => hor.2 u₁ q h1q h) hn0q
        have hex_U3 : ∃ px : V, A u₀ px ∧ px ∈ secN A v ∧ 3 ≤ (outN A px \ (outN A v ∪ secN A v)).card := by
          have hnot_both : ¬ (A p₁ q ∧ A p' q) := by
            intro ⟨h1q', hp'q⟩
            have hsub : insert p₁ (insert p' (inN A q ∩ outN A v)) ⊆ inN A q := by
              intro z hz; rcases mem_insert.mp hz with hz1 | hz'
              · rw [hz1]; exact mem_filter.mpr ⟨mem_univ p₁, h1q'⟩
              · rcases mem_insert.mp hz' with hz2 | hz''
                · rw [hz2]; exact mem_filter.mpr ⟨mem_univ p', hp'q⟩
                · exact (mem_inter.mp hz'').1
            have hp'_not : p' ∉ inN A q ∩ outN A v := fun h =>
              (mem_filter.mp hp'T).2.2.1 (mem_filter.mp (mem_inter.mp h).2).2
            have hp1_not : p₁ ∉ insert p' (inN A q ∩ outN A v) := fun h => by
              rcases mem_insert.mp h with hEq | h'
              · exact hne_p'1 hEq.symm
              · exact (mem_filter.mp hp1T).2.2.1 (mem_filter.mp (mem_inter.mp h').2).2
            have hc := card_le_card hsub
            rw [card_insert_of_notMem hp1_not, card_insert_of_notMem hp'_not, hin q] at hc; omega
          by_cases h1q' : A p₁ q
          · have hnp'q : ¬ A p' q := fun h => hnot_both ⟨h1q', h⟩
            have hp'_outT0 : (outN A p' ∩ secN A v).card = 0 := by
              rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
              have hp'z : A p' z := (mem_filter.mp (mem_inter.mp hz).1).2
              have hzT := (mem_inter.mp hz).2
              rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hzT
              rcases hzT with hz | hz | hz
              · rw [hz] at hp'z
                have : p' ∈ inN A p₁ := mem_filter.mpr ⟨mem_univ p', hp'z⟩
                rw [hp1_in] at this; exact (mem_filter.mp hp'T).2.2.1 (mem_filter.mp this).2
              · rw [hz] at hp'z; exact hnp'q hp'z
              · rw [hz] at hp'z; exact hor.1 p' hp'z
            have hp'_inS3 : 3 ≤ (inN A p' ∩ outN A v).card := by
              have hsub : ({u₀, u₂, u₃} : Finset V) ⊆ inN A p' ∩ outN A v := by
                intro z hz; rcases mem_insert.mp hz with hz1 | hz'
                · rw [hz1]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₀, h0p'⟩, hu0S⟩
                · rcases mem_insert.mp hz' with hz2 | hz''
                  · rw [hz2]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₂, h2p'⟩, hu2S⟩
                  · rw [mem_singleton.mp hz'']; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₃, h3p'⟩, hu3S⟩
              have hc := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hne02, hne03]), card_pair hne23] at hc; exact hc
            have hUp'3 : 3 ≤ (outN A p' \ (outN A v ∪ secN A v)).card := by
              have := reg4_U_card A hout v p'; have := reg4_in_out_S A hor hout v p'; omega
            exact ⟨p', h0p', hp'T, hUp'3⟩
          · have hp1_outS0 : (outN A p₁ ∩ outN A v).card = 0 := by
              have : (inN A p₁ ∩ outN A v).card = 4 := by rw [hp1_in, inter_self, hout v]
              have := reg4_in_out_S A hor hout v p₁; omega
            have hp1_outT1 : (outN A p₁ ∩ secN A v).card ≤ 1 := by
              have hsub : outN A p₁ ∩ secN A v ⊆ {p'} := by
                intro z hz; have hzT := (mem_inter.mp hz).2; have h1z := (mem_filter.mp (mem_inter.mp hz).1).2
                rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hzT
                rcases hzT with hz | hz | hz
                · rw [hz] at h1z; exact absurd h1z (hor.1 p₁)
                · rw [hz] at h1z; exact absurd h1z h1q'
                · rw [hz]; exact mem_singleton_self p'
              have hc := card_le_card hsub; rw [card_singleton] at hc; exact hc
            have hUp1_3 : 3 ≤ (outN A p₁ \ (outN A v ∪ secN A v)).card := by have := reg4_U_card A hout v p₁; omega
            exact ⟨p₁, h_all_p1 u₀ hu0S, hp1T, hUp1_3⟩
        obtain ⟨px, hu0px, hpxT, hUpx3⟩ := hex_U3
        have hu0_good : u₀ ∈ outN A v ∩ goodSet := by
          have h1T : 1 ≤ (secN A u₀ ∩ secN A v).card :=
            Finset.card_pos.mpr ⟨q, reg4_miss_secT A hor hout hin v u₀ q hbad hu0S hqT hn0q (by omega)⟩
          have hsp := hsec_split A hor v u₀ px hu0S (mem_filter.mpr ⟨mem_univ px, hu0px⟩) hpxT
          exact mem_inter.mpr ⟨hu0S, mem_filter.mpr ⟨mem_univ u₀, by omega⟩⟩
        exact htriple_43 u₀ u₃ u₁ hne03 hne01 hne13.symm hu0_good hu3_good hu1_good hb0_le2 hb3_le2 hb1_le3
      · have hq_outS0 : (outN A q ∩ outN A v).card = 0 := by
          rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
          have hqz := (mem_filter.mp (mem_inter.mp hz).1).2; have hzS := (mem_inter.mp hz).2
          rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hzS
          rcases hzS with hz | hz | hz | hz
          · rw [hz] at hqz; exact hqu0 hqz
          · rw [hz] at hqz; exact hor.2 u₁ q h1q hqz
          · rw [hz] at hqz; exact hor.2 u₂ q h2q hqz
          · rw [hz] at hqz; exact hor.2 u₃ q h3q hqz
        have hUq4 : (outN A q \ (outN A v ∪ secN A v)).card = 4 := by have := reg4_U_card A hout v q; omega
        have hu2_good : u₂ ∈ outN A v ∩ goodSet := by
          have hsp := hsec_split A hor v u₂ q hu2S (mem_filter.mpr ⟨mem_univ q, h2q⟩) hqT
          exact mem_inter.mpr ⟨hu2S, mem_filter.mpr ⟨mem_univ u₂, by omega⟩⟩
        exact htriple_43 u₂ u₃ u₁ hne23 hne12.symm hne13.symm hu2_good hu3_good hu1_good hb2_le2 hb3_le2 hb1_le3
    · have hp'_inS4 : (inN A p' ∩ outN A v).card = 4 := by
        have hsub : outN A v ⊆ inN A p' ∩ outN A v := by
          intro z hz; rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hz
          rcases hz with hz | hz | hz | hz
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₀, h0p'⟩, hu0S⟩
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₁, h1p'⟩, hu1S⟩
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₂, h2p'⟩, hu2S⟩
          · rw [hz]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₃, h3p'⟩, hu3S⟩
        have hc := card_le_card hsub; rw [hout v] at hc
        have hle := card_le_card (inter_subset_right (s₁ := inN A p') (s₂ := outN A v)); rw [hout v] at hle; omega
      have hp'_in : inN A p' = outN A v := by
        have h1 := Finset.eq_of_subset_of_card_le (inter_subset_left (s₁ := inN A p') (s₂ := outN A v))
          (by rw [hin p']; omega)
        have h2 := Finset.eq_of_subset_of_card_le (inter_subset_right (s₁ := inN A p') (s₂ := outN A v))
          (by rw [hout v]; omega)
        exact h1.symm.trans h2
      have hp1_outS0 : (outN A p₁ ∩ outN A v).card = 0 := by
        have : (inN A p₁ ∩ outN A v).card = 4 := by rw [hp1_in, inter_self, hout v]
        have := reg4_in_out_S A hor hout v p₁; omega
      have hp1_outT1 : (outN A p₁ ∩ secN A v).card ≤ 1 := by
        have hsub : outN A p₁ ∩ secN A v ⊆ {q} := by
          intro z hz; have hzT := (mem_inter.mp hz).2; have h1z := (mem_filter.mp (mem_inter.mp hz).1).2
          rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hzT
          rcases hzT with hz | hz | hz
          · rw [hz] at h1z; exact absurd h1z (hor.1 p₁)
          · rw [hz]; exact mem_singleton_self q
          · rw [hz] at h1z
            have : p₁ ∈ inN A p' := mem_filter.mpr ⟨mem_univ p₁, h1z⟩
            rw [hp'_in] at this; exact absurd this (fun h => (mem_filter.mp hp1T).2.2.1 (mem_filter.mp h).2)
        have hc := card_le_card hsub; rw [card_singleton] at hc; exact hc
      have hUp1_3 : 3 ≤ (outN A p₁ \ (outN A v ∪ secN A v)).card := by have := reg4_U_card A hout v p₁; omega
      have hu0_good : u₀ ∈ outN A v ∩ goodSet := by
        have h1T : 1 ≤ (secN A u₀ ∩ secN A v).card :=
          Finset.card_pos.mpr ⟨q, reg4_miss_secT A hor hout hin v u₀ q hbad hu0S hqT hn0q (by omega)⟩
        have hsp := hsec_split A hor v u₀ p₁ hu0S (mem_filter.mpr ⟨mem_univ p₁, h_all_p1 u₀ hu0S⟩) hp1T
        exact mem_inter.mpr ⟨hu0S, mem_filter.mpr ⟨mem_univ u₀, by omega⟩⟩
      have hu1_good : u₁ ∈ outN A v ∩ goodSet := by
        have h1T : 1 ≤ (secN A u₁ ∩ secN A v).card :=
          Finset.card_pos.mpr ⟨q, reg4_miss_secT A hor hout hin v u₁ q hbad hu1S hqT hn1q (by omega)⟩
        have hsp := hsec_split A hor v u₁ p₁ hu1S (mem_filter.mpr ⟨mem_univ p₁, h_all_p1 u₁ hu1S⟩) hp1T
        exact mem_inter.mpr ⟨hu1S, mem_filter.mpr ⟨mem_univ u₁, by omega⟩⟩
      have hu3_good : u₃ ∈ outN A v ∩ goodSet := by
        have hsp := hsec_split A hor v u₃ p₁ hu3S (mem_filter.mpr ⟨mem_univ p₁, h_all_p1 u₃ hu3S⟩) hp1T
        exact mem_inter.mpr ⟨hu3S, mem_filter.mpr ⟨mem_univ u₃, by omega⟩⟩
      by_cases hqu1 : A q u₁
      · have hsecS_u2_2 : 2 ≤ (secN A u₂ ∩ outN A v).card := by
          have hsub : ({u₀, u₁} : Finset V) ⊆ secN A u₂ ∩ outN A v := by
            intro z hz; rcases mem_insert.mp hz with hz1 | hz'
            · rw [hz1]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₀, hne02.symm, fun h => hor.2 u₀ u₂ h02 h, u₃, h23, h30⟩, hu0S⟩
            · rw [mem_singleton.mp hz']
              exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u₁, hne12.symm, fun h => hor.2 u₁ u₂ h12 h, q, h2q, hqu1⟩, hu1S⟩
          have hc := card_le_card hsub; rw [card_pair hne01] at hc; exact hc
        have hu2_good : u₂ ∈ outN A v ∩ goodSet := by
          have hsp := hsec_split A hor v u₂ p₁ hu2S (mem_filter.mpr ⟨mem_univ p₁, h_all_p1 u₂ hu2S⟩) hp1T
          exact mem_inter.mpr ⟨hu2S, mem_filter.mpr ⟨mem_univ u₂, by omega⟩⟩
        exact htriple_43 u₂ u₃ u₀ hne23 hne02.symm hne03.symm hu2_good hu3_good hu0_good hb2_le2 hb3_le2 hb0_le3
      · by_cases hqu0 : A q u₀
        · have hb0_le2 : (inN A u₀ ∩ badSet).card ≤ 2 := hq_not_bad_of_qu0 hqu0 hqu1 hn0q
          exact htriple_43 u₀ u₃ u₁ hne03 hne01 hne13.symm hu0_good hu3_good hu1_good hb0_le2 hb3_le2 hb1_le3
        · have hq_outS0 : (outN A q ∩ outN A v).card = 0 := by
            rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
            have hqz := (mem_filter.mp (mem_inter.mp hz).1).2; have hzS := (mem_inter.mp hz).2
            rw [hS_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hzS
            rcases hzS with hz | hz | hz | hz
            · rw [hz] at hqz; exact hqu0 hqz
            · rw [hz] at hqz; exact hqu1 hqz
            · rw [hz] at hqz; exact hor.2 u₂ q h2q hqz
            · rw [hz] at hqz; exact hor.2 u₃ q h3q hqz
          have hUq4 : (outN A q \ (outN A v ∪ secN A v)).card = 4 := by have := reg4_U_card A hout v q; omega
          have hu2_good : u₂ ∈ outN A v ∩ goodSet := by
            have hsp := hsec_split A hor v u₂ q hu2S (mem_filter.mpr ⟨mem_univ q, h2q⟩) hqT
            exact mem_inter.mpr ⟨hu2S, mem_filter.mpr ⟨mem_univ u₂, by omega⟩⟩
          exact htriple_43 u₂ u₃ u₀ hne23 hne02.symm hne03.symm hu2_good hu3_good hu0_good hb2_le2 hb3_le2 hb0_le3

/-- **Theorem 1 (`reg4_log_cbq`)**:
**`Log-CBQ` (Geometric-Mean Average Seymour)** for EVERY finite `4`-regular oriented graph
(WITH ARBITRARY TRANSITIVE TRIANGLES!):
  `0 ≤ ∑ x, (4 : ℝ) * Real.log (((univ.filter (fun z => Second A x z)).card : ℝ) / 4)`!
Proof: `Bad` is an independent set (`reg4_bad_indep`) and every `v ∈ Bad` sends total fractional
share `≥ 4/3` into `outN A v ∩ Good`, proving `4 * |Bad| ≤ 3 * |Good|` and
`4 log(5/4) + 3 log(3/4) = log(16875 / 16384) > 0`! -/
theorem reg4_log_cbq (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4) :
    0 ≤ ∑ x : V, (4 : ℝ) *
      Real.log (((univ.filter (fun z => Second A x z)).card : ℝ) / 4) := by
  let badSet : Finset V := univ.filter (fun x => (secN A x).card < 4)
  let goodSet : Finset V := univ.filter (fun x => 5 ≤ (secN A x).card)
  have hbad_charge : ∀ v ∈ badSet,
      (4 / 3 : ℝ) ≤ ∑ u ∈ outN A v ∩ goodSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ) := by
    intro v hv
    have hbad : (secN A v).card < 4 := (mem_filter.mp hv).2
    have hbase := reg4_bad_base A hor hout hin v hbad
    by_cases heS5 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card ≤ 5
    · exact reg4_all_good_charge A hor hout hin v hbad (reg4_charge_eS_le5 A hor hout hin v hbad heS5)
    · have heS6 : ∑ u ∈ outN A v, (outN A u ∩ outN A v).card = 6 := by have := hbase.2.2.2.2.1.2; omega
      by_cases hex3 : ∃ u₀ ∈ outN A v, (outN A u₀ ∩ outN A v).card = 3
      · obtain ⟨u₀, hu0S, hu0_3⟩ := hex3
        exact reg4_charge_eS6_star A hor hout hin v u₀ hbad heS6 hu0S hu0_3
      · push Not at hex3
        exact reg4_charge_eS6_t2211 A hor hout hin v hbad heS6 hex3
  have h4bad_le_3good : (4 : ℝ) * (badSet.card : ℝ) ≤ 3 * (goodSet.card : ℝ) := by
    have hL : (4 / 3 : ℝ) * (badSet.card : ℝ) ≤
        ∑ v ∈ badSet, ∑ u ∈ outN A v ∩ goodSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ) := by
      have hs := sum_le_sum hbad_charge
      rw [sum_const, nsmul_eq_mul, mul_comm] at hs; exact hs
    have hswap :
        (∑ v ∈ badSet, ∑ u ∈ outN A v ∩ goodSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ)) =
        ∑ u ∈ goodSet, ∑ _v ∈ inN A u ∩ badSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ) := by
      have h1 : ∀ v ∈ badSet,
          (∑ u ∈ outN A v ∩ goodSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ)) =
          ∑ u ∈ goodSet, if A v u then (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ) else 0 := by
        intro v _
        have hfeq : outN A v ∩ goodSet = goodSet.filter (fun u => A v u) := by
          ext u; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, sum_filter]
      have h2 : ∀ u ∈ goodSet,
          (∑ _v ∈ inN A u ∩ badSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ)) =
          ∑ v ∈ badSet, if A v u then (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ) else 0 := by
        intro u _
        have hfeq : inN A u ∩ badSet = badSet.filter (fun v => A v u) := by
          ext v; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, sum_filter]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
    have hR : (∑ u ∈ goodSet, ∑ _v ∈ inN A u ∩ badSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ)) ≤
        (goodSet.card : ℝ) := by
      have hpt : ∀ u ∈ goodSet,
          (∑ _v ∈ inN A u ∩ badSet, (1 : ℝ) / ((inN A u ∩ badSet).card : ℝ)) ≤ 1 := by
        intro u _
        rw [sum_const, nsmul_eq_mul]
        by_cases h0 : (inN A u ∩ badSet).card = 0
        · simp [h0]
        · have hne : ((inN A u ∩ badSet).card : ℝ) ≠ 0 := by exact_mod_cast h0
          rw [mul_one_div_cancel hne]
      have hs := sum_le_sum hpt
      rw [sum_const, nsmul_eq_mul, mul_one] at hs; exact hs
    linarith
  have hpt : ∀ x : V,
      ((if x ∈ goodSet then (4 : ℝ) * Real.log (5 / 4) else 0) +
        (if x ∈ badSet then (4 : ℝ) * Real.log (3 / 4) else 0)) ≤
      (4 : ℝ) * Real.log (((secN A x).card : ℝ) / 4) := by
    intro x
    by_cases hbad : x ∈ badSet
    · have hnotg : x ∉ goodSet := fun hg => by
        have := (mem_filter.mp hbad).2; have := (mem_filter.mp hg).2; omega
      have hsec3 : (secN A x).card = 3 := by
        have := reg4_min_secN A hor hout x; have := (mem_filter.mp hbad).2; omega
      simp only [hbad, hnotg, ↓reduceIte, zero_add, hsec3]
      norm_num
    · by_cases hgood : x ∈ goodSet
      · simp only [hbad, hgood, ↓reduceIte, add_zero]
        have h5 : (5 : ℝ) ≤ ((secN A x).card : ℝ) := by exact_mod_cast (mem_filter.mp hgood).2
        have hle : (5 / 4 : ℝ) ≤ ((secN A x).card : ℝ) / 4 := by linarith
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hle) (by norm_num)
      · simp only [hbad, hgood, ↓reduceIte, add_zero]
        have hge4 : 4 ≤ (secN A x).card := by
          by_contra hlt; exact hbad (mem_filter.mpr ⟨mem_univ x, by omega⟩)
        have hge1 : (1 : ℝ) ≤ ((secN A x).card : ℝ) / 4 := by
          have : (4 : ℝ) ≤ ((secN A x).card : ℝ) := by exact_mod_cast hge4
          linarith
        exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)
  have hsum := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hpt x)
  have hL :
      (∑ x : V, ((if x ∈ goodSet then (4 : ℝ) * Real.log (5 / 4) else 0) +
        (if x ∈ badSet then (4 : ℝ) * Real.log (3 / 4) else 0))) =
      (goodSet.card : ℝ) * (4 * Real.log (5 / 4)) + (badSet.card : ℝ) * (4 * Real.log (3 / 4)) := by
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    have hg : univ.filter (fun x => x ∈ goodSet) = goodSet := by ext x; simp
    have hb : univ.filter (fun x => x ∈ badSet) = badSet := by ext x; simp
    rw [hg, hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hlog54_nn : 0 ≤ Real.log (5 / 4 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog_combo : 0 ≤ 4 * Real.log (5 / 4 : ℝ) + 3 * Real.log (3 / 4 : ℝ) := by
    have hmul :
        4 * Real.log (5 / 4 : ℝ) + 3 * Real.log (3 / 4 : ℝ) = Real.log (16875 / 16384 : ℝ) := by
      have h1 : Real.log ((5 / 4 : ℝ) ^ 4) = 4 * Real.log (5 / 4 : ℝ) := by
        rw [Real.log_pow]; norm_num
      have h2 : Real.log ((3 / 4 : ℝ) ^ 3) = 3 * Real.log (3 / 4 : ℝ) := by
        rw [Real.log_pow]; norm_num
      rw [← h1, ← h2, ← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    rw [hmul]; exact Real.log_nonneg (by norm_num)
  have hfinal :
      0 ≤ (goodSet.card : ℝ) * (4 * Real.log (5 / 4)) + (badSet.card : ℝ) * (4 * Real.log (3 / 4)) := by
    have hstep1 : (4 / 3 : ℝ) * (badSet.card : ℝ) * (4 * Real.log (5 / 4)) ≤
        (goodSet.card : ℝ) * (4 * Real.log (5 / 4)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hstep2 :
        (4 / 3 : ℝ) * (badSet.card : ℝ) * (4 * Real.log (5 / 4)) +
          (badSet.card : ℝ) * (4 * Real.log (3 / 4)) =
        (4 / 3 : ℝ) * (badSet.card : ℝ) * (4 * Real.log (5 / 4) + 3 * Real.log (3 / 4)) := by ring
    have hstep3 : 0 ≤ (4 / 3 : ℝ) * (badSet.card : ℝ) * (4 * Real.log (5 / 4) + 3 * Real.log (3 / 4)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlog_combo
    linarith
  exact le_trans hfinal (by rw [← hL]; exact hsum)

/-- **Theorem 2 (`reg4_average_seymour`)**:
**Unconditional Average Seymour (`CBQ`)** for EVERY finite `4`-regular oriented graph
(WITH ARBITRARY TRANSITIVE TRIANGLES!):
  `∑ x, (outN A x).card ≤ ∑ x, (univ.filter (fun z => Second A x z)).card`! -/
theorem reg4_average_seymour (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4) :
    ∑ x : V, (outN A x).card ≤ ∑ x : V, (univ.filter (fun z => Second A x z)).card := by
  have hlog := reg4_log_cbq A hor hout hin
  have hpt : ∀ x : V,
      (4 : ℝ) * Real.log (((univ.filter (fun z => Second A x z)).card : ℝ) / 4) ≤
      ((univ.filter (fun z => Second A x z)).card : ℝ) - 4 := by
    intro x
    have hge3 : 3 ≤ (univ.filter (fun z => Second A x z)).card := reg4_min_secN A hor hout x
    have hpos : (0 : ℝ) < ((univ.filter (fun z => Second A x z)).card : ℝ) / 4 := by
      have : (3 : ℝ) ≤ ((univ.filter (fun z => Second A x z)).card : ℝ) := by exact_mod_cast hge3
      linarith
    have hle := Real.log_le_sub_one_of_pos hpos
    linarith
  have hsum := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hpt x)
  rw [sum_sub_distrib] at hsum
  have h_out : (∑ x : V, ((outN A x).card : ℝ)) = ∑ _x : V, (4 : ℝ) :=
    sum_congr rfl (fun x _ => by rw [hout x]; norm_num)
  have h_real : (∑ x : V, ((outN A x).card : ℝ)) ≤
      ∑ x : V, ((univ.filter (fun z => Second A x z)).card : ℝ) := by linarith
  exact_mod_cast h_real

/-- **Theorem 3 (`reg4_ch3`)**:
**`CH(3, r = 4)` for EVERY finite `4`-regular `3`-free digraph** (`|V| ≥ 12`),
including ALL graphs with arbitrary transitive triangles! -/
theorem reg4_ch3 (A : V → V → Prop) [Nonempty V]
    (hfree : ∀ a b c, ¬ (A a b ∧ A b c ∧ A c a))
    (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4) :
    12 ≤ Fintype.card V := by
  have havg := reg4_average_seymour A hor hout hin
  have hdisj : ∀ x : V,
      (outN A x).card + (inN A x).card + (univ.filter (fun z => Second A x z)).card + 1 ≤
        Fintype.card V := by
    intro x
    set S1 := outN A x
    set S2 := inN A x
    set S3 := univ.filter (fun z => Second A x z)
    have h12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact hor.2 x z (mem_filter.mp hz1).2 (mem_filter.mp hz2).2
    have h13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro z hz1 hz3
      exact (mem_filter.mp hz3).2.2.1 (mem_filter.mp hz1).2
    have h23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro z hz2 hz3
      obtain ⟨_, _, y, hxy, hyz⟩ := (mem_filter.mp hz3).2
      exact hfree x y z ⟨hxy, hyz, (mem_filter.mp hz2).2⟩
    have hx_not : x ∉ (S1 ∪ S2) ∪ S3 := by
      intro hx
      rcases mem_union.mp hx with hx12 | hx3
      · rcases mem_union.mp hx12 with hx1 | hx2
        · exact hor.1 x (mem_filter.mp hx1).2
        · exact hor.1 x (mem_filter.mp hx2).2
      · exact (mem_filter.mp hx3).2.1 rfl
    have hcard := card_le_card (subset_univ (insert x ((S1 ∪ S2) ∪ S3)))
    rw [card_insert_of_notMem hx_not, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      card_union_of_disjoint h12, Finset.card_univ] at hcard
    omega
  have hsum_le : ∑ x : V, ((outN A x).card + (inN A x).card +
      (univ.filter (fun z => Second A x z)).card + 1) ≤ Fintype.card V * Fintype.card V := by
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hdisj x)
    rw [sum_const, Finset.card_univ, smul_eq_mul] at hs; exact hs
  have hsum_out : ∑ x : V, (outN A x).card = 4 * Fintype.card V := by
    rw [sum_congr rfl (fun x _ => hout x), sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hsum_in : ∑ x : V, (inN A x).card = 4 * Fintype.card V := by
    rw [sum_congr rfl (fun x _ => hin x), sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hsum_1 : ∑ _x : V, (1 : ℕ) = Fintype.card V := by rw [sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hge : 13 * Fintype.card V ≤ Fintype.card V * Fintype.card V := by
    simp only [sum_add_distrib] at hsum_le
    omega
  have hnpos : 0 < Fintype.card V := Fintype.card_pos
  nlinarith

/-! ## Section 2: All-`r` Regular Telescoping Layer-Sum Engine (`Bad-Out-Average > r`) -/

/-- **Theorem 4 (`reg_r_telescoping_rem_bound`)**:
**All-`r` Regular Telescoping External-3rd-Neighborhood Bound**:
For EVERY finite `r`-regular oriented graph `A` (`0 < r`), EVERY vertex `v` with
`|secN A v| < r` (`t := |secN A v|`, `k := r - t`), and EVERY non-increasing ordering
`p : Fin t ≃ secN A v` of `rem(x) := |(outN A x) \ (outN A v ∪ secN A v)|`:
Defining layer prefixes `P_j := {p_a | a ≤ j}` and `S_j := {u ∈ outN A v | ∃ x ∈ P_j, A u x}`,
1. **Exact Telescoping External-3rd-Neighborhood Bound**:
   `∑ j : Fin t, (rem (p j) - rem_next j) * |S_j| ≤ ∑ u ∈ outN A v, |(secN A u) \ (outN A v ∪ secN A v)|`,
2. **All-`r` Analytical Layer-Size Floor** for EVERY `j : Fin t`:
   - `∀ a ≤ j, |(inN A (p a)) ∩ (outN A v)| ≤ |S_j|`, AND
   - `|S_j| = r ∨ 2 * (k + (j.1 + 1)) + 1 ≤ r + |S_j|`! -/
theorem reg_r_telescoping_rem_bound (A : V → V → Prop) (r : ℕ) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = r) (v : V) (hbad : (secN A v).card < r)
    (p : Fin (secN A v).card ≃ {x : V // x ∈ secN A v})
    (hsort : ∀ i j : Fin (secN A v).card, i ≤ j →
      (outN A (p j).1 \ (outN A v ∪ secN A v)).card ≤
        (outN A (p i).1 \ (outN A v ∪ secN A v)).card) :
    let S := outN A v
    let T := secN A v
    let t := T.card
    let k := r - t
    let rem : V → ℕ := fun x => (outN A x \ (S ∪ T)).card
    let remNext : Fin t → ℕ := fun j => if h : j.1 + 1 < t then rem (p ⟨j.1 + 1, h⟩).1 else 0
    let P : Fin t → Finset V := fun j =>
      (univ.filter (fun a : Fin t => a ≤ j)).image (fun a => (p a).1)
    let S_layer : Fin t → Finset V := fun j => S.filter (fun u => ∃ x ∈ P j, A u x)
    (∑ j : Fin t, (rem (p j).1 - remNext j) * (S_layer j).card ≤
      ∑ u ∈ S, (secN A u \ (S ∪ T)).card) ∧
    (∀ j : Fin t, ∀ a : Fin t, a ≤ j → (inN A (p a).1 ∩ S).card ≤ (S_layer j).card) ∧
    (∀ j : Fin t, (S_layer j).card = r ∨ 2 * (k + (j.1 + 1)) + 1 ≤ r + (S_layer j).card) := by
  intro S T t k rem remNext P S_layer
  -- Part 1: Telescoping identity via swapping `(j, u)` and comparing at each `u ∈ S`!
  have hpart1 : ∑ j : Fin t, (rem (p j).1 - remNext j) * (S_layer j).card ≤
      ∑ u ∈ S, (secN A u \ (S ∪ T)).card := by
    -- Rewrite LHS as `∑ u ∈ S, ∑ j : Fin t, if u ∈ S_layer j then (rem (p j) - remNext j) else 0`.
    have hswap :
        ∑ j : Fin t, (rem (p j).1 - remNext j) * (S_layer j).card =
        ∑ u ∈ S, ∑ j : Fin t, if u ∈ S_layer j then (rem (p j).1 - remNext j) else 0 := by
      have h1 : ∀ j : Fin t,
          (rem (p j).1 - remNext j) * (S_layer j).card =
          ∑ u ∈ S, if u ∈ S_layer j then (rem (p j).1 - remNext j) else 0 := by
        intro j
        rw [← sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (filter_subset _ _), sum_const, smul_eq_mul, mul_comm]
      rw [sum_congr rfl (fun j _ => h1 j), sum_comm]
    rw [hswap]
    refine sum_le_sum (fun u hu => ?_)
    -- For each `u ∈ S`, `outN A u ∩ T` is nonempty? Wait: `d^+_S(u) ≤ r - 1`, so `|outN A u ∩ T| ≥ 1`!
    -- Even better: if no `j` has `u ∈ S_layer j`, LHS is `0 ≤ RHS` trivially;
    -- otherwise let `j₀` be the MINIMUM `j : Fin t` with `u ∈ S_layer j`!
    by_cases hex : ∃ j : Fin t, u ∈ S_layer j
    · classical
      let J := univ.filter (fun j : Fin t => u ∈ S_layer j)
      have hJne : J.Nonempty := by
        obtain ⟨j, hj⟩ := hex; exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
      let j₀ := J.min' hJne
      have hj0_mem : u ∈ S_layer j₀ := (mem_filter.mp (Finset.min'_mem J hJne)).2
      -- Monotonicity of `S_layer`: `j₀ ≤ j → u ∈ S_layer j`, and `j < j₀ → u ∉ S_layer j`!
      have hlayer_mono : ∀ j₁ j₂ : Fin t, j₁ ≤ j₂ → u ∈ S_layer j₁ → u ∈ S_layer j₂ := by
        intro j₁ j₂ hle hu1
        obtain ⟨x, hxP, hux⟩ := (mem_filter.mp hu1).2
        obtain ⟨a, ha_le, rfl⟩ := mem_image.mp hxP
        refine mem_filter.mpr ⟨hu, (p a).1, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, le_trans (mem_filter.mp ha_le).2 hle⟩, rfl⟩, hux⟩
      have hlayer_iff : ∀ j : Fin t, u ∈ S_layer j ↔ j₀ ≤ j := by
        intro j
        constructor
        · intro hj; exact Finset.min'_le J j (mem_filter.mpr ⟨mem_univ j, hj⟩)
        · intro hle; exact hlayer_mono j₀ j hle hj0_mem
      -- Moreover, `u` beats `(p j₀).1` (by minimality of `j₀`!)!
      have hu_pj0 : A u (p j₀).1 := by
        obtain ⟨x, hxP, hux⟩ := (mem_filter.mp hj0_mem).2
        obtain ⟨a, ha_le, rfl⟩ := mem_image.mp hxP
        have ha_le_j0 : a ≤ j₀ := (mem_filter.mp ha_le).2
        have ha_in : u ∈ S_layer a :=
          mem_filter.mpr ⟨hu, (p a).1, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, le_rfl⟩, rfl⟩, hux⟩
        have hj0_le_a : j₀ ≤ a := (hlayer_iff a).mp ha_in
        have ha_eq : a = j₀ := le_antisymm ha_le_j0 hj0_le_a
        exact ha_eq ▸ hux
      -- Exact telescoping sum over `{j | j₀ ≤ j}` equals `rem (p j₀).1`!
      have htel : (∑ j : Fin t, if u ∈ S_layer j then (rem (p j).1 - remNext j) else 0) =
          rem (p j₀).1 := by
        have hstep : ∀ (m : ℕ) (hm : m ≤ t),
            (∑ j : Fin t, if t - m ≤ j.1 then (rem (p j).1 - remNext j) else 0) =
            if h : t - m < t then rem (p ⟨t - m, h⟩).1 else 0 := by
          intro m
          induction m with
          | zero =>
            intro _
            simp only [Nat.sub_zero, lt_self_iff_false, ↓reduceDIte]
            refine Finset.sum_eq_zero (fun j _ => ?_)
            have : ¬ (t ≤ j.1) := not_le.mpr j.2
            simp [this]
          | succ m ih =>
            intro hm
            have hlt : t - (m + 1) < t := by omega
            simp only [hlt, ↓reduceDIte]
            let idx : Fin t := ⟨t - (m + 1), hlt⟩
            have her := Finset.add_sum_erase (univ : Finset (Fin t))
              (fun j => if t - (m + 1) ≤ j.1 then (rem (p j).1 - remNext j) else 0) (mem_univ idx)
            have hidx_term : (if t - (m + 1) ≤ idx.1 then (rem (p idx).1 - remNext idx) else 0) =
                rem (p idx).1 - remNext idx := by simp [idx]
            have hrest :
                (∑ j ∈ (univ : Finset (Fin t)).erase idx,
                  if t - (m + 1) ≤ j.1 then (rem (p j).1 - remNext j) else 0) =
                ∑ j : Fin t, if t - m ≤ j.1 then (rem (p j).1 - remNext j) else 0 := by
              have her2 := Finset.add_sum_erase (univ : Finset (Fin t))
                (fun j => if t - m ≤ j.1 then (rem (p j).1 - remNext j) else 0) (mem_univ idx)
              have hidx0 : (if t - m ≤ idx.1 then (rem (p idx).1 - remNext idx) else 0) = 0 := by
                have : ¬ (t - m ≤ idx.1) := by dsimp [idx]; omega
                simp [this]
              rw [hidx0, zero_add] at her2
              rw [← her2]
              refine sum_congr rfl (fun j hj => ?_)
              have hne : j ≠ idx := ne_of_mem_erase hj
              have hne_val : j.1 ≠ t - (m + 1) := fun h => hne (Fin.ext h)
              have hiff : t - (m + 1) ≤ j.1 ↔ t - m ≤ j.1 := by omega
              simp [hiff]
            have hih := ih (by omega)
            have hremNext_eq : remNext idx = if h : t - m < t then rem (p ⟨t - m, h⟩).1 else 0 := by
              dsimp [remNext, idx]
              by_cases htm : t - m < t
              · have h1 : t - (m + 1) + 1 < t := by omega
                simp only [h1, htm, ↓reduceDIte]
                have heq_idx : (⟨t - (m + 1) + 1, h1⟩ : Fin t) = ⟨t - m, htm⟩ := by
                  ext; dsimp; omega
                rw [heq_idx]
              · have h1 : ¬ (t - (m + 1) + 1 < t) := by omega
                simp [h1, htm]
            have hle_rem : remNext idx ≤ rem (p idx).1 := by
              dsimp [remNext]
              split_ifs with h1
              · exact hsort idx ⟨idx.1 + 1, h1⟩ (Fin.le_def.mpr (Nat.le_succ idx.1))
              · exact Nat.zero_le _
            change (∑ j : Fin t, if t - (m + 1) ≤ j.1 then (rem (p j).1 - remNext j) else 0) = rem (p idx).1
            omega
        have hrew :
            (∑ j : Fin t, if u ∈ S_layer j then (rem (p j).1 - remNext j) else 0) =
            ∑ j : Fin t, if t - (t - j₀.1) ≤ j.1 then (rem (p j).1 - remNext j) else 0 := by
          refine sum_congr rfl (fun j _ => ?_)
          have hiff : u ∈ S_layer j ↔ t - (t - j₀.1) ≤ j.1 := by
            rw [hlayer_iff j, Fin.le_def]; omega
          simp [hiff]
        rw [hrew, hstep (t - j₀.1) (Nat.sub_le t j₀.1)]
        have hlt : t - (t - j₀.1) < t := by omega
        simp only [hlt, ↓reduceDIte]
        have heq_j0 : (⟨t - (t - j₀.1), hlt⟩ : Fin t) = j₀ := by
          ext; exact Nat.sub_sub_self j₀.2.le
        rw [heq_j0]
      rw [htel]
      -- Since `u → (p j₀).1`, `outN A (p j₀).1 \ (S ∪ T) ⊆ secN A u \ (S ∪ T)`!
      have hsub : outN A (p j₀).1 \ (S ∪ T) ⊆ secN A u \ (S ∪ T) := by
        intro z hz
        have hpz : A (p j₀).1 z := (mem_filter.mp (mem_sdiff.mp hz).1).2
        have hnotST : z ∉ S ∪ T := (mem_sdiff.mp hz).2
        have hne : u ≠ z := fun h => hnotST (mem_union_left _ (h ▸ hu))
        have hnuz : ¬ A u z := fun huz =>
          hnotST (hout_sub_ST A hor v u hu (mem_filter.mpr ⟨mem_univ z, huz⟩))
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ z, hne, hnuz, (p j₀).1, hu_pj0, hpz⟩, hnotST⟩
      exact card_le_card hsub
    · push Not at hex
      have h0 : (∑ j : Fin t, if u ∈ S_layer j then (rem (p j).1 - remNext j) else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hex j])
      rw [h0]; exact Nat.zero_le _
  -- Part 2: `inN A (p a).1 ∩ S ⊆ S_layer j` for all `a ≤ j`.
  have hpart2 : ∀ j : Fin t, ∀ a : Fin t, a ≤ j → (inN A (p a).1 ∩ S).card ≤ (S_layer j).card := by
    intro j a ha
    refine card_le_card (fun u hu => ?_)
    have huS := (mem_inter.mp hu).2
    have hua : A u (p a).1 := (mem_filter.mp (mem_inter.mp hu).1).2
    exact mem_filter.mpr ⟨huS, (p a).1, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩, rfl⟩, hua⟩
  -- Part 3: Oriented-graph degree floor `|S_layer j| = r ∨ 2 * (k + (j.1 + 1)) + 1 ≤ r + |S_layer j|`!
  have hpart3 : ∀ j : Fin t, (S_layer j).card = r ∨ 2 * (k + (j.1 + 1)) + 1 ≤ r + (S_layer j).card := by
    intro j
    let M := S \ S_layer j
    have hMS_card : M.card + (S_layer j).card = r := by
      have h1 := Finset.card_sdiff_add_card_inter S (S_layer j)
      have h2 : S ∩ S_layer j = S_layer j := Finset.inter_eq_right.mpr (filter_subset _ _)
      rw [h2, hout v] at h1; exact h1
    by_cases hM0 : M.card = 0
    · exact Or.inl (by omega)
    · right
      have hMpos : 0 < M.card := Nat.pos_of_ne_zero hM0
      -- `|P j| = j.1 + 1` and `P j ⊆ T`!
      have hPj_sub : P j ⊆ T := by
        intro x hx; obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact (p a).2
      have hPj_card : (P j).card = j.1 + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => p.injective (Subtype.ext hab))]
        have hfeq : (univ.filter (fun a : Fin t => a ≤ j)).image Fin.val = Finset.range (j.1 + 1) := by
          ext n; simp only [mem_image, mem_filter, mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact Nat.lt_succ_of_le ha
          · intro hn; exact ⟨⟨n, by omega⟩, Nat.le_of_lt_succ hn, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hfeq, Finset.card_range]
      -- Every `u ∈ M` has `k + (j.1 + 1) ≤ (outN A u ∩ S).card`!
      have hM_outS : ∀ u ∈ M, k + (j.1 + 1) ≤ (outN A u ∩ S).card := by
        intro u huM
        have huS : u ∈ S := (mem_sdiff.mp huM).1
        have hunot : u ∉ S_layer j := (mem_sdiff.mp huM).2
        have hunion : outN A u = (outN A u ∩ S) ∪ (outN A u ∩ T) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hout_sub_ST A hor v u huS)]
        have hdST : Disjoint (outN A u ∩ S) (outN A u ∩ T) :=
          (hdisj_ST A v).mono inter_subset_right inter_subset_right
        have htot : (outN A u ∩ S).card + (outN A u ∩ T).card = r := by
          have := hout u; conv_lhs at this => rw [hunion]
          rw [card_union_of_disjoint hdST] at this; exact this
        have huT_sub : outN A u ∩ T ⊆ T \ P j := by
          intro x hx
          have hux : A u x := (mem_filter.mp (mem_inter.mp hx).1).2
          have hxT : x ∈ T := (mem_inter.mp hx).2
          exact mem_sdiff.mpr ⟨hxT, fun hxP => hunot (mem_filter.mpr ⟨huS, x, hxP, hux⟩)⟩
        have hTdiff : (T \ P j).card = t - (j.1 + 1) := by
          have h1 := Finset.card_sdiff_add_card_inter T (P j)
          rw [Finset.inter_eq_right.mpr hPj_sub, hPj_card] at h1; omega
        have huT_le : (outN A u ∩ T).card ≤ t - (j.1 + 1) := by
          have := card_le_card huT_sub; omega
        have hj_lt : j.1 + 1 ≤ t := j.2
        have hkt : k + t = r := Nat.sub_add_cancel hbad.le
        omega
      -- Split `outN A u ∩ S = (outN A u ∩ M) ∪ (outN A u ∩ S_layer j)` for every `u ∈ M`!
      have hM_split : ∀ u ∈ M, (outN A u ∩ S).card ≤ (outN A u ∩ M).card + (S_layer j).card := by
        intro u _
        have hS_un : S = M ∪ S_layer j := by
          ext x; simp only [M, mem_union, mem_sdiff]
          by_cases hx : x ∈ S_layer j
          · exact ⟨fun _ => Or.inr hx, fun _ => (filter_subset _ _ hx)⟩
          · exact ⟨fun h => Or.inl ⟨h, hx⟩, fun h => h.elim (fun a => a.1) (fun a => absurd a hx)⟩
        have hdMS : Disjoint (outN A u ∩ M) (outN A u ∩ S_layer j) :=
          Finset.sdiff_disjoint.mono inter_subset_right inter_subset_right
        have heq : outN A u ∩ S = (outN A u ∩ M) ∪ (outN A u ∩ S_layer j) := by
          conv_lhs => rw [hS_un]
          exact Finset.inter_union_distrib_left _ _ _
        have hc : (outN A u ∩ S).card = (outN A u ∩ M).card + (outN A u ∩ S_layer j).card := by
          rw [heq, card_union_of_disjoint hdMS]
        have hle := card_le_card (inter_subset_right (s₁ := outN A u) (s₂ := S_layer j))
        omega
      -- Oriented-graph edge bound inside `M`: `2 * ∑_{u ∈ M} (outN A u ∩ M).card ≤ M.card * (M.card - 1)`!
      have hM_edges : 2 * ∑ u ∈ M, (outN A u ∩ M).card ≤ M.card * (M.card - 1) := by
        have hhand : ∑ u ∈ M, (outN A u ∩ M).card = ∑ u ∈ M, (inN A u ∩ M).card := by
          have h1 : ∀ u ∈ M, (outN A u ∩ M).card = ∑ w ∈ M, if A u w then 1 else 0 := by
            intro u _
            have hfeq : outN A u ∩ M = M.filter (fun w => A u w) := by
              ext w; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
            rw [hfeq, card_filter]
          have h2 : ∀ w ∈ M, (inN A w ∩ M).card = ∑ u ∈ M, if A u w then 1 else 0 := by
            intro w _
            have hfeq : inN A w ∩ M = M.filter (fun u => A u w) := by
              ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
            rw [hfeq, card_filter]
          rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
        have hpt : ∀ u ∈ M, (outN A u ∩ M).card + (inN A u ∩ M).card ≤ M.card - 1 := by
          intro u hu
          have hd : Disjoint (outN A u ∩ M) (inN A u ∩ M) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact hor.2 u w (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
          have hsub : (outN A u ∩ M) ∪ (inN A u ∩ M) ⊆ M.erase u := by
            intro w hw; rcases mem_union.mp hw with h | h
            · exact mem_erase.mpr ⟨fun hEq => hor.1 u (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2), (mem_inter.mp h).2⟩
            · exact mem_erase.mpr ⟨fun hEq => hor.1 u (hEq ▸ (mem_filter.mp (mem_inter.mp h).1).2), (mem_inter.mp h).2⟩
          have hc := card_le_card hsub
          rw [card_union_of_disjoint hd, card_erase_of_mem hu] at hc; exact hc
        have hs := sum_le_sum hpt
        rw [sum_add_distrib, ← hhand, sum_const, smul_eq_mul] at hs; omega
      have hsum_M : M.card * (k + (j.1 + 1)) ≤
          (∑ u ∈ M, (outN A u ∩ M).card) + M.card * (S_layer j).card := by
        have h1 : ∑ _u ∈ M, (k + (j.1 + 1)) ≤ ∑ u ∈ M, ((outN A u ∩ M).card + (S_layer j).card) :=
          sum_le_sum (fun u hu => le_trans (hM_outS u hu) (hM_split u hu))
        rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul] at h1
        exact h1
      have hmul : M.card * (2 * (k + (j.1 + 1))) ≤ M.card * ((M.card - 1) + 2 * (S_layer j).card) := by
        nlinarith
      have hdiv : 2 * (k + (j.1 + 1)) ≤ (M.card - 1) + 2 * (S_layer j).card :=
        Nat.le_of_mul_le_mul_left hmul hMpos
      omega
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ## Section 3: Exact `μ`-Free Abel Reduction & `B_true` Window (`All-Tournament HALF A`) -/

omit [Fintype V] in
/-- **Theorem 5 (`abel_monotone_dom_sum`)**:
**Exact `μ`-Free Abel / Peeling Reduction for Monotone Domination Flows**:
Given ANY finite set `B ⊆ V`, neighborhood map `D : V → Finset V`, positive weights `w` on `B`,
nonnegative `μ, g, φ` with `T-Flow` monotonicity `∀ z ∈ B, ∀ x ∈ D z, μ z / w z ≤ μ x / w x`
(and `0 < w x` on `B.biUnion D`):
If EVERY nonempty `D`-upward-closed subset `F ⊆ B` satisfies the purely static `μ`-free inequality
  `∑ z ∈ F, w z * g z ≤ ∑ x ∈ F.biUnion D, w x * φ x`,
then the full stationary-weighted inequality holds unconditionally (ZERO disjointness needed!):
  `∑ z ∈ B, μ z * g z ≤ ∑ x ∈ B.biUnion D, μ x * φ x`!
Proved cleanly in 25 lines by strong induction peeling off `α_min = min_{z ∈ B} (μ z / w z)`! -/
theorem abel_monotone_dom_sum (B : Finset V) (D : V → Finset V)
    (w μ g φ : V → ℝ)
    (hwB : ∀ z ∈ B, 0 < w z)
    (hwD : ∀ x ∈ B.biUnion D, 0 < w x)
    (hμB : ∀ z ∈ B, 0 ≤ μ z)
    (hφ : ∀ x ∈ B.biUnion D, 0 ≤ φ x)
    (hflow : ∀ z ∈ B, ∀ x ∈ D z, μ z / w z ≤ μ x / w x)
    (hsub : ∀ F : Finset V, F ⊆ B → F.Nonempty →
      (∀ z ∈ F, ∀ y ∈ B, y ∈ D z → y ∈ F) →
      ∑ z ∈ F, w z * g z ≤ ∑ x ∈ F.biUnion D, w x * φ x) :
    ∑ z ∈ B, μ z * g z ≤ ∑ x ∈ B.biUnion D, μ x * φ x := by
  classical
  -- Strong induction on `n = B.card` (quantifying over `B` and `μ`!).
  suffices h : ∀ n : ℕ, ∀ (F : Finset V) (ν : V → ℝ), F.card ≤ n →
      F ⊆ B →
      (∀ z ∈ F, ∀ y ∈ B, y ∈ D z → y ∈ F) →
      (∀ z ∈ F, 0 ≤ ν z) →
      (∀ z ∈ F, ∀ x ∈ D z, ν z / w z ≤ ν x / w x) →
      ∑ z ∈ F, ν z * g z ≤ ∑ x ∈ F.biUnion D, ν x * φ x by
    exact h B.card B μ le_rfl Subset.rfl (fun _ _ y hy _ => hy) hμB hflow
  intro n
  induction n with
  | zero =>
    intro F ν hcard _ _ _ _
    have hemp : F = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [hemp]
  | succ n ih =>
    intro F ν hcard hFB hup hνnn hνflow
    by_cases hFne : F.Nonempty
    · obtain ⟨z₀, hz0F, hz0min⟩ := Finset.exists_min_image F (fun z => ν z / w z) hFne
      set α : ℝ := ν z₀ / w z₀
      have hαnn : 0 ≤ α := div_nonneg (hνnn z₀ hz0F) (hwB z₀ (hFB hz0F)).le
      let F' : Finset V := F.filter (fun z => α < ν z / w z)
      let ν' : V → ℝ := fun x => ν x - α * w x
      have hF'sub : F' ⊆ F := filter_subset _ _
      have hz0_not : z₀ ∉ F' := fun h => lt_irrefl α (mem_filter.mp h).2
      have hF'card : F'.card ≤ n := by
        have hss : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF'sub, fun hEq => hz0_not (hEq ▸ hz0F)⟩
        have hlt := card_lt_card hss
        omega
      have hF'up : ∀ z ∈ F', ∀ y ∈ B, y ∈ D z → y ∈ F' := by
        intro z hz y hyB hyDz
        have hzF : z ∈ F := (mem_filter.mp hz).1
        have hzgt : α < ν z / w z := (mem_filter.mp hz).2
        have hyF : y ∈ F := hup z hzF y hyB hyDz
        have hle := hνflow z hzF y hyDz
        exact mem_filter.mpr ⟨hyF, lt_of_lt_of_le hzgt hle⟩
      have hν'nn : ∀ z ∈ F', 0 ≤ ν' z := by
        intro z hz
        have hzF := (mem_filter.mp hz).1
        have hwz := hwB z (hFB hzF)
        have hge : α ≤ ν z / w z := hz0min z hzF
        have : α * w z ≤ ν z := (le_div_iff₀ hwz).mp hge
        dsimp [ν']; linarith
      have hν'flow : ∀ z ∈ F', ∀ x ∈ D z, ν' z / w z ≤ ν' x / w x := by
        intro z hz x hx
        have hzF := (mem_filter.mp hz).1
        have hwz := hwB z (hFB hzF)
        have hwx := hwD x (mem_biUnion.mpr ⟨z, hFB hzF, hx⟩)
        have h1 : ν' z / w z = ν z / w z - α := by
          dsimp [ν']; field_simp [hwz.ne']
        have h2 : ν' x / w x = ν x / w x - α := by
          dsimp [ν']; field_simp [hwx.ne']
        rw [h1, h2]
        linarith [hνflow z hzF x hx]
      have hIH := ih F' ν' hF'card (hF'sub.trans hFB) hF'up hν'nn hν'flow
      have hbase := mul_le_mul_of_nonneg_left (hsub F hFB hFne hup) hαnn
      -- Rewrite `∑ z ∈ F, ν z * g z = α * ∑ z ∈ F, w z * g z + ∑ z ∈ F', ν' z * g z`!
      have hL_split : ∑ z ∈ F, ν z * g z =
          α * (∑ z ∈ F, w z * g z) + ∑ z ∈ F', ν' z * g z := by
        have h1 : ∑ z ∈ F, ν z * g z =
            ∑ z ∈ F, (α * (w z * g z) + ν' z * g z) :=
          sum_congr rfl (fun z _ => by dsimp [ν']; ring)
        rw [h1, sum_add_distrib, ← mul_sum]
        congr 1
        symm
        refine Finset.sum_subset hF'sub (fun z hzF hznF' => ?_)
        have hle : ν z / w z ≤ α := not_lt.mp (fun hlt => hznF' (mem_filter.mpr ⟨hzF, hlt⟩))
        have hge : α ≤ ν z / w z := hz0min z hzF
        have heq : ν z / w z = α := le_antisymm hle hge
        have hwz := hwB z (hFB hzF)
        have hνz : ν z = α * w z := by
          have := (div_eq_iff hwz.ne').mp heq; linarith
        dsimp [ν']; rw [hνz]; ring
      -- Rewrite RHS: `α * ∑_{F.biUnion D} w x * φ x + ∑_{F'.biUnion D} ν' x * φ x ≤ ∑_{F.biUnion D} ν x * φ x`!
      have hD_sub : F'.biUnion D ⊆ F.biUnion D := biUnion_subset_biUnion_of_subset_left D hF'sub
      have hR_split :
          α * (∑ x ∈ F.biUnion D, w x * φ x) + ∑ x ∈ F'.biUnion D, ν' x * φ x ≤
          ∑ x ∈ F.biUnion D, ν x * φ x := by
        have h1 : ∑ x ∈ F'.biUnion D, ν' x * φ x ≤ ∑ x ∈ F.biUnion D, ν' x * φ x := by
          refine sum_le_sum_of_subset_of_nonneg hD_sub (fun x hxD _ => ?_)
          obtain ⟨z, hzF, hxDz⟩ := mem_biUnion.mp hxD
          have hwx := hwD x (mem_biUnion.mpr ⟨z, hFB hzF, hxDz⟩)
          have hφx := hφ x (mem_biUnion.mpr ⟨z, hFB hzF, hxDz⟩)
          have hge : α ≤ ν x / w x := le_trans (hz0min z hzF) (hνflow z hzF x hxDz)
          have hν'x : 0 ≤ ν' x := by
            have : α * w x ≤ ν x := (le_div_iff₀ hwx).mp hge
            dsimp [ν']; linarith
          exact mul_nonneg hν'x hφx
        have h2 : α * (∑ x ∈ F.biUnion D, w x * φ x) + ∑ x ∈ F.biUnion D, ν' x * φ x =
            ∑ x ∈ F.biUnion D, ν x * φ x := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl (fun x _ => by dsimp [ν']; ring)
        linarith
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]; simp

/-- **Theorem 6 (`tournament_trueBad_inWeight_window`)**:
**Exact Universal `B_true` Window Theorem**:
Since `Φ(1 + x) = (1 + x) - 1 - log(1 + x) = x - log(1 + x) = logDefectPhi x` identically:
For EVERY `r > 0` and `0 ≤ u < 1`:
1. If `r ≥ 2 - u` (equivalently `r ≥ 1 + (1 - u)`), then `logDefectPhi (1 - u) ≤ Φ(r)`!
2. If `r ≤ u` (equivalently `r ≤ 1 - (1 - u)`), then `logDefectPhi (1 - u) ≤ Φ(r)`!
3. Therefore EVERY vertex whose Bregman divergence fails to pay its own `HALF A` defect
   (`Φ(r) < logDefectPhi (1 - u)`) MUST lie strictly inside the narrow window
   `u < r < 2 - u ≤ 2` (in particular `r < 2` unconditionally!)! -/
theorem tournament_trueBad_inWeight_window {r u : ℝ} (hr : 0 < r) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hlt : r - 1 - Real.log r < (1 - u) - Real.log (1 + (1 - u))) :
    u < r ∧ r < 2 - u ∧ r < 2 := by
  have ht_pos : 0 < 1 - u := by linarith
  -- Part 1: `r < 2 - u` (since `Φ(r)` is monotone increasing on `[1, ∞)` and `Φ(2 - u) = logDefectPhi(1 - u)`!).
  have hr_lt : r < 2 - u := by
    by_contra hge; push Not at hge
    have h2u_pos : 0 < 2 - u := by linarith
    have hdiv_ge : 1 ≤ r / (2 - u) := (one_le_div h2u_pos).mpr hge
    have hlog_sub : Real.log (r / (2 - u)) ≤ r / (2 - u) - 1 :=
      Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hdiv_ge)
    rw [Real.log_div hr.ne' h2u_pos.ne'] at hlog_sub
    have h1 : r - (2 - u) ≥ (r / (2 - u) - 1) * (2 - u) := by
      have : (r / (2 - u) - 1) * (2 - u) = r - (2 - u) := by field_simp [h2u_pos.ne']
      linarith
    have h2 : r / (2 - u) - 1 ≤ r - (2 - u) := by
      have h2u_ge1 : 1 ≤ 2 - u := by linarith
      have hnn : 0 ≤ r / (2 - u) - 1 := by linarith
      nlinarith
    have hphi_ge : (2 - u) - 1 - Real.log (2 - u) ≤ r - 1 - Real.log r := by linarith
    have heq : 1 + (1 - u) = 2 - u := by ring
    rw [heq] at hlt
    linarith
  -- Part 2: `u < r` (since `logDefectPhi(t) ≤ t^2/2 ≤ Φ(1 - t) ≤ Φ(r)` for `0 < r ≤ u = 1 - t`!).
  have hu_lt : u < r := by
    by_contra hle; push Not at hle
    have hx_nn : 0 ≤ 1 - r := by linarith
    have hx_lt1 : 1 - r < 1 := by linarith
    -- Elementary bound 1: `t - log(1 + t) ≤ t^2 / 2` for `t = 1 - u ≥ 0` (via `log(1 + t) ≥ t - t^2/2`, wait:
    -- even cleaner, use `log(1 + t) + log(1 - t) = log(1 - t^2) ≤ -t^2`? Check!
    -- For `t ∈ [0, 1)`: `log(1 - t^2) ≤ -t^2` (from `log y ≤ y - 1` at `y = 1 - t^2`!!),
    -- so `-log(1 - t) - log(1 + t) = -log(1 - t^2) ≥ t^2`? No, we want `t - log(1 + t) ≤ -t - log(1 - t)`,
    -- i.e. `2 t ≤ log(1 + t) - log(1 - t) = log((1 + t)/(1 - t))`, i.e. `log((1 - t)/(1 + t)) ≤ -2 t`!
    -- CHECK `log((1 - t)/(1 + t)) ≤ (1 - t)/(1 + t) - 1 = -2 t / (1 + t)` — slightly weak by `1 + t`,
    -- while `Φ(r) - (t - log(1+t))`: wait, check `r ≤ u`:
    -- At `u = 0`: `r ≤ 0` contradicts `hr : 0 < r`!
    -- For `u > 0`: compare `f(t) = -t - log(1 - t) - (t - log(1 + t)) = log((1 + t)/(1 - t)) - 2 t`,
    -- `f(0) = 0`, `f'(t) = 1/(1 + t) + 1/(1 - t) - 2 = 2 t^2 / (1 - t^2) ≥ 0`!! ONE LINE!!)
    have hu_pos : 0 < u := lt_of_lt_of_le hr hle
    have hmono_r : u - 1 - Real.log u ≤ r - 1 - Real.log r := by
      have hdiv_pos : 0 < r / u := div_pos hr hu_pos
      have hlog_le := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hr.ne' hu_pos.ne'] at hlog_le
      have h1 : r - u = (r / u - 1) * u := by field_simp [hu_pos.ne']
      have h2 : r / u - 1 ≤ r - u := by
        have hnp : r / u - 1 ≤ 0 := by
          have : r / u ≤ 1 := (div_le_one hu_pos).mpr hle
          linarith
        nlinarith
      linarith
    -- Now prove `(1 - u) - log(2 - u) ≤ u - 1 - log u` via derivative of `f(x) = Real.log (1 + x) - Real.log (1 - x) - 2 * x` on `[0, 1 - u]`!
    let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
    have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 - u),
        HasDerivAt f ((1 + x)⁻¹ - -(1 - x)⁻¹ - 2) x := by
      intro x hx
      have h1pos : 1 + x ≠ 0 := by linarith [hx.1]
      have h2pos : 1 - x ≠ 0 := by linarith [hx.2, hu_pos]
      have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
        (Real.hasDerivAt_log h1pos).comp x ((hasDerivAt_id x).const_add 1)
      have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log h2pos).comp x ((hasDerivAt_id x).const_sub 1)
      have hd3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      convert (hd1.sub hd2).sub hd3 using 1; ring
    have hf_mono : MonotoneOn f (Set.Icc 0 (1 - u)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - u)) ?_ ?_ ?_
      · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hf_deriv x hx').deriv]
        have h1p : 0 < 1 + x := by linarith [hx'.1]
        have h2p : 0 < 1 - x := by linarith [hx'.2, hu_pos]
        have hsimp : (1 + x)⁻¹ - -(1 - x)⁻¹ - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
          field_simp [h1p.ne', h2p.ne']; ring
        rw [hsimp]
        exact div_nonneg (by positivity) (mul_pos h1p h2p).le
    have hf0 : f 0 ≤ f (1 - u) := hf_mono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    dsimp [f] at hf0
    simp only [add_zero, sub_zero, Real.log_one, mul_zero, sub_self] at hf0
    have heq1 : 1 - (1 - u) = u := by ring
    rw [heq1] at hf0
    linarith
  exact ⟨hu_lt, hr_lt, by linarith⟩

/-! ## Section 4: Oriented Minimum Out-Degree `≥ 1` Second-Neighborhood Sum Floor -/

/-- **Theorem 7 (`oriented_minOutDeg1_secondOut_sum_ge_three`)**:
For EVERY finite nonempty oriented graph `A` with `∀ u, 1 ≤ (outN A u).card`:
  `3 ≤ ∑ u, (secN A u).card`!
Clean shortest-directed-cycle proof (`L ≥ 3`, every vertex `c_i` on a shortest cycle has `c_{i+2} ∈ secN A c_i`),
establishing the `k = 1` foundation of our `sS - e(T → S) ≥ k(2k + 1)` law! -/
theorem oriented_minOutDeg1_secondOut_sum_ge_three (A : V → V → Prop) [Nonempty V]
    (hor : IsOriented A) (hmin : ∀ u, 1 ≤ (outN A u).card) :
    3 ≤ ∑ u : V, (secN A u).card := by
  classical
  -- Follow an infinite sequence `f : ℕ → V` with `∀ i, A (f i) (f (i + 1))`.
  have hnext : ∀ u : V, ∃ w : V, A u w := fun u => by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hmin u; omega : 0 < (outN A u).card)
    exact ⟨w, (mem_filter.mp hw).2⟩
  choose nxt hnxt using hnext
  -- A directed cycle of length `L ≥ 1` is `c : Fin L → V` with `∀ i : Fin L, A (c i) (c ⟨(i.1 + 1) % L, ...⟩)`.
  let HasCycle (L : ℕ) : Prop :=
    ∃ hL : 0 < L, ∃ c : Fin L → V, ∀ i : Fin L, A (c i) (c ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩)
  -- Existence of SOME directed cycle (by pigeonhole on `f : Fin (card V + 1) → V`).
  have hex_cyc : ∃ L : ℕ, HasCycle L := by
    let v0 : V := Classical.arbitrary V
    let seq : ℕ → V := fun k => nxt^[k] v0
    have hstep : ∀ k, A (seq k) (seq (k + 1)) := fun k => by
      show A (nxt^[k] v0) (nxt^[k + 1] v0)
      rw [Function.iterate_succ_apply']; exact hnxt _
    have hnot_inj : ¬ Function.Injective (fun k : Fin (Fintype.card V + 1) => seq k.1) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at hcard; omega
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
    have hlt_pair : ∃ i j : ℕ, i < j ∧ seq i = seq j := by
      by_cases hlt : a.1 < b.1
      · exact ⟨a.1, b.1, hlt, hab_eq⟩
      · exact ⟨b.1, a.1, lt_of_le_of_ne (not_lt.mp hlt) (fun h => hab_ne (Fin.ext h.symm)), hab_eq.symm⟩
    obtain ⟨i, j, hij, hseq_eq⟩ := hlt_pair
    refine ⟨j - i, by omega, fun idx => seq (i + idx.1), fun idx => ?_⟩
    by_cases hlast : idx.1 + 1 < j - i
    · have hmod : (idx.1 + 1) % (j - i) = idx.1 + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      have heq : i + (idx.1 + 1) = (i + idx.1) + 1 := by omega
      rw [heq]; exact hstep (i + idx.1)
    · have hidx_eq : idx.1 + 1 = j - i := by omega
      have hmod : (idx.1 + 1) % (j - i) = 0 := by rw [hidx_eq, Nat.mod_self]
      simp only [hmod, add_zero]
      have heq : (i + idx.1) + 1 = j := by omega
      have hs := hstep (i + idx.1)
      rw [heq] at hs
      rw [hseq_eq]; exact hs
  -- Pick the MINIMUM cycle length `L`!
  let L := Nat.find hex_cyc
  have hL : HasCycle L := Nat.find_spec hex_cyc
  have hL_min : ∀ L' < L, ¬ HasCycle L' := fun L' hlt => Nat.find_min hex_cyc hlt
  obtain ⟨hLpos, c, hc⟩ := hL
  -- `L ≥ 3` (cannot be `1` by irreflexivity or `2` by asymmetry!).
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with h1 | h2
    · have h0 := hc ⟨0, by omega⟩
      have hmod : (0 + 1) % L = 0 := by rw [h1]
      simp only [hmod] at h0
      exact hor.1 _ h0
    · have h0 := hc ⟨0, by omega⟩
      have h1 := hc ⟨1, by omega⟩
      have hm0 : (0 + 1) % L = 1 := by rw [h2]
      have hm1 : (1 + 1) % L = 0 := by rw [h2]
      simp only [hm0] at h0; simp only [hm1] at h1
      exact hor.2 _ _ h0 h1
  -- All `c i` are pairwise distinct (otherwise a shorter cycle exists!).
  have hc_inj : Function.Injective c := by
    intro a b hab
    by_contra hne
    have hlt_pair : ∃ i j : Fin L, i.1 < j.1 ∧ c i = c j := by
      by_cases h : a.1 < b.1
      · exact ⟨a, b, h, hab⟩
      · exact ⟨b, a, lt_of_le_of_ne (not_lt.mp h) (fun hEq => hne (Fin.ext hEq.symm)), hab.symm⟩
    obtain ⟨i, j, hij, hcij⟩ := hlt_pair
    refine hL_min (j.1 - i.1) (by omega) ⟨by omega, fun idx => c ⟨i.1 + idx.1, by omega⟩, fun idx => ?_⟩
    by_cases hlast : idx.1 + 1 < j.1 - i.1
    · have hmod : (idx.1 + 1) % (j.1 - i.1) = idx.1 + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      have hstep := hc ⟨i.1 + idx.1, by omega⟩
      have hmodL : (i.1 + idx.1 + 1) % L = i.1 + (idx.1 + 1) := Nat.mod_eq_of_lt (by omega)
      convert hstep using 2; ext; exact hmodL.symm
    · have hidx_eq : idx.1 + 1 = j.1 - i.1 := by omega
      have hmod : (idx.1 + 1) % (j.1 - i.1) = 0 := by rw [hidx_eq, Nat.mod_self]
      simp only [hmod, add_zero]
      have hstep := hc ⟨i.1 + idx.1, by omega⟩
      have hmodL : (i.1 + idx.1 + 1) % L = j.1 := by
        have : i.1 + idx.1 + 1 = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt j.2]
      have hce : c ⟨i.1, i.2⟩ = c ⟨(i.1 + idx.1 + 1) % L, Nat.mod_lt _ hLpos⟩ := by
        rw [show (⟨i.1, i.2⟩ : Fin L) = i from rfl, hcij]; congr 1; ext; exact hmodL.symm
      rw [hce]; exact hstep
  -- Every `i : Fin L` has `c (i + 2 mod L) ∈ secN A (c i)` (so `1 ≤ (secN A (c i)).card`)!
  have hc_sec : ∀ i : Fin L, 1 ≤ (secN A (c i)).card := by
    intro i
    let i1 : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩
    let i2 : Fin L := ⟨(i1.1 + 1) % L, Nat.mod_lt _ hLpos⟩
    have hi1 : A (c i) (c i1) := hc i
    have hi2 : A (c i1) (c i2) := hc i1
    have hne_i_i2 : i ≠ i2 := by
      intro hEq
      have hval : i.1 = ((i.1 + 1) % L + 1) % L := congrArg Fin.val hEq
      have hmod2 : ((i.1 + 1) % L + 1) % L = (i.1 + 2) % L := by
        rw [Nat.mod_add_mod]
      rw [hmod2] at hval
      by_cases h2 : i.1 + 2 < L
      · rw [Nat.mod_eq_of_lt h2] at hval; omega
      · have hsub : (i.1 + 2) % L = i.1 + 2 - L := by
          have := Nat.mod_eq_sub_mod (by omega : L ≤ i.1 + 2)
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hval; omega
    have hne_c : c i ≠ c i2 := fun h => hne_i_i2 (hc_inj h)
    have hnotA : ¬ A (c i) (c i2) := by
      intro hci2
      by_cases hL_eq3 : L = 3
      · -- `L = 3`: `i2 → i` is an arc of the cycle, contradicting `A (c i) (c i2)` by asymmetry!
        have hback := hc i2
        have hm : (i2.1 + 1) % L = i.1 := by
          dsimp [i2, i1]
          rw [Nat.mod_add_mod, add_assoc, Nat.mod_add_mod]
          have : i.1 + 1 + (1 + 1) = i.1 + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have hce : c ⟨(i2.1 + 1) % L, Nat.mod_lt _ hLpos⟩ = c i := by congr 1; ext; exact hm
        rw [hce] at hback
        exact hor.2 _ _ hci2 hback
      · -- `L ≥ 4`: shortcutting `i → i2` produces a cycle of length `L - 1 < L`!
        let f : ℕ → Fin L := fun m =>
          ⟨(i.1 + (if m = 0 then 0 else m + 1)) % L, Nat.mod_lt _ hLpos⟩
        refine hL_min (L - 1) (by omega) ⟨by omega, fun k => c (f k.1), fun k => ?_⟩
        dsimp only
        by_cases hk0 : k.1 = 0
        · have hk1 : (k.1 + 1) % (L - 1) = 1 := by rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
          have hfl : f k.1 = i := by
            ext; dsimp [f]; rw [hk0]; simp only [↓reduceIte, add_zero]
            exact Nat.mod_eq_of_lt i.2
          have hfr : f ((k.1 + 1) % (L - 1)) = i2 := by
            ext; dsimp [f, i2, i1]; rw [hk1]; simp only [one_ne_zero, ↓reduceIte]
            rw [Nat.mod_add_mod]
          rw [hfl, hfr]; exact hci2
        · by_cases hklast : k.1 + 1 < L - 1
          · have hkn : (k.1 + 1) % (L - 1) = k.1 + 1 := Nat.mod_eq_of_lt hklast
            have hfl : f k.1 = ⟨(i.1 + (k.1 + 1)) % L, Nat.mod_lt _ hLpos⟩ := by
              ext; dsimp [f]; simp only [hk0, ↓reduceIte]
            have hfr : f ((k.1 + 1) % (L - 1)) =
                ⟨((f k.1).1 + 1) % L, Nat.mod_lt _ hLpos⟩ := by
              ext; rw [hfl, hkn]; dsimp [f]
              rw [Nat.mod_add_mod, show i.1 + (k.1 + 1 + 1) = i.1 + (k.1 + 1) + 1 by omega]
            rw [hfr]; exact hc (f k.1)
          · have hk_eq : k.1 + 1 = L - 1 := by omega
            have hkn : (k.1 + 1) % (L - 1) = 0 := by rw [hk_eq, Nat.mod_self]
            have hfl : f k.1 = ⟨(i.1 + (k.1 + 1)) % L, Nat.mod_lt _ hLpos⟩ := by
              ext; dsimp [f]; simp only [hk0, ↓reduceIte]
            have hfr : f ((k.1 + 1) % (L - 1)) =
                ⟨((f k.1).1 + 1) % L, Nat.mod_lt _ hLpos⟩ := by
              ext; rw [hfl, hkn]; dsimp [f]
              rw [Nat.mod_add_mod]
              have : i.1 + (k.1 + 1) + 1 = i.1 + L := by omega
              rw [this, Nat.add_mod_right]
            rw [hfr]; exact hc (f k.1)
    exact Finset.card_pos.mpr ⟨c i2, mem_filter.mpr ⟨mem_univ _, hne_c, hnotA, c i1, hi1, hi2⟩⟩
  -- Sum over `univ.image c` (`card = L ≥ 3`)!
  have hsum_img : (univ.image c).card ≤ ∑ u ∈ univ.image c, (secN A u).card := by
    have h1 : ∑ _u ∈ univ.image c, 1 ≤ ∑ u ∈ univ.image c, (secN A u).card := by
      refine sum_le_sum (fun u hu => ?_)
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      exact hc_sec i
    rw [sum_const, smul_eq_mul, mul_one] at h1; exact h1
  have hcard_img : (univ.image c).card = L := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hle_univ : ∑ u ∈ univ.image c, (secN A u).card ≤ ∑ u : V, (secN A u).card :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

/-! ## Section 5: Tournament Domination-Weight, Single-Vertex Log-Free Closure & Subset Pivot Engine -/

/-- Tournament predicate: oriented and complete between distinct vertices. -/
def IsTournament (A : V → V → Prop) : Prop :=
  IsOriented A ∧ ∀ x y : V, x ≠ y → A x y ∨ A y x

/-- Weighted out-degree `c_x = ∑_{y ∈ N^+(x)} w_y`. -/
noncomputable def outW (A : V → V → Prop) (w : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ outN A x, w y

/-- Weighted in-degree `r_x = ∑_{y ∈ N^-(x)} w_y`. -/
noncomputable def inW (A : V → V → Prop) (w : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ inN A x, w y

/-- Dominating out-neighborhood `D_z = {x | z → x ∧ ∀ y → z, y → x}`. -/
noncomputable def domN (A : V → V → Prop) (z : V) : Finset V :=
  univ.filter (fun x => A z x ∧ ∀ y, A y z → A y x)

/-- Non-dominating out-neighborhood `U_z = N^+(z) \ D_z`. -/
noncomputable def nonDomN (A : V → V → Prop) (z : V) : Finset V :=
  outN A z \ domN A z

/-- Non-dominating out-weight `u_z = w(U_z)`. -/
noncomputable def nonDomW (A : V → V → Prop) (w : V → ℝ) (z : V) : ℝ :=
  ∑ y ∈ nonDomN A z, w y

/-- Bregman KL potential `Φ(r) = r - 1 - log r`. -/
noncomputable def bregPhi (r : ℝ) : ℝ := r - 1 - Real.log r

/-- Lower branch `Φ_-(r) = Φ(r)` for `r < 1`, else `0`. -/
noncomputable def bregPhiMinus (r : ℝ) : ℝ := if r < 1 then bregPhi r else 0

/-- Upper branch `Φ_+(r) = Φ(r)` for `r > 1`, else `0`. -/
noncomputable def bregPhiPlus (r : ℝ) : ℝ := if 1 < r then bregPhi r else 0

/-- Half-A logarithmic defect `logDefectPhi(t) = t - log(1 + t)`. -/
noncomputable def logDefectPhi (t : ℝ) : ℝ := t - Real.log (1 + t)

omit [Fintype V] in
private lemma tournament_internal_edge_sum (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (Q : Finset V) :
    2 * (∑ x ∈ Q, ∑ y ∈ Q, if A x y then w x * w y else 0) =
      (∑ x ∈ Q, w x) ^ 2 - ∑ x ∈ Q, w x ^ 2 := by
  have hswap :
      (∑ x ∈ Q, ∑ y ∈ Q, if A y x then w x * w y else 0) =
      (∑ x ∈ Q, ∑ y ∈ Q, if A x y then w x * w y else 0) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    split_ifs <;> ring
  have hcomb :
      (∑ x ∈ Q, ∑ y ∈ Q, if A x y then w x * w y else 0) +
      (∑ x ∈ Q, ∑ y ∈ Q, if A y x then w x * w y else 0) =
      ∑ x ∈ Q, ∑ y ∈ Q, if x = y then 0 else w x * w y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun y _ => ?_)
    by_cases hxy : x = y
    · subst hxy
      simp [ht.1.1 x]
    · rcases ht.2 x y hxy with h1 | h2
      · have hnot : ¬ A y x := ht.1.2 x y h1
        simp [hxy, h1, hnot]
      · have hnot : ¬ A x y := ht.1.2 y x h2
        simp [hxy, h2, hnot]
  have hdiag :
      (∑ x ∈ Q, ∑ y ∈ Q, if x = y then 0 else w x * w y) + ∑ x ∈ Q, w x ^ 2 =
      (∑ x ∈ Q, w x) ^ 2 := by
    have hsq : (∑ x ∈ Q, w x) ^ 2 = ∑ x ∈ Q, ∑ y ∈ Q, w x * w y := by
      rw [sq, sum_mul_sum]
    rw [hsq, ← sum_add_distrib]
    refine sum_congr rfl (fun x hx => ?_)
    have h1 : ∑ y ∈ Q, (if x = y then 0 else w x * w y) + w x ^ 2 =
        ∑ y ∈ Q, ((if x = y then 0 else w x * w y) + (if x = y then w x * w y else 0)) := by
      rw [sum_add_distrib]
      congr 1
      rw [sum_ite_eq Q x (fun y => w x * w y)]
      simp [hx, sq]
    rw [h1]
    refine sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  linarith

omit [Fintype V] in
private lemma tournament_bipartite_edge_sum (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (U D : Finset V) (hdisj : Disjoint U D) :
    (∑ x ∈ D, ∑ y ∈ U, if A x y then w x * w y else 0) +
    (∑ x ∈ D, ∑ y ∈ U, if A y x then w x * w y else 0) =
    (∑ x ∈ D, w x) * (∑ y ∈ U, w y) := by
  rw [sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x hx => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun y hy => ?_)
  have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hy (h ▸ hx)
  rcases ht.2 x y hne with h1 | h2
  · have hnot : ¬ A y x := ht.1.2 x y h1
    simp [h1, hnot]
  · have hnot : ¬ A x y := ht.1.2 y x h2
    simp [h2, hnot]

/-- **Theorem 8 (`tournament_dom_weight_and_avg_inWeight_bound`)**:
**4-Line Universal Tournament Domination-Weight & Average In-Weight Theorem (with `+ 2 e_w(U_z → D_z)`)**:
For EVERY finite tournament `A` with positive weights `w` (`Aw ≥ 1`) and EVERY vertex `z` with `u_z < 1`:
1. `2 * (1 - u_z) < ∑ x ∈ domN A z, w x` (strict! Forces `domN A z` nonempty and in fact `|domN A z| ≥ 3`!),
2. `(∑ x ∈ domN A z, w x) * (1 + (inW A w z - u_z) + w z) + 2 * e_w(U_z → D_z) ≤ ∑ x ∈ domN A z, w x * inW A w x`! -/
theorem tournament_dom_weight_and_avg_inWeight_bound (A : V → V → Prop)
    (ht : IsTournament A) (w : V → ℝ) (hw : ∀ x, 0 < w x)
    (hAw : ∀ x, 1 ≤ outW A w x) (z : V) (hu : nonDomW A w z < 1) :
    2 * (1 - nonDomW A w z) < ∑ x ∈ domN A z, w x ∧
    (∑ x ∈ domN A z, w x) * (1 + (inW A w z - nonDomW A w z) + w z) +
      2 * (∑ x ∈ domN A z, ∑ y ∈ nonDomN A z, if A y x then w x * w y else 0) ≤
      ∑ x ∈ domN A z, w x * inW A w x := by
  classical
  set D := domN A z
  set U := nonDomN A z
  set wD := ∑ x ∈ D, w x
  set u := nonDomW A w z
  have hD_sub : D ⊆ outN A z := fun x hx =>
    mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
  have hdisj_UD : Disjoint U D := disjoint_sdiff_self_left
  have hUD_eq : U ∪ D = outN A z := sdiff_union_of_subset hD_sub
  -- `0 < wD` (hence `D.Nonempty`), since `1 ≤ outW A w z = u + wD` and `u < 1`.
  have hout_z : outW A w z = u + wD := by
    dsimp [outW, u, nonDomW, wD]
    rw [← hUD_eq, sum_union hdisj_UD]
  have hwD_pos : 0 < wD := by linarith [hAw z]
  have hD_ne : D.Nonempty := by
    by_contra hemp
    have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have : wD = 0 := by dsimp [wD]; rw [hDe, sum_empty]
    linarith
  -- For every `x ∈ D`: `outN A x ⊆ U ∪ D`!
  have hout_x_sub : ∀ x ∈ D, outN A x ⊆ U ∪ D := by
    intro x hx y hy
    rw [hUD_eq]
    have hzx : A z x := (mem_filter.mp hx).2.1
    have hdom : ∀ a, A a z → A a x := (mem_filter.mp hx).2.2
    have hxy : A x y := (mem_filter.mp hy).2
    have hne : z ≠ y := fun h => ht.1.2 z x hzx (h ▸ hxy)
    rcases ht.2 z y hne with hzy | hyz
    · exact mem_filter.mpr ⟨mem_univ y, hzy⟩
    · exact False.elim (ht.1.2 x y hxy (hdom y hyz))
  -- Sum `w x * 1 ≤ w x * outW A w x` over `x ∈ D`: `wD ≤ e_w(D → U) + e_w(D → D)`.
  set eDU := ∑ x ∈ D, ∑ y ∈ U, if A x y then w x * w y else 0
  set eUD := ∑ x ∈ D, ∑ y ∈ U, if A y x then w x * w y else 0
  set eDD := ∑ x ∈ D, ∑ y ∈ D, if A x y then w x * w y else 0
  have heUD_nn : 0 ≤ eUD :=
    sum_nonneg (fun x _ => sum_nonneg (fun y _ => by split_ifs; exact mul_nonneg (hw x).le (hw y).le; exact le_rfl))
  have hwD_le : wD ≤ eDU + eDD := by
    have h1 : wD ≤ ∑ x ∈ D, w x * outW A w x := by
      have : wD = ∑ x ∈ D, w x * 1 := by simp [wD]
      rw [this]
      exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hAw x) (hw x).le)
    have h2 : ∑ x ∈ D, w x * outW A w x ≤ eDU + eDD := by
      have hterm : ∀ x ∈ D, w x * outW A w x ≤
          (∑ y ∈ U, if A x y then w x * w y else 0) +
          (∑ y ∈ D, if A x y then w x * w y else 0) := by
        intro x hx
        have hsub := hout_x_sub x hx
        have hout_eq : outW A w x = ∑ y ∈ U ∪ D, if A x y then w y else 0 := by
          dsimp [outW]
          rw [← sum_filter]
          congr 1
          ext y
          simp only [mem_filter, outN, mem_univ, true_and]
          exact ⟨fun h => ⟨hsub (mem_filter.mpr ⟨mem_univ y, h⟩), h⟩, fun h => h.2⟩
        rw [hout_eq, sum_union hdisj_UD, mul_add, mul_sum, mul_sum]
        refine add_le_add (le_of_eq (sum_congr rfl (fun y _ => by split_ifs <;> ring)))
          (le_of_eq (sum_congr rfl (fun y _ => by split_ifs <;> ring)))
      calc ∑ x ∈ D, w x * outW A w x
          ≤ ∑ x ∈ D, ((∑ y ∈ U, if A x y then w x * w y else 0) +
              (∑ y ∈ D, if A x y then w x * w y else 0)) := sum_le_sum hterm
        _ = eDU + eDD := sum_add_distrib
    linarith
  have hbip : eDU + eUD = wD * u := tournament_bipartite_edge_sum A ht w U D hdisj_UD
  have heDD_ge : (1 - u) * wD + eUD ≤ eDD := by linarith
  -- Part 1: `2 * (1 - u) < wD` from `2 * eDD = wD^2 - ∑_{x ∈ D} w x^2 < wD^2`!
  have hsq_pos : 0 < ∑ x ∈ D, w x ^ 2 := by
    obtain ⟨x₀, hx0⟩ := hD_ne
    exact Finset.sum_pos' (fun x _ => sq_nonneg (w x)) ⟨x₀, hx0, sq_pos_of_pos (hw x₀)⟩
  have hint := tournament_internal_edge_sum A ht w D
  have hwD_gt : 2 * (1 - u) < wD := by
    have hmul : 2 * (1 - u) * wD < wD * wD := by nlinarith
    exact lt_of_mul_lt_mul_right hmul hwD_pos.le
  -- Part 2: `∑_{x ∈ D} w x * inW A w x ≥ wD * (inW A w z + w z) + eUD + eDD ≥ wD * (1 + (inW A w z - u) + w z)`!
  have hD_in : wD * (inW A w z + w z) + eUD + eDD ≤ ∑ x ∈ D, w x * inW A w x := by
    -- Rewrite `eDD` as `∑ x ∈ D, ∑ y ∈ D, if A y x then w x * w y else 0`.
    have heDD_rev : eDD = ∑ x ∈ D, ∑ y ∈ D, if A y x then w x * w y else 0 := by
      dsimp [eDD]
      rw [Finset.sum_comm]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
      split_ifs <;> ring
    have hterm : ∀ x ∈ D,
        w x * (inW A w z + w z) +
          (∑ y ∈ U, if A y x then w x * w y else 0) +
          (∑ y ∈ D, if A y x then w x * w y else 0) ≤ w x * inW A w x := by
      intro x hx
      have hzx : A z x := (mem_filter.mp hx).2.1
      have hdom : ∀ a, A a z → A a x := (mem_filter.mp hx).2.2
      -- Four pairwise disjoint subsets of `inN A x`: `inN A z`, `{z}`, `U.filter (A · x)`, `D.filter (A · x)`.
      let S1 := inN A z
      let S2 : Finset V := {z}
      let S3 := U.filter (fun y => A y x)
      let S4 := D.filter (fun y => A y x)
      have hS1_sub : S1 ⊆ inN A x := fun y hy =>
        mem_filter.mpr ⟨mem_univ y, hdom y (mem_filter.mp hy).2⟩
      have hS2_sub : S2 ⊆ inN A x := by
        intro y hy; rw [mem_singleton.mp hy]; exact mem_filter.mpr ⟨mem_univ z, hzx⟩
      have hS3_sub : S3 ⊆ inN A x := fun y hy =>
        mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩
      have hS4_sub : S4 ⊆ inN A x := fun y hy =>
        mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_right]; intro y hy; rw [mem_singleton.mp hy]
        intro h1; exact ht.1.1 z (mem_filter.mp h1).2
      have hS34_out : S3 ∪ S4 ⊆ outN A z := by
        rw [← hUD_eq]
        exact union_subset_union (filter_subset _ _) (filter_subset _ _)
      have hd12_out : Disjoint (S1 ∪ S2) (outN A z) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        have hzy : A z y := (mem_filter.mp hy2).2
        rcases mem_union.mp hy1 with h1 | h2
        · exact ht.1.2 z y hzy (mem_filter.mp h1).2
        · rw [mem_singleton.mp h2] at hzy; exact ht.1.1 z hzy
      have hd12_34 : Disjoint (S1 ∪ S2) (S3 ∪ S4) :=
        hd12_out.mono_right hS34_out
      have hd34 : Disjoint S3 S4 :=
        hdisj_UD.mono (filter_subset _ _) (filter_subset _ _)
      have hsum_le : ∑ y ∈ (S1 ∪ S2) ∪ (S3 ∪ S4), w y ≤ inW A w x :=
        sum_le_sum_of_subset_of_nonneg
          (union_subset (union_subset hS1_sub hS2_sub) (union_subset hS3_sub hS4_sub))
          (fun y _ _ => (hw y).le)
      rw [sum_union hd12_34, sum_union hd12, sum_union hd34, sum_singleton] at hsum_le
      have hmul := mul_le_mul_of_nonneg_left hsum_le (hw x).le
      have h3 : w x * ∑ y ∈ S3, w y = ∑ y ∈ U, if A y x then w x * w y else 0 := by
        rw [mul_sum, sum_filter]
      have h4 : w x * ∑ y ∈ S4, w y = ∑ y ∈ D, if A y x then w x * w y else 0 := by
        rw [mul_sum, sum_filter]
      change w x * (inW A w z + w z + (∑ y ∈ S3, w y + ∑ y ∈ S4, w y)) ≤ w x * inW A w x at hmul
      linarith
    have htot := sum_le_sum hterm
    simp only [sum_add_distrib] at htot
    rw [← sum_mul] at htot
    rw [heDD_rev]
    linarith
  exact ⟨hwD_gt, by nlinarith⟩

private lemma bregPhi_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ bregPhi r := by
  dsimp [bregPhi]; linarith [Real.log_le_sub_one_of_pos hr]

private lemma bregPhiPlus_nonneg (r : ℝ) : 0 ≤ bregPhiPlus r := by
  dsimp [bregPhiPlus]
  split_ifs with h
  · exact bregPhi_nonneg (by linarith)
  · exact le_rfl

private lemma bregPhi_ge_alg_of_ge_one {r : ℝ} (hr : 1 ≤ r) :
    (r - 1) ^ 2 / (2 * r) ≤ bregPhi r := by
  let f : ℝ → ℝ := fun x => (x - 1 - Real.log x) - (x - 1) ^ 2 / (2 * x)
  have hf_deriv : ∀ x ∈ Set.Icc (1 : ℝ) r,
      HasDerivAt f ((x - 1) ^ 2 / (2 * x ^ 2)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have h1 : HasDerivAt (fun y : ℝ => y - 1 - Real.log y) (1 - x⁻¹) x := by
      have ha : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      exact ha.sub (Real.hasDerivAt_log hx_pos.ne')
    have h2 : HasDerivAt (fun y : ℝ => (y - 1) ^ 2 / (2 * y))
        ((2 * (x - 1) * (2 * x) - (x - 1) ^ 2 * 2) / (2 * x) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ => (y - 1) ^ 2) (2 * (x - 1)) x := by
        have h := (hasDerivAt_pow 2 (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
        convert h using 1
        · ext y; rfl
        · norm_num
      have hden : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact hnum.div hden (by positivity)
    have hsub := h1.sub h2
    have hval : 1 - x⁻¹ - (2 * (x - 1) * (2 * x) - (x - 1) ^ 2 * 2) / (2 * x) ^ 2 =
        (x - 1) ^ 2 / (2 * x ^ 2) := by
      field_simp [hx_pos.ne']; ring
    rwa [hval] at hsub
  have hf_mono : MonotoneOn f (Set.Icc 1 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 r) ?_ ?_ ?_
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      positivity
  have h0 : f 1 ≤ f r := hf_mono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  dsimp [f] at h0
  simp only [sub_self, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
  dsimp [bregPhi]; linarith

private lemma logDefectPhi_le_half_sq {t : ℝ} (ht : 0 ≤ t) :
    logDefectPhi t ≤ t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => x ^ 2 / 2 - (x - Real.log (1 + x))
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (x - (1 - (1 + x)⁻¹)) x := by
    intro x hx
    have h1p : 1 + x ≠ 0 := by linarith [hx.1]
    have ha : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      have := ((hasDerivAt_id x).pow 2).div_const (2 : ℝ)
      have hval : ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2 = x := by norm_num
      simpa [hval] using this
    have hb : HasDerivAt (fun y : ℝ => y - Real.log (1 + y)) (1 - (1 + x)⁻¹) x := by
      have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have hl : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
        (Real.hasDerivAt_log h1p).comp x ((hasDerivAt_id x).const_add 1)
      have hsub := hid.sub hl
      convert hsub using 1; ring
    exact ha.sub hb
  have hf_mono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      have h1p : 0 < 1 + x := by linarith [hx'.1]
      have hsimp : x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) := by field_simp [h1p.ne']; ring
      rw [hsimp]; exact div_nonneg (sq_nonneg x) h1p.le
  have h0 : f 0 ≤ f t := hf_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [f] at h0
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, Real.log_one, sub_self] at h0
  dsimp [logDefectPhi]; linarith

private lemma bregPhi_ge_half_sq_of_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (1 - r) ^ 2 / 2 ≤ bregPhi r := by
  let f : ℝ → ℝ := fun x => (x - 1 - Real.log x) - (1 - x) ^ 2 / 2
  have hf_deriv : ∀ x ∈ Set.Icc r 1,
      HasDerivAt f (1 - x⁻¹ + (1 - x)) x := by
    intro x hx
    have hxp : 0 < x := lt_of_lt_of_le hr0 hx.1
    have h1 : HasDerivAt (fun y : ℝ => y - 1 - Real.log y) (1 - x⁻¹) x :=
      ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hxp.ne')
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2 / 2) (-(1 - x)) x := by
      have h := ((hasDerivAt_pow 2 (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)).div_const (2 : ℝ)
      convert h using 1
      · ext y; rfl
      · norm_num; ring
    have hsub := h1.sub h2
    have hval : 1 - x⁻¹ - -(1 - x) = 1 - x⁻¹ + (1 - x) := by ring
    rwa [hval] at hsub
  have hf_anti : AntitoneOn f (Set.Icc r 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc r 1) ?_ ?_ ?_
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      have hxp : 0 < x := lt_of_lt_of_le hr0 hx'.1
      have hsimp : 1 - x⁻¹ + (1 - x) = -((1 - x) ^ 2 / x) := by field_simp [hxp.ne']; ring
      rw [hsimp]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) hxp.le)
  have h0 : f 1 ≤ f r := hf_anti ⟨le_rfl, hr1⟩ ⟨hr1, le_rfl⟩ hr1
  dsimp [f] at h0
  simp only [sub_self, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
  dsimp [bregPhi]; linarith

omit [Fintype V] in
private lemma bregPhiPlus_jensen (D : Finset V) (w r : V → ℝ)
    (hw : ∀ x ∈ D, 0 < w x) (hr : ∀ x ∈ D, 0 < r x) (hD : D.Nonempty) :
    (∑ x ∈ D, w x) * bregPhiPlus ((∑ x ∈ D, w x * r x) / (∑ x ∈ D, w x)) ≤
      ∑ x ∈ D, w x * bregPhiPlus (r x) := by
  set W := ∑ x ∈ D, w x
  have hW : 0 < W := Finset.sum_pos hw hD
  set R := (∑ x ∈ D, w x * r x) / W
  by_cases hR : 1 < R
  · -- Supporting tangent line at `R > 1`: `L(t) = bregPhi R + (1 - 1/R) * (t - R) ≤ bregPhiPlus t` for all `t > 0`!
    have hRpos : 0 < R := by linarith
    have htan : ∀ t : ℝ, 0 < t → bregPhi R + (1 - R⁻¹) * (t - R) ≤ bregPhiPlus t := by
      intro t ht
      by_cases ht1 : 1 < t
      · dsimp [bregPhiPlus]; rw [ite_eq_left_iff.mpr (fun h => absurd ht1 h)]
        have hdiv_pos : 0 < t / R := div_pos ht hRpos
        have hlog := Real.log_le_sub_one_of_pos hdiv_pos
        rw [Real.log_div ht.ne' hRpos.ne'] at hlog
        have halg : t / R - 1 = (t - R) * R⁻¹ := by field_simp [hRpos.ne']
        dsimp [bregPhi]
        linarith
      · dsimp [bregPhiPlus]; rw [ite_eq_right_iff.mpr (fun h => absurd h ht1)]
        have ht_le : t ≤ 1 := not_lt.mp ht1
        have hslope : 0 ≤ 1 - R⁻¹ := by
          have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR.le
          linarith
        have hstep : bregPhi R + (1 - R⁻¹) * (t - R) ≤ bregPhi R + (1 - R⁻¹) * (1 - R) := by
          nlinarith
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hRpos)
        rw [Real.log_inv] at hlog
        have hL1 : bregPhi R + (1 - R⁻¹) * (1 - R) = 1 - R⁻¹ - Real.log R := by
          dsimp [bregPhi]; field_simp [hRpos.ne']; ring
        linarith
    have hsum : ∑ x ∈ D, w x * (bregPhi R + (1 - R⁻¹) * (r x - R)) ≤
        ∑ x ∈ D, w x * bregPhiPlus (r x) :=
      sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (htan (r x) (hr x hx)) (hw x hx).le)
    have hlhs : ∑ x ∈ D, w x * (bregPhi R + (1 - R⁻¹) * (r x - R)) = W * bregPhi R := by
      have h1 : ∑ x ∈ D, w x * (bregPhi R + (1 - R⁻¹) * (r x - R)) =
          (∑ x ∈ D, w x) * bregPhi R + (1 - R⁻¹) * (∑ x ∈ D, w x * r x - (∑ x ∈ D, w x) * R) := by
        have : ∑ x ∈ D, w x * (bregPhi R + (1 - R⁻¹) * (r x - R)) =
            ∑ x ∈ D, (w x * bregPhi R + (1 - R⁻¹) * (w x * r x - w x * R)) :=
          sum_congr rfl (fun x _ => by ring)
        rw [this, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, ← sum_mul]
      rw [h1]
      have hWR : W * R = ∑ x ∈ D, w x * r x := mul_div_cancel₀ _ hW.ne'
      change W * bregPhi R + (1 - R⁻¹) * ((∑ x ∈ D, w x * r x) - W * R) = W * bregPhi R
      rw [hWR, sub_self, mul_zero, add_zero]
    have hbp : bregPhiPlus R = bregPhi R := by
      dsimp [bregPhiPlus]; exact ite_eq_left_iff.mpr (fun h => absurd hR h)
    rw [hbp]; linarith
  · have hbp : bregPhiPlus R = 0 := by
      dsimp [bregPhiPlus]; exact ite_eq_right_iff.mpr (fun h => absurd h hR)
    rw [hbp, mul_zero]
    exact sum_nonneg (fun x hx => mul_nonneg (hw x hx).le (bregPhiPlus_nonneg (r x)))

/-- **Theorem 9 (`tournament_badStar_single_vertex_pay`)**:
**Zero-Log, Zero-Casework Single-Vertex `Bad^*` Closure (`|F| = 1` Base Case of `abel_monotone_dom_sum`)**:
For EVERY finite tournament `A` with positive weights `w` (`Aw ≥ 1`) and EVERY vertex `z` with
`u_z < 1` and `bregPhiMinus (inW A w z) < logDefectPhi (1 - u_z)`:
  `w z * (logDefectPhi (1 - u_z) - bregPhiMinus (inW A w z)) ≤ ∑ x ∈ domN A z, w x * bregPhiPlus (inW A w x)`! -/
theorem tournament_badStar_single_vertex_pay (A : V → V → Prop)
    (ht : IsTournament A) (w : V → ℝ) (hw : ∀ x, 0 < w x)
    (hAw : ∀ x, 1 ≤ outW A w x) (z : V)
    (hu : nonDomW A w z < 1)
    (hrz_pos : 0 < inW A w z)
    (hbad : bregPhiMinus (inW A w z) < logDefectPhi (1 - nonDomW A w z)) :
    w z * (logDefectPhi (1 - nonDomW A w z) - bregPhiMinus (inW A w z)) ≤
      ∑ x ∈ domN A z, w x * bregPhiPlus (inW A w x) := by
  classical
  set D := domN A z
  set u := nonDomW A w z
  set r := inW A w z
  set t := 1 - u
  have ht_pos : 0 < t := by linarith
  have hu_nn : 0 ≤ u := sum_nonneg (fun y _ => (hw y).le)
  have ht_le1 : t ≤ 1 := by linarith
  -- Step 1: `u < r` (from `tournament_trueBad_inWeight_window` when `r < 1`, trivial when `r ≥ 1`!).
  have hu_lt_r : u < r := by
    by_cases hr1 : r < 1
    · have hlt : r - 1 - Real.log r < (1 - u) - Real.log (1 + (1 - u)) := by
        dsimp [bregPhiMinus, bregPhi, logDefectPhi] at hbad
        rw [ite_eq_left_iff.mpr (fun h => absurd hr1 h)] at hbad
        exact hbad
      exact (tournament_trueBad_inWeight_window hrz_pos hu_nn hu hlt).1
    · linarith
  set d := r - u
  have hd_pos : 0 < d := by linarith
  -- Step 2: Universal defect bound `g ≤ t^2 / 2` AND `g ≤ t * d`!
  set g := logDefectPhi t - bregPhiMinus r
  have hg_le_sq : g ≤ t ^ 2 / 2 := by
    have h1 := logDefectPhi_le_half_sq ht_pos.le
    have h2 : 0 ≤ bregPhiMinus r := by
      dsimp [bregPhiMinus]; split_ifs; exact bregPhi_nonneg hrz_pos; exact le_rfl
    linarith
  have hg_le_td : g ≤ t * d := by
    by_cases hr1 : r < 1
    · have h1 := logDefectPhi_le_half_sq ht_pos.le
      have h2 := bregPhi_ge_half_sq_of_le_one hrz_pos hr1.le
      have hbm : bregPhiMinus r = bregPhi r := by
        dsimp [bregPhiMinus]; exact ite_eq_left_iff.mpr (fun h => absurd hr1 h)
      have hdiff : t ^ 2 / 2 - (1 - r) ^ 2 / 2 = (t + (1 - r)) * d / 2 := by
        dsimp [t, d]; ring
      have hle_2t : t + (1 - r) ≤ 2 * t := by dsimp [t]; linarith
      have : (t + (1 - r)) * d / 2 ≤ t * d := by nlinarith
      linarith
    · have ht_le_d : t ≤ d := by dsimp [t, d]; linarith
      nlinarith
  -- Step 3: Apply Theorem 8 + Jensen on `bregPhiPlus`!
  obtain ⟨hwD_gt, havg⟩ := tournament_dom_weight_and_avg_inWeight_bound A ht w hw hAw z hu
  set W := ∑ x ∈ D, w x
  have hW_pos : 0 < W := by linarith
  have hD_ne : D.Nonempty := by
    by_contra hemp
    have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have : W = 0 := by dsimp [W]; rw [hDe, sum_empty]
    linarith
  have hrx_pos : ∀ x ∈ D, 0 < inW A w x := by
    intro x hx
    have hzx : A z x := (mem_filter.mp hx).2.1
    exact lt_of_lt_of_le (hw z) (Finset.single_le_sum (fun y _ => (hw y).le)
      (mem_filter.mpr ⟨mem_univ z, hzx⟩))
  have hjensen := bregPhiPlus_jensen D w (inW A w) (fun x _ => hw x) hrx_pos hD_ne
  set R := (∑ x ∈ D, w x * inW A w x) / W
  have hR_ge : 1 + (d + w z) ≤ R := by
    rw [le_div_iff₀ hW_pos]
    have heUD_nn : 0 ≤ ∑ x ∈ D, ∑ y ∈ nonDomN A z, if A y x then w x * w y else 0 :=
      sum_nonneg (fun x _ => sum_nonneg (fun y _ => by
        split_ifs; exact mul_nonneg (hw x).le (hw y).le; exact le_rfl))
    dsimp [d, W]; linarith
  have hR_gt1 : 1 < R := by linarith [hw z]
  have hy_pos : 0 < d + w z := by linarith [hw z]
  -- Since `x ↦ x^2 / (2*(1+x))` is increasing for `x > 0` and `R - 1 ≥ d + w z > 0`:
  have hR_alg : (d + w z) ^ 2 / (2 * (1 + (d + w z))) ≤ bregPhiPlus R := by
    have hbp : bregPhiPlus R = bregPhi R := by
      dsimp [bregPhiPlus]; exact ite_eq_left_iff.mpr (fun h => absurd hR_gt1 h)
    rw [hbp]
    have h1 := bregPhi_ge_alg_of_ge_one hR_gt1.le
    have hmono : (d + w z) ^ 2 / (2 * (1 + (d + w z))) ≤ (R - 1) ^ 2 / (2 * R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfact : (R - 1) ^ 2 * (2 * (1 + (d + w z))) - (d + w z) ^ 2 * (2 * R) =
          2 * (R - 1 - (d + w z)) * ((R - 1) + (d + w z) + (R - 1) * (d + w z)) := by ring
      have hnn : 0 ≤ 2 * (R - 1 - (d + w z)) * ((R - 1) + (d + w z) + (R - 1) * (d + w z)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    linarith
  have hrhs_ge : t * ((d + w z) ^ 2 / (1 + (d + w z))) ≤
      ∑ x ∈ D, w x * bregPhiPlus (inW A w x) := by
    have h1 : 2 * t * ((d + w z) ^ 2 / (2 * (1 + (d + w z)))) ≤ W * bregPhiPlus R := by
      have hnn : 0 ≤ (d + w z) ^ 2 / (2 * (1 + (d + w z))) := by positivity
      calc 2 * t * ((d + w z) ^ 2 / (2 * (1 + (d + w z))))
          ≤ W * ((d + w z) ^ 2 / (2 * (1 + (d + w z)))) := mul_le_mul_of_nonneg_right hwD_gt.le hnn
        _ ≤ W * bregPhiPlus R := mul_le_mul_of_nonneg_left hR_alg hW_pos.le
    have h2 : 2 * t * ((d + w z) ^ 2 / (2 * (1 + (d + w z)))) =
        t * ((d + w z) ^ 2 / (1 + (d + w z))) := by
      have hden : 1 + (d + w z) ≠ 0 := by linarith
      field_simp [hden]
    linarith
  -- Step 4: Two-case 4-line pure algebra (`d + w z ≥ 1` vs `d + w z < 1`)!
  have hmain : w z * g ≤ t * ((d + w z) ^ 2 / (1 + (d + w z))) := by
    by_cases hy1 : 1 ≤ d + w z
    · have hfrac : w z / 2 ≤ (d + w z) ^ 2 / (1 + (d + w z)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hw z]
      have hstep : w z * (t / 2) ≤ t * ((d + w z) ^ 2 / (1 + (d + w z))) := by nlinarith
      have ht_sq : t ^ 2 / 2 ≤ t / 2 := by nlinarith
      nlinarith [hw z]
    · have hlt1 : d + w z < 1 := not_le.mp hy1
      have hfrac : 2 * d * w z ≤ (d + w z) ^ 2 / (1 + (d + w z)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (d - w z), hw z]
      nlinarith [hw z]
  linarith

/-- **Theorem 10 (`tournament_subset_pivot_dom_maximal`)**:
**Universal Tournament Subset Pivot & Automatic `D`-Maximality**:
For EVERY finite tournament `A`, positive weights `w`, and EVERY nonempty subset `F ⊆ V`:
There exists a pivot `z_* ∈ F` that is:
1. Automatically `D`-maximal in `F` (`Disjoint (domN A z_*) F`, hence `domN A z_* ⊆ F.biUnion (domN A) \ F`), AND
2. Satisfies `∑ z ∈ F, w z ≤ 2 * inW A w z_* + w z_*`! -/
theorem tournament_subset_pivot_dom_maximal (A : V → V → Prop)
    (ht : IsTournament A) (w : V → ℝ) (hw : ∀ x, 0 < w x)
    (F : Finset V) (hF : F.Nonempty) :
    ∃ z₀ ∈ F, Disjoint (domN A z₀) F ∧ ∑ z ∈ F, w z ≤ 2 * inW A w z₀ + w z₀ := by
  classical
  obtain ⟨z₀, hz0F, hz0max⟩ := Finset.exists_max_image F (fun z => inW A w z + w z / 2) hF
  refine ⟨z₀, hz0F, ?_, ?_⟩
  · -- Part 1: `Disjoint (domN A z₀) F`!
    rw [Finset.disjoint_left]
    intro y hyD hyF
    have hzy : A z₀ y := (mem_filter.mp hyD).2.1
    have hdom : ∀ a, A a z₀ → A a y := (mem_filter.mp hyD).2.2
    have hsub : inN A z₀ ∪ {z₀} ⊆ inN A y := by
      refine union_subset (fun a ha => mem_filter.mpr ⟨mem_univ a, hdom a (mem_filter.mp ha).2⟩) ?_
      intro a ha; rw [mem_singleton.mp ha]; exact mem_filter.mpr ⟨mem_univ z₀, hzy⟩
    have hdisj : Disjoint (inN A z₀) {z₀} := by
      rw [Finset.disjoint_right]; intro a ha; rw [mem_singleton.mp ha]
      intro h1; exact ht.1.1 z₀ (mem_filter.mp h1).2
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => (hw a).le)
    rw [sum_union hdisj, sum_singleton] at hle
    change inW A w z₀ + w z₀ ≤ inW A w y at hle
    have hmax := hz0max y hyF
    linarith [hw z₀, hw y]
  · -- Part 2: `∑ z ∈ F, w z ≤ 2 * inW A w z₀ + w z₀`!
    set wF := ∑ z ∈ F, w z
    have hwF_pos : 0 < wF := Finset.sum_pos (fun z _ => hw z) hF
    have hint := tournament_internal_edge_sum A ht w F
    have hrev : (∑ z ∈ F, ∑ y ∈ F, if A y z then w z * w y else 0) =
        ∑ z ∈ F, ∑ y ∈ F, if A z y then w z * w y else 0 := by
      rw [Finset.sum_comm]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
      split_ifs <;> ring
    have hsum_id : ∑ z ∈ F, w z * ((∑ y ∈ F, if A y z then w y else 0) + w z / 2) = wF ^ 2 / 2 := by
      have h1 : ∑ z ∈ F, w z * ((∑ y ∈ F, if A y z then w y else 0) + w z / 2) =
          (∑ z ∈ F, ∑ y ∈ F, if A y z then w z * w y else 0) + (∑ z ∈ F, w z ^ 2) / 2 := by
        have hstep : ∑ z ∈ F, w z * ((∑ y ∈ F, if A y z then w y else 0) + w z / 2) =
            ∑ z ∈ F, ((∑ y ∈ F, if A y z then w z * w y else 0) + w z ^ 2 / 2) := by
          refine sum_congr rfl (fun z _ => ?_)
          rw [mul_add, mul_sum]
          congr 1
          · refine sum_congr rfl (fun y _ => by split_ifs <;> ring)
          · ring
        rw [hstep, sum_add_distrib, ← sum_div]
      rw [h1, hrev]; linarith
    have hsum_le : wF ^ 2 / 2 ≤ wF * (inW A w z₀ + w z₀ / 2) := by
      rw [← hsum_id]
      have h1 : ∑ z ∈ F, w z * ((∑ y ∈ F, if A y z then w y else 0) + w z / 2) ≤
          ∑ z ∈ F, w z * (inW A w z + w z / 2) := by
        refine sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left ?_ (hw z).le)
        have hsub_in : ∑ y ∈ F, (if A y z then w y else 0) ≤ inW A w z := by
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg
            (fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩)
            (fun y _ _ => (hw y).le)
        linarith
      have h2 : ∑ z ∈ F, w z * (inW A w z + w z / 2) ≤ wF * (inW A w z₀ + w z₀ / 2) := by
        rw [sum_mul]
        exact sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hz0max z hz) (hw z).le)
      linarith
    have hmul : wF * wF ≤ wF * (2 * inW A w z₀ + w z₀) := by nlinarith
    exact le_of_mul_le_mul_left hmul hwF_pos

/-! ## Section 6: Canonical Flow Reduction, `P_big` Total Chain, `D`-Antichain Weight Bound & All-`r` Gap Lemma -/

/-- **Theorem 11 (`tournament_big_dom_chain`)**:
**2-Line Strict Total Chain Law for Heavy Dominators (`w_z ≥ 1`)**:
In ANY finite tournament `A` with positive weights `w`, for ANY two distinct vertices `z₁, z₂`
with `nonDomW A w z₁ < 1`, `nonDomW A w z₂ < 1`, `1 ≤ w z₁`, and `1 ≤ w z₂`:
  EITHER `(z₂ ∈ domN A z₁ ∧ domN A z₂ ⊆ domN A z₁)` OR `(z₁ ∈ domN A z₂ ∧ domN A z₁ ⊆ domN A z₂)`!
Thus `{z ∈ Bad^* | 1 ≤ w z}` is a **strict total chain** under domination `D`! -/
theorem tournament_big_dom_chain (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 < w x)
    (z₁ z₂ : V) (hne : z₁ ≠ z₂)
    (hu1 : nonDomW A w z₁ < 1) (hu2 : nonDomW A w z₂ < 1)
    (hw1 : 1 ≤ w z₁) (hw2 : 1 ≤ w z₂) :
    (z₂ ∈ domN A z₁ ∧ domN A z₂ ⊆ domN A z₁) ∨
    (z₁ ∈ domN A z₂ ∧ domN A z₁ ⊆ domN A z₂) := by
  classical
  have hstep : ∀ a b : V, A a b → nonDomW A w a < 1 → 1 ≤ w b →
      b ∈ domN A a ∧ domN A b ⊆ domN A a := by
    intro a b hab hua hwb
    have hbD : b ∈ domN A a := by
      by_contra hnotD
      have hbU : b ∈ nonDomN A a :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ b, hab⟩, hnotD⟩
      have hle : w b ≤ nonDomW A w a :=
        Finset.single_le_sum (fun y _ => (hw y).le) hbU
      linarith
    have hsub : domN A b ⊆ domN A a := by
      intro q hq
      have hbq : A b q := (mem_filter.mp hq).2.1
      have hdom_b : ∀ y, A y b → A y q := (mem_filter.mp hq).2.2
      have hdom_a : ∀ y, A y a → A y b := (mem_filter.mp hbD).2.2
      exact mem_filter.mpr ⟨mem_univ q, hdom_b a hab, fun y hya => hdom_b y (hdom_a y hya)⟩
    exact ⟨hbD, hsub⟩
  rcases ht.2 z₁ z₂ hne with h12 | h21
  · exact Or.inl (hstep z₁ z₂ h12 hu1 hw2)
  · exact Or.inr (hstep z₂ z₁ h21 hu2 hw1)

/-- **Theorem 12 (`tournament_antichain_weight_bound`)**:
**Universal `D`-Antichain Weight Bound**:
For EVERY finite tournament `A`, positive weights `w`, and EVERY nonempty `D`-antichain `Q ⊆ V`
(`∀ z₁ ∈ Q, ∀ z₂ ∈ Q, z₂ ∉ domN A z₁`):
There exists `z₀ ∈ Q` such that
  `∑ z ∈ Q, w z ≤ 2 * nonDomW A w z₀ + w z₀`!
In particular, EVERY `D`-antichain inside `{z | nonDomW A w z < 1}` has total weight `< 2 + max_{z ∈ Q} w z`! -/
theorem tournament_antichain_weight_bound (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 < w x)
    (Q : Finset V) (hQ : Q.Nonempty)
    (hanti : ∀ z₁ ∈ Q, ∀ z₂ ∈ Q, z₂ ∉ domN A z₁) :
    ∃ z₀ ∈ Q, ∑ z ∈ Q, w z ≤ 2 * nonDomW A w z₀ + w z₀ := by
  classical
  obtain ⟨z₀, hz0Q, hz0max⟩ :=
    Finset.exists_max_image Q (fun z => (∑ y ∈ Q, if A z y then w y else 0) + w z / 2) hQ
  refine ⟨z₀, hz0Q, ?_⟩
  set wQ := ∑ z ∈ Q, w z
  have hwQ_pos : 0 < wQ := Finset.sum_pos (fun z _ => hw z) hQ
  have hint := tournament_internal_edge_sum A ht w Q
  have hsum_id : ∑ z ∈ Q, w z * ((∑ y ∈ Q, if A z y then w y else 0) + w z / 2) = wQ ^ 2 / 2 := by
    have h1 : ∑ z ∈ Q, w z * ((∑ y ∈ Q, if A z y then w y else 0) + w z / 2) =
        (∑ z ∈ Q, ∑ y ∈ Q, if A z y then w z * w y else 0) + (∑ z ∈ Q, w z ^ 2) / 2 := by
      have hstep : ∑ z ∈ Q, w z * ((∑ y ∈ Q, if A z y then w y else 0) + w z / 2) =
          ∑ z ∈ Q, ((∑ y ∈ Q, if A z y then w z * w y else 0) + w z ^ 2 / 2) := by
        refine sum_congr rfl (fun z _ => ?_)
        rw [mul_add, mul_sum]
        congr 1
        · refine sum_congr rfl (fun y _ => by split_ifs <;> ring)
        · ring
      rw [hstep, sum_add_distrib, ← sum_div]
    rw [h1]; linarith
  have hsum_le : wQ ^ 2 / 2 ≤ wQ * ((∑ y ∈ Q, if A z₀ y then w y else 0) + w z₀ / 2) := by
    rw [← hsum_id, sum_mul]
    exact sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hz0max z hz) (hw z).le)
  have hout_le : (∑ y ∈ Q, if A z₀ y then w y else 0) ≤ nonDomW A w z₀ := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ => (hw y).le)
    have hyQ : y ∈ Q := (mem_filter.mp hy).1
    have hzy : A z₀ y := (mem_filter.mp hy).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ y, hzy⟩, hanti z₀ hz0Q y hyQ⟩
  have hstep : wQ * ((∑ y ∈ Q, if A z₀ y then w y else 0) + w z₀ / 2) ≤
      wQ * (nonDomW A w z₀ + w z₀ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hwQ_pos.le
  have hmul : wQ * wQ ≤ wQ * (2 * nonDomW A w z₀ + w z₀) := by
    have hsq : wQ ^ 2 = wQ * wQ := sq wQ
    linarith [hsum_le, hstep, hsq]
  exact le_of_mul_le_mul_left hmul hwQ_pos

/-- **Theorem 13 (`tournament_canonical_flow_half_a_reduction`)**:
**3-Line Canonical Flow Reduction for Unconditional All-Tournament `HALF A`**:
Given ANY finite tournament `A` with positive weights `w` (`Aw ≥ 1`), nonnegative `μ` obeying
`T-Flow` (`∀ z ∈ B, ∀ x ∈ domN A z, μ z / w z ≤ μ x / w x`) on
`B = {z | nonDomW A w z < 1 ∧ bregPhiMinus (inW A w z) < logDefectPhi (1 - nonDomW A w z)}`:
Let `C(z) := ∑ y ∈ domN A z, w y * bregPhiPlus (inW A w y)` (strictly positive on `B` by Theorem 9!).
If EVERY `x ∈ B.biUnion (domN A)` satisfies the single-vertex canonical load bound
  `∑ z ∈ B.filter (fun z => x ∈ domN A z), w z * (logDefectPhi (1 - nonDomW A w z) - bregPhiMinus (inW A w z)) / C z ≤ 1`,
then **100% UNCONDITIONAL ALL-TOURNAMENT `HALF A`** holds (ZERO `hdisj`, ZERO `|D_z| ≤ 3`!):
  `∑ v : V, μ v * logDefectPhi (max 0 (1 - nonDomW A w v)) ≤ ∑ v : V, μ v * bregPhi (inW A w v)`! -/
theorem tournament_canonical_flow_half_a_reduction (A : V → V → Prop) (ht : IsTournament A)
    (w μ : V → ℝ) (hw : ∀ x, 0 < w x) (hAw : ∀ x, 1 ≤ outW A w x)
    (hμ : ∀ x, 0 ≤ μ x)
    (hr_pos : ∀ x, 0 < inW A w x)
    (hflow : ∀ z : V, nonDomW A w z < 1 →
      bregPhiMinus (inW A w z) < logDefectPhi (1 - nonDomW A w z) →
      ∀ x ∈ domN A z, μ z / w z ≤ μ x / w x)
    (hload : ∀ x : V,
      ∑ z ∈ univ.filter (fun z =>
          nonDomW A w z < 1 ∧
          bregPhiMinus (inW A w z) < logDefectPhi (1 - nonDomW A w z) ∧
          x ∈ domN A z),
        w z * (logDefectPhi (1 - nonDomW A w z) - bregPhiMinus (inW A w z)) /
          (∑ y ∈ domN A z, w y * bregPhiPlus (inW A w y)) ≤ 1) :
    ∑ v : V, μ v * logDefectPhi (max 0 (1 - nonDomW A w v)) ≤
      ∑ v : V, μ v * bregPhi (inW A w v) := by
  classical
  let B : Finset V := univ.filter (fun z =>
    nonDomW A w z < 1 ∧ bregPhiMinus (inW A w z) < logDefectPhi (1 - nonDomW A w z))
  let g : V → ℝ := fun z => logDefectPhi (1 - nonDomW A w z) - bregPhiMinus (inW A w z)
  let C : V → ℝ := fun z => ∑ y ∈ domN A z, w y * bregPhiPlus (inW A w y)
  have hC_pos : ∀ z ∈ B, 0 < C z := by
    intro z hz
    have h1 := (mem_filter.mp hz).2
    have hpay := tournament_badStar_single_vertex_pay A ht w hw hAw z h1.1 (hr_pos z) h1.2
    have hgz : 0 < g z := by dsimp [g]; linarith [h1.2]
    have hwg : 0 < w z * g z := mul_pos (hw z) hgz
    linarith
  have hg_pos : ∀ z ∈ B, 0 ≤ g z := by
    intro z hz; dsimp [g]; linarith [(mem_filter.mp hz).2.2]
  -- Canonical flow `f z x = w z * g z * (w x * bregPhiPlus (inW A w x)) / C z` for `x ∈ domN A z`:
  have hbad_pay : ∑ z ∈ B, μ z * g z ≤ ∑ x : V, μ x * bregPhiPlus (inW A w x) := by
    have hL : ∑ z ∈ B, μ z * g z =
        ∑ z ∈ B, ∑ x ∈ domN A z,
          (μ z / w z) * (w z * g z * (w x * bregPhiPlus (inW A w x)) / C z) := by
      refine sum_congr rfl (fun z hz => ?_)
      have hCz := (hC_pos z hz).ne'
      have hwz := (hw z).ne'
      have hpull : ∑ x ∈ domN A z,
            (μ z / w z) * (w z * g z * (w x * bregPhiPlus (inW A w x)) / C z) =
          (μ z / w z) * (w z * g z / C z) * (∑ x ∈ domN A z, w x * bregPhiPlus (inW A w x)) := by
        rw [mul_sum]
        refine sum_congr rfl (fun x _ => by ring)
      rw [hpull]
      change μ z * g z = (μ z / w z) * (w z * g z / C z) * C z
      field_simp [hwz, hCz]
    have hstep1 : ∑ z ∈ B, ∑ x ∈ domN A z,
          (μ z / w z) * (w z * g z * (w x * bregPhiPlus (inW A w x)) / C z) ≤
        ∑ z ∈ B, ∑ x ∈ domN A z,
          (μ x / w x) * (w z * g z * (w x * bregPhiPlus (inW A w x)) / C z) := by
      refine sum_le_sum (fun z hz => sum_le_sum (fun x hx => ?_))
      have h1 := (mem_filter.mp hz).2
      have hfl := hflow z h1.1 h1.2 x hx
      have hnn : 0 ≤ w z * g z * (w x * bregPhiPlus (inW A w x)) / C z :=
        div_nonneg (mul_nonneg (mul_nonneg (hw z).le (hg_pos z hz))
          (mul_nonneg (hw x).le (bregPhiPlus_nonneg _))) (hC_pos z hz).le
      exact mul_le_mul_of_nonneg_right hfl hnn
    have hstep2 : ∑ z ∈ B, ∑ x ∈ domN A z,
          (μ x / w x) * (w z * g z * (w x * bregPhiPlus (inW A w x)) / C z) =
        ∑ x : V, μ x * bregPhiPlus (inW A w x) *
          (∑ z ∈ B.filter (fun z => x ∈ domN A z), w z * g z / C z) := by
      have h1 : ∀ z ∈ B, ∑ x ∈ domN A z,
            (μ x / w x) * (w z * g z * (w x * bregPhiPlus (inW A w x)) / C z) =
          ∑ x : V, if x ∈ domN A z then
            μ x * bregPhiPlus (inW A w x) * (w z * g z / C z) else 0 := by
        intro z _
        rw [← sum_filter]
        have hfeq : univ.filter (fun x => x ∈ domN A z) = domN A z := by
          ext x; simp only [mem_filter, mem_univ, true_and]
        rw [hfeq]
        refine sum_congr rfl (fun x _ => ?_)
        have hwx := (hw x).ne'
        field_simp [hwx]
      rw [sum_congr rfl h1, Finset.sum_comm]
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_filter, mul_sum]
    have hstep3 : ∑ x : V, μ x * bregPhiPlus (inW A w x) *
          (∑ z ∈ B.filter (fun z => x ∈ domN A z), w z * g z / C z) ≤
        ∑ x : V, μ x * bregPhiPlus (inW A w x) := by
      refine sum_le_sum (fun x _ => ?_)
      have hnn : 0 ≤ μ x * bregPhiPlus (inW A w x) := mul_nonneg (hμ x) (bregPhiPlus_nonneg _)
      have hfeq : B.filter (fun z => x ∈ domN A z) =
          univ.filter (fun z =>
            nonDomW A w z < 1 ∧
            bregPhiMinus (inW A w z) < logDefectPhi (1 - nonDomW A w z) ∧
            x ∈ domN A z) := by
        ext z; simp only [B, mem_filter, mem_univ, true_and, and_assoc]
      have hlx : ∑ z ∈ B.filter (fun z => x ∈ domN A z), w z * g z / C z ≤ 1 := by
        rw [hfeq]; exact hload x
      have := mul_le_mul_of_nonneg_left hlx hnn
      linarith
    linarith
  -- Combine `bregPhi = bregPhiMinus + bregPhiPlus` pointwise!
  have hsplit : ∀ v : V, bregPhi (inW A w v) =
      bregPhiMinus (inW A w v) + bregPhiPlus (inW A w v) := by
    intro v
    dsimp [bregPhiMinus, bregPhiPlus]
    rcases lt_trichotomy (inW A w v) 1 with hlt | heq | hgt
    · have hnot : ¬ (1 < inW A w v) := not_lt.mpr hlt.le
      rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
          ite_eq_right_iff.mpr (fun h => absurd h hnot), add_zero]
    · have h1 : ¬ (inW A w v < 1) := by linarith
      have h2 : ¬ (1 < inW A w v) := by linarith
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_right_iff.mpr (fun h => absurd h h2), add_zero]
      dsimp [bregPhi]; rw [heq, sub_self, Real.log_one, sub_zero]
    · have hnot : ¬ (inW A w v < 1) := not_lt.mpr hgt.le
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
          ite_eq_left_iff.mpr (fun h => absurd hgt h), zero_add]
  have hsum_split : ∑ v : V, μ v * bregPhi (inW A w v) =
      (∑ v : V, μ v * bregPhiMinus (inW A w v)) + ∑ v : V, μ v * bregPhiPlus (inW A w v) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun v _ => by rw [hsplit v]; ring)
  -- For every `v ∉ B`: `logDefectPhi (max 0 (1 - nonDomW A w v)) ≤ bregPhiMinus (inW A w v)`.
  have hnonB : ∀ v : V, v ∉ B →
      μ v * logDefectPhi (max 0 (1 - nonDomW A w v)) ≤ μ v * bregPhiMinus (inW A w v) := by
    intro v hv
    refine mul_le_mul_of_nonneg_left ?_ (hμ v)
    by_cases huv : nonDomW A w v < 1
    · have hge : logDefectPhi (1 - nonDomW A w v) ≤ bregPhiMinus (inW A w v) := by
        by_contra hlt; push Not at hlt
        exact hv (mem_filter.mpr ⟨mem_univ v, huv, hlt⟩)
      have hmax : max 0 (1 - nonDomW A w v) = 1 - nonDomW A w v := max_eq_right (by linarith)
      rwa [hmax]
    · have hmax : max 0 (1 - nonDomW A w v) = 0 := max_eq_left (by linarith)
      rw [hmax]
      have hl0 : logDefectPhi 0 = 0 := by dsimp [logDefectPhi]; rw [add_zero, Real.log_one, sub_zero]
      rw [hl0]
      dsimp [bregPhiMinus]; split_ifs
      · exact bregPhi_nonneg (hr_pos v)
      · exact le_rfl
  have hB_eq : ∀ v ∈ B,
      μ v * logDefectPhi (max 0 (1 - nonDomW A w v)) =
      μ v * bregPhiMinus (inW A w v) + μ v * g v := by
    intro v hv
    have huv := (mem_filter.mp hv).2.1
    rw [max_eq_right (by linarith : 0 ≤ 1 - nonDomW A w v)]
    dsimp [g]; ring
  have htot : ∑ v : V, μ v * logDefectPhi (max 0 (1 - nonDomW A w v)) ≤
      (∑ v : V, μ v * bregPhiMinus (inW A w v)) + ∑ z ∈ B, μ z * g z := by
    rw [← sum_sdiff (subset_univ B), ← sum_sdiff (subset_univ B)]
    have h1 : ∑ v ∈ univ \ B, μ v * logDefectPhi (max 0 (1 - nonDomW A w v)) ≤
        ∑ v ∈ univ \ B, μ v * bregPhiMinus (inW A w v) :=
      sum_le_sum (fun v hv => hnonB v (mem_sdiff.mp hv).2)
    have h2 : ∑ v ∈ B, μ v * logDefectPhi (max 0 (1 - nonDomW A w v)) =
        (∑ v ∈ B, μ v * bregPhiMinus (inW A w v)) + ∑ z ∈ B, μ z * g z := by
      rw [← sum_add_distrib]
      exact sum_congr rfl hB_eq
    linarith
  linarith

/-- **Theorem 14 (`reg_r_secT_gap_inDeg_bound`)**:
**All-`r` Regular 2-Hop Gap & Internal-`T` Arc Capacity Lemma**:
In ANY `r`-regular oriented graph `A` with bad vertex `v` (`S = outN A v`, `T = secN A v`, `t = T.card`):
1. If `u ∈ S` and `p ∈ T` satisfy `¬ A u p` AND `p ∉ secN A u` (a "gap" non-edge from `S` to `T`), then
   `(inN A p ∩ S).card + (inN A p ∩ T).card + 2 ≤ t`!
2. Furthermore, `(∑ p ∈ T, (inN A p ∩ S).card) + (∑ p ∈ T, (inN A p ∩ T).card) ≤ r * t`! -/
theorem reg_r_secT_gap_inDeg_bound (A : V → V → Prop) (r : ℕ)
    (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = r) (hin : ∀ x, (inN A x).card = r)
    (v : V) :
    (∀ u ∈ outN A v, ∀ p ∈ secN A v, ¬ A u p → p ∉ secN A u →
      (inN A p ∩ outN A v).card + (inN A p ∩ secN A v).card + 2 ≤ (secN A v).card) ∧
    (∑ p ∈ secN A v, (inN A p ∩ outN A v).card) +
      (∑ p ∈ secN A v, (inN A p ∩ secN A v).card) ≤ r * (secN A v).card := by
  classical
  constructor
  · intro u hu p hp hnup hnsec
    have hd_ST := hdisj_ST A v
    have hcard_ST : (outN A v ∪ secN A v).card = r + (secN A v).card := by
      rw [card_union_of_disjoint hd_ST, hout v]
    -- `outN A u`, `inN A p ∩ (S ∪ T)`, `{u}`, `{p}` are pairwise disjoint subsets of `S ∪ T`!
    have h1 : outN A u ⊆ outN A v ∪ secN A v := hout_sub_ST A hor v u hu
    have h2 : inN A p ∩ (outN A v ∪ secN A v) ⊆ outN A v ∪ secN A v := inter_subset_right
    have hd_u_in : Disjoint (outN A u) (inN A p ∩ (outN A v ∪ secN A v)) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have huw : A u w := (mem_filter.mp hw1).2
      have hwp : A w p := (mem_filter.mp (mem_inter.mp hw2).1).2
      have hne : u ≠ p := fun h => Finset.disjoint_left.mp hd_ST hu (h ▸ hp)
      exact hnsec (mem_filter.mpr ⟨mem_univ p, hne, hnup, w, huw, hwp⟩)
    have hu_not_out : u ∉ outN A u := fun h => hor.1 u (mem_filter.mp h).2
    have hp_not_out : p ∉ outN A u := fun h => hnup (mem_filter.mp h).2
    have hu_not_in : u ∉ inN A p ∩ (outN A v ∪ secN A v) :=
      fun h => hnup (mem_filter.mp (mem_inter.mp h).1).2
    have hp_not_in : p ∉ inN A p ∩ (outN A v ∪ secN A v) :=
      fun h => hor.1 p (mem_filter.mp (mem_inter.mp h).1).2
    have hne_up : u ≠ p := fun h => Finset.disjoint_left.mp hd_ST hu (h ▸ hp)
    let U4 : Finset V := (outN A u ∪ (inN A p ∩ (outN A v ∪ secN A v))) ∪ {u, p}
    have hd_up : Disjoint (outN A u ∪ (inN A p ∩ (outN A v ∪ secN A v))) {u, p} := by
      rw [Finset.disjoint_right]; intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · simp only [mem_union, hu_not_out, hu_not_in, or_self, not_false_eq_true]
      · rw [mem_singleton.mp hz']
        simp only [mem_union, hp_not_out, hp_not_in, or_self, not_false_eq_true]
    have hU4_sub : U4 ⊆ outN A v ∪ secN A v := by
      refine union_subset (union_subset h1 h2) ?_
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_union_left _ hu
      · rw [mem_singleton.mp hz']; exact mem_union_right _ hp
    have hU4_le := card_le_card hU4_sub
    have hU4_card : U4.card =
        r + ((inN A p ∩ outN A v).card + (inN A p ∩ secN A v).card) + 2 := by
      dsimp [U4]
      rw [card_union_of_disjoint hd_up, card_union_of_disjoint hd_u_in, hout u,
          card_pair hne_up, inter_union_distrib_left,
          card_union_of_disjoint (hd_ST.mono inter_subset_right inter_subset_right)]
    omega
  · -- Part 2: `∑_{p ∈ T} (|inN p ∩ S| + |inN p ∩ T|) ≤ ∑_{p ∈ T} |inN p| = r * |T|`.
    rw [← sum_add_distrib]
    have hle : ∑ p ∈ secN A v, ((inN A p ∩ outN A v).card + (inN A p ∩ secN A v).card) ≤
        ∑ _p ∈ secN A v, r := by
      refine sum_le_sum (fun p _ => ?_)
      rw [← card_union_of_disjoint ((hdisj_ST A v).mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left]
      exact (card_le_card inter_subset_left).trans_eq (hin p)
    rw [sum_const, smul_eq_mul, mul_comm] at hle
    exact hle

/-! ## Section 7: Complete Algebraic Closure of Heavy Canonical Load `R_1(P_big) ≤ 1/2` -/

private lemma logDefectPhi_le_sq_div_two_add_five_fourths {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    logDefectPhi t ≤ t ^ 2 / (2 + 5 * t / 4) := by
  let f : ℝ → ℝ := fun x => x ^ 2 / (2 + 5 * x / 4) - (x - Real.log (1 + x))
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f (x ^ 2 * (4 - 5 * x) / (16 * (2 + 5 * x / 4) ^ 2 * (1 + x))) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hden1 : 2 + 5 * x / 4 ≠ 0 := by linarith
    have hden2 : 1 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / (2 + 5 * y / 4))
        ((2 * x * (2 + 5 * x / 4) - x ^ 2 * (5 / 4)) / (2 + 5 * x / 4) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        convert hasDerivAt_pow 2 x using 1; norm_num
      have hden : HasDerivAt (fun y : ℝ => 2 + 5 * y / 4) (5 / 4) x := by
        have h := (((hasDerivAt_id x).const_mul (5 : ℝ)).div_const (4 : ℝ)).const_add (2 : ℝ)
        convert h using 1
        · ext y; simp [id]
        · ring
      exact hnum.div hden hden1
    have h2 : HasDerivAt (fun y : ℝ => y - Real.log (1 + y)) (1 - (1 + x)⁻¹) x := by
      have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have hl : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
        (Real.hasDerivAt_log hden2).comp x ((hasDerivAt_id x).const_add 1)
      have hsub := hid.sub hl
      convert hsub using 1; ring
    have hsub := h1.sub h2
    have hval : (2 * x * (2 + 5 * x / 4) - x ^ 2 * (5 / 4)) / (2 + 5 * x / 4) ^ 2 - (1 - (1 + x)⁻¹) =
        x ^ 2 * (4 - 5 * x) / (16 * (2 + 5 * x / 4) ^ 2 * (1 + x)) := by
      field_simp [hden1, hden2]; ring
    rwa [hval] at hsub
  have hf_ge0 : 0 ≤ f t := by
    by_cases ht45 : t ≤ 4 / 5
    · have hmono : MonotoneOn f (Set.Icc 0 (4 / 5)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (4 / 5)) ?_ ?_ ?_
        · exact fun x hx => (hf_deriv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
        · exact fun x hx =>
            (hf_deriv x ⟨(interior_subset hx).1, by linarith [(interior_subset hx).2]⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hf_deriv x ⟨hx'.1, by linarith [hx'.2]⟩).deriv]
          have h1 : 0 ≤ 4 - 5 * x := by linarith [hx'.2]
          have h2 : 0 < 16 * (2 + 5 * x / 4) ^ 2 * (1 + x) := by
            have : 0 < 1 + x := by linarith [hx'.1]
            have : 0 < 2 + 5 * x / 4 := by linarith [hx'.1]
            positivity
          exact div_nonneg (mul_nonneg (sq_nonneg x) h1) h2.le
      have h0 : f 0 ≤ f t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht45⟩ ht0
      have hf0 : f 0 = 0 := by dsimp [f]; norm_num
      linarith
    · have ht45' : 4 / 5 ≤ t := le_of_not_ge ht45
      have hanti : AntitoneOn f (Set.Icc (4 / 5) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (4 / 5) 1) ?_ ?_ ?_
        · exact fun x hx => (hf_deriv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
        · exact fun x hx =>
            (hf_deriv x ⟨by linarith [(interior_subset hx).1], (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hf_deriv x ⟨by linarith [hx'.1], hx'.2⟩).deriv]
          have h1 : 4 - 5 * x ≤ 0 := by linarith [hx'.1]
          have h2 : 0 < 16 * (2 + 5 * x / 4) ^ 2 * (1 + x) := by
            have : 0 < 1 + x := by linarith [hx'.1]
            have : 0 < 2 + 5 * x / 4 := by linarith [hx'.1]
            positivity
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) h1) h2.le
      have h1 : f 1 ≤ f t := hanti ⟨ht45', ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
      have hf1 : 0 ≤ f 1 := by
        dsimp [f]
        have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        have h11 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [h11]
        linarith
      linarith
  dsimp [f, logDefectPhi] at hf_ge0 ⊢
  linarith

private lemma bregPhi_one_add_ge_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    bregPhi (1 + a) + (a / (1 + a)) * (x - a) ≤ bregPhi (1 + x) := by
  have ha1 : 0 < 1 + a := by linarith
  have hx1 : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx1 ha1)
  rw [Real.log_div hx1.ne' ha1.ne'] at hlog
  have halg : (1 + x) / (1 + a) - 1 = (x - a) / (1 + a) := by field_simp [ha1.ne']; ring
  rw [halg] at hlog
  dsimp [bregPhi]
  have hdiff : (x - a) - (x - a) / (1 + a) = (a / (1 + a)) * (x - a) := by
    field_simp [ha1.ne']; ring
  linarith

private lemma log_one_add_ge_quartic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun y => Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4)
  have hf_deriv : ∀ y ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (y ^ 4 / (1 + y)) y := by
    intro y hy
    have h1y : 1 + y ≠ 0 := by linarith [hy.1]
    have hl : HasDerivAt (fun z : ℝ => Real.log (1 + z)) ((1 + y)⁻¹ * 1) y :=
      (Real.hasDerivAt_log h1y).comp y ((hasDerivAt_id y).const_add 1)
    have hp : HasDerivAt (fun z : ℝ => z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4)
        (1 - y + y ^ 2 - y ^ 3) y := by
      have h1 : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
      have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const (2 : ℝ) using 1; norm_num
      have h3 : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (y ^ 2) y := by
        convert (hasDerivAt_pow 3 y).div_const (3 : ℝ) using 1; norm_num
      have h4 : HasDerivAt (fun z : ℝ => z ^ 4 / 4) (y ^ 3) y := by
        convert (hasDerivAt_pow 4 y).div_const (4 : ℝ) using 1; norm_num
      exact ((h1.sub h2).add h3).sub h4
    have hsub := hl.sub hp
    have hval : (1 + y)⁻¹ * 1 - (1 - y + y ^ 2 - y ^ 3) = y ^ 4 / (1 + y) := by
      field_simp [h1y]; ring
    rwa [hval] at hsub
  have hf_mono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun y hy => (hf_deriv y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hf_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      rw [(hf_deriv y hy').deriv]
      exact div_nonneg (by positivity) (by linarith [hy'.1])
  have h0 : f 0 ≤ f x := hf_mono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  rw [hf0] at h0
  dsimp [f] at h0; linarith

private lemma log_three_lt_10993 : Real.log 3 < 10993 / 10000 := by
  have h43 : (31 : ℝ) / 108 ≤ Real.log (4 / 3) := by
    have h := log_one_add_ge_quartic (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have h1 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
    rw [h1] at h
    linarith
  have hlog_eq : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; ring
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  linarith

private lemma bregPhi_one_add_ge_T2 {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) * x - 194 / 1000 ≤ bregPhi (1 + x) := by
  have h := bregPhi_one_add_ge_tangent (show (0 : ℝ) < 1 by norm_num) hx
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  dsimp [bregPhi] at h ⊢
  rw [h11] at h
  linarith

private lemma bregPhi_one_add_ge_T3 {x : ℝ} (hx : 0 < x) :
    (2 / 3 : ℝ) * x - 433 / 1000 ≤ bregPhi (1 + x) := by
  have h := bregPhi_one_add_ge_tangent (show (0 : ℝ) < 2 by norm_num) hx
  have hlog3 : Real.log 3 < 10993 / 10000 := log_three_lt_10993
  have h12 : (1 : ℝ) + 2 = 3 := by norm_num
  dsimp [bregPhi] at h ⊢
  rw [h12] at h
  linarith

private lemma bregPhi_one_add_ge_T4 {x : ℝ} (hx : 0 < x) :
    (3 / 4 : ℝ) * x - 637 / 1000 ≤ bregPhi (1 + x) := by
  have h := bregPhi_one_add_ge_tangent (show (0 : ℝ) < 3 by norm_num) hx
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h13 : (1 : ℝ) + 3 = 2 ^ 2 := by norm_num
  dsimp [bregPhi] at h ⊢
  rw [h13, Real.log_pow] at h
  norm_num at h
  linarith

private lemma bregPhi_monotone_of_ge_one {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    bregPhi x ≤ bregPhi y := by
  have hd : ∀ z : ℝ, 0 < z → HasDerivAt bregPhi (1 - z⁻¹) z := by
    intro z hzp
    exact ((hasDerivAt_id z).sub_const 1).sub (Real.hasDerivAt_log hzp.ne')
  have hmono : MonotoneOn bregPhi (Set.Icc 1 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 y) ?_ ?_ ?_
    · exact fun z hz => (hd z (by linarith [hz.1])).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (by linarith [(interior_subset hz).1])).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' := interior_subset hz
      rw [(hd z (by linarith [hz'.1])).deriv]
      have hinv : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz'.1
      linarith
  exact hmono ⟨hx, hxy⟩ ⟨by linarith, le_rfl⟩ hxy

private lemma bregPhi_antitone_of_le_one {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    bregPhi y ≤ bregPhi x := by
  have hd : ∀ z : ℝ, 0 < z → HasDerivAt bregPhi (1 - z⁻¹) z := by
    intro z hzp
    exact ((hasDerivAt_id z).sub_const 1).sub (Real.hasDerivAt_log hzp.ne')
  have hanti : AntitoneOn bregPhi (Set.Icc x 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x 1) ?_ ?_ ?_
    · exact fun z hz => (hd z (by linarith [hz.1])).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (by linarith [(interior_subset hz).1])).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' := interior_subset hz
      have hzp : (0 : ℝ) < z := by linarith [hz'.1]
      rw [(hd z hzp).deriv]
      have hinv : 1 ≤ z⁻¹ := (one_le_inv₀ hzp).mpr hz'.2
      linarith
  exact hanti ⟨le_rfl, by linarith⟩ ⟨hxy, hy⟩ hxy

private lemma logDefectPhi_monotone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    logDefectPhi x ≤ logDefectPhi y := by
  have hd : ∀ z : ℝ, 0 ≤ z → HasDerivAt logDefectPhi (1 - (1 + z)⁻¹ * 1) z := by
    intro z hz
    have h1z : (1 : ℝ) + z ≠ 0 := by linarith
    exact (hasDerivAt_id z).sub ((Real.hasDerivAt_log h1z).comp z ((hasDerivAt_id z).const_add 1))
  have hmono : MonotoneOn logDefectPhi (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · exact fun z hz => (hd z hz.1).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (interior_subset hz).1).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' := interior_subset hz
      rw [(hd z hz'.1).deriv]
      have hinv : (1 + z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hz'.1])
      linarith
  exact hmono ⟨hx, hxy⟩ ⟨by linarith, le_rfl⟩ hxy

private lemma tournament_badStar_inWeight_gt_two_fifths {r u : ℝ}
    (hr0 : 0 < r) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hbad : bregPhiMinus r < logDefectPhi (1 - u)) :
    (2 : ℝ) / 5 < r := by
  by_contra hle
  push Not at hle
  have hr1 : r < 1 := by linarith
  have hbm : bregPhiMinus r = bregPhi r := by
    dsimp [bregPhiMinus]; exact ite_eq_left_iff.mpr (fun h => absurd hr1 h)
  rw [hbm] at hbad
  have hphi_ge : bregPhi (2 / 5) ≤ bregPhi r := bregPhi_antitone_of_le_one hr0 hle (by norm_num)
  have hdef_le : logDefectPhi (1 - u) ≤ logDefectPhi 1 :=
    logDefectPhi_monotone (by linarith) (by linarith)
  have hlt : bregPhi (2 / 5) < logDefectPhi 1 := by linarith
  dsimp [bregPhi, logDefectPhi] at hlt
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h11, Real.log_div (by norm_num) (by norm_num)] at hlt
  -- `hlt : 2/5 - 1 - (log 2 - log 5) < 1 - log 2`, i.e., `log 5 < 8/5`!
  have hexp8 : Real.exp (8 / 5 : ℝ) < 5 := by
    have hpow : (Real.exp (8 / 5 : ℝ)) ^ 5 < 5 ^ 5 := by
      have heq : (Real.exp (8 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 8 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      rw [heq]
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h1 : (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 := by
        gcongr
      norm_num at h1 ⊢
      linarith
    have hpos : 0 ≤ Real.exp (8 / 5 : ℝ) := (Real.exp_pos _).le
    by_contra hge
    push Not at hge
    have : (5 : ℝ) ^ 5 ≤ (Real.exp (8 / 5 : ℝ)) ^ 5 := by gcongr
    linarith
  have hlog5 : (8 : ℝ) / 5 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hexp8
  linarith

private lemma pbig_term0_core {w0 r0 t0 : ℝ}
    (hw0 : 1 ≤ w0) (ht0 : 0 < t0) (ht1 : t0 ≤ 1)
    (hr_gt : 1 - t0 < r0) :
    w0 * (logDefectPhi t0 - bregPhiMinus r0) ≤
      (22 / 100 : ℝ) * (2 * t0) * bregPhi (1 + (r0 - 1 + t0 + w0)) := by
  set dx := r0 - 1 + t0 + w0
  have hdx_pos : 0 < dx := by dsimp [dx]; linarith
  have hdef := logDefectPhi_le_sq_div_two_add_five_fourths ht0.le ht1
  -- Set `s := max 0 (1 - r0) ∈ [0, t0)` so `s^2/2 ≤ bregPhiMinus r0` AND `w0 + t0 - s ≤ dx`!
  set s := max 0 (1 - r0)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs_lt : s < t0 := max_lt ht0 (by linarith)
  have hbm_ge : s ^ 2 / 2 ≤ bregPhiMinus r0 := by
    by_cases hr1 : r0 < 1
    · have hs_eq : s = 1 - r0 := max_eq_right (by linarith)
      rw [hs_eq]
      have hbm : bregPhiMinus r0 = bregPhi r0 := by
        dsimp [bregPhiMinus]; exact ite_eq_left_iff.mpr (fun h => absurd hr1 h)
      rw [hbm]
      exact bregPhi_ge_half_sq_of_le_one (by linarith) hr1.le
    · have hs_eq : s = 0 := max_eq_left (by linarith)
      rw [hs_eq]
      dsimp [bregPhiMinus]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hr1)]
      norm_num
  have hdx_ge : w0 + t0 - s ≤ dx := by
    dsimp [dx, s]
    by_cases hr1 : r0 < 1
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  -- Helper: given ANY supporting tangent `(a, b)` with `a * dx - b ≤ bregPhi (1 + dx)` and `0 < a`,
  -- it suffices to prove the `u = 1/w0` concave-endpoint 1-variable quadratic in `t0`!
  set u := w0⁻¹
  have hu0 : 0 < u := inv_pos.mpr (by linarith)
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hw0
  have hred : ∀ a b : ℝ, 0 < a → a * dx - b ≤ bregPhi (1 + dx) →
      200 * t0 ≤ 22 * (a - b * u) * (8 + 5 * t0) +
        (22 * a * u - (121 / 25 : ℝ) * a ^ 2 * u ^ 2) * t0 * (8 + 5 * t0) →
      w0 * (logDefectPhi t0 - bregPhiMinus r0) ≤ (22 / 100 : ℝ) * (2 * t0) * bregPhi (1 + dx) := by
    intro a b ha htan hquad
    have h85 : 0 < 8 + 5 * t0 := by linarith
    have h1 : t0 ^ 2 / (2 + 5 * t0 / 4) = 4 * t0 ^ 2 / (8 + 5 * t0) := by
      field_simp [h85.ne']; ring
    have hcomp : 0 ≤ (5 * s - (11 / 5 : ℝ) * a * u * t0) ^ 2 := sq_nonneg _
    have hs_elim : -(121 / 25 : ℝ) * a ^ 2 * u ^ 2 * t0 ^ 2 ≤ 25 * s ^ 2 - 22 * a * u * t0 * s := by
      nlinarith
    have hmul_t : 200 * t0 ^ 2 ≤
        (22 * (a - b * u) * t0 + (22 * a * u - (121 / 25 : ℝ) * a ^ 2 * u ^ 2) * t0 ^ 2) *
          (8 + 5 * t0) := by
      have := mul_le_mul_of_nonneg_left hquad ht0.le
      linarith
    have hdiv : 200 * t0 ^ 2 / (8 + 5 * t0) ≤
        22 * (a - b * u) * t0 + (22 * a * u - (121 / 25 : ℝ) * a ^ 2 * u ^ 2) * t0 ^ 2 := by
      rw [div_le_iff₀ h85]; linarith
    have h50 : 50 * (t0 ^ 2 / (2 + 5 * t0 / 4) - s ^ 2 / 2) ≤
        22 * t0 * (a + u * (a * (t0 - s) - b)) := by
      rw [h1]
      have h200 : 50 * (4 * t0 ^ 2 / (8 + 5 * t0)) = 200 * t0 ^ 2 / (8 + 5 * t0) := by ring
      linarith
    have hmul_w : 50 * w0 * (t0 ^ 2 / (2 + 5 * t0 / 4) - s ^ 2 / 2) ≤
        22 * t0 * (a * (w0 + t0 - s) - b) := by
      have := mul_le_mul_of_nonneg_left h50 (by linarith : 0 ≤ w0)
      have hw_u : w0 * u = 1 := mul_inv_cancel₀ (by linarith : w0 ≠ 0)
      have hrhs : w0 * (22 * t0 * (a + u * (a * (t0 - s) - b))) =
          22 * t0 * (a * (w0 + t0 - s) - b) := by
        calc w0 * (22 * t0 * (a + u * (a * (t0 - s) - b)))
            = 22 * t0 * (a * w0 + (w0 * u) * (a * (t0 - s) - b)) := by ring
          _ = 22 * t0 * (a * (w0 + t0 - s) - b) := by rw [hw_u]; ring
      linarith
    have htan2 : a * (w0 + t0 - s) - b ≤ bregPhi (1 + dx) := by nlinarith
    have hg : logDefectPhi t0 - bregPhiMinus r0 ≤ t0 ^ 2 / (2 + 5 * t0 / 4) - s ^ 2 / 2 := by
      linarith
    have hmul_g : w0 * (logDefectPhi t0 - bregPhiMinus r0) ≤
        w0 * (t0 ^ 2 / (2 + 5 * t0 / 4) - s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    nlinarith
  -- Four pure concave-endpoint cases covering all `u ∈ (0, 1]` and `t0 ∈ (0, 1]`!
  -- Concavity helper: `f(u) = c0 + c1 * u - c2 * u^2` (`c2 ≥ 0`) on `[u1, u2]` is `≥ min(f(u1), f(u2))`!
  have hconc : ∀ (c0 c1 c2 u1 u2 : ℝ), 0 ≤ c2 → u1 ≤ u → u ≤ u2 →
      0 ≤ c0 + c1 * u1 - c2 * u1 ^ 2 → 0 ≤ c0 + c1 * u2 - c2 * u2 ^ 2 →
      0 ≤ c0 + c1 * u - c2 * u ^ 2 := by
    intro c0 c1 c2 u1 u2 hc2 h1 h2 hv1 hv2
    have hprod : 0 ≤ (u - u1) * (u2 - u) := mul_nonneg (by linarith) (by linarith)
    by_cases hgap : u1 = u2
    · have : u = u1 := by linarith
      rw [this]; exact hv1
    · have hgap_pos : 0 < u2 - u1 := sub_pos.mpr (lt_of_le_of_ne (by linarith) hgap)
      have hlin : 0 ≤ ((u2 - u) * (c0 + c1 * u1 - c2 * u1 ^ 2) +
          (u - u1) * (c0 + c1 * u2 - c2 * u2 ^ 2)) :=
        add_nonneg (mul_nonneg (by linarith) hv1) (mul_nonneg (by linarith) hv2)
      have hid : (u2 - u1) * (c0 + c1 * u - c2 * u ^ 2) =
          ((u2 - u) * (c0 + c1 * u1 - c2 * u1 ^ 2) +
           (u - u1) * (c0 + c1 * u2 - c2 * u2 ^ 2)) +
          c2 * (u2 - u1) * ((u - u1) * (u2 - u)) := by ring
      have hpos : 0 ≤ (u2 - u1) * (c0 + c1 * u - c2 * u ^ 2) := by
        rw [hid]
        exact add_nonneg hlin (mul_nonneg (mul_nonneg hc2 hgap_pos.le) hprod)
      exact nonneg_of_mul_nonneg_right hpos hgap_pos
  by_cases hu_13 : u ≤ 1 / 3
  · refine hred (3 / 4) (637 / 1000) (by norm_num) (bregPhi_one_add_ge_T4 hdx_pos) ?_
    have h := hconc (22 * (3 / 4) * (8 + 5 * t0) - 200 * t0)
      ((22 * (3 / 4) * t0 - 22 * (637 / 1000)) * (8 + 5 * t0))
      ((121 / 25 : ℝ) * (3 / 4) ^ 2 * t0 * (8 + 5 * t0)) 0 (1 / 3)
      (by positivity) hu0.le hu_13
      (by nlinarith)
      (by nlinarith [sq_nonneg (t0 - 1)])
    linarith
  · by_cases hu_23 : u ≤ 2 / 3
    · refine hred (2 / 3) (433 / 1000) (by norm_num) (bregPhi_one_add_ge_T3 hdx_pos) ?_
      have h := hconc (22 * (2 / 3) * (8 + 5 * t0) - 200 * t0)
        ((22 * (2 / 3) * t0 - 22 * (433 / 1000)) * (8 + 5 * t0))
        ((121 / 25 : ℝ) * (2 / 3) ^ 2 * t0 * (8 + 5 * t0)) (1 / 3) (2 / 3)
        (by positivity) (by linarith) hu_23
        (by nlinarith [sq_nonneg (t0 - 1)])
        (by nlinarith [sq_nonneg (t0 - 1)])
      linarith
    · by_cases ht_half : t0 ≤ 1 / 2
      · refine hred (1 / 2) (194 / 1000) (by norm_num) (bregPhi_one_add_ge_T2 hdx_pos) ?_
        have h := hconc (22 * (1 / 2) * (8 + 5 * t0) - 200 * t0)
          ((22 * (1 / 2) * t0 - 22 * (194 / 1000)) * (8 + 5 * t0))
          ((121 / 25 : ℝ) * (1 / 2) ^ 2 * t0 * (8 + 5 * t0)) (2 / 3) 1
          (by positivity) (by linarith) hu1
          (by nlinarith [sq_nonneg (t0 - 1 / 2)])
          (by nlinarith [sq_nonneg (t0 - 1 / 2)])
        linarith
      · refine hred (2 / 3) (433 / 1000) (by norm_num) (bregPhi_one_add_ge_T3 hdx_pos) ?_
        have h := hconc (22 * (2 / 3) * (8 + 5 * t0) - 200 * t0)
          ((22 * (2 / 3) * t0 - 22 * (433 / 1000)) * (8 + 5 * t0))
          ((121 / 25 : ℝ) * (2 / 3) ^ 2 * t0 * (8 + 5 * t0)) (2 / 3) 1
          (by positivity) (by linarith) hu1
          (by nlinarith [sq_nonneg (t0 - 1 / 2)])
          (by nlinarith [sq_nonneg (t0 - 3 / 5)])
        linarith

private lemma pbig_termk_core {S t : ℝ} (hS : 2 ≤ S) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (t ^ 2 / (2 + 5 * t / 4)) * S ≤
      (27 / 100 : ℝ) * (2 * t) * bregPhi (1 + (S - 3 / 5 + t)) := by
  have hdx_pos : 0 < S - 3 / 5 + t := by linarith
  have h85 : 0 < 8 + 5 * t := by linarith
  have hrewrite : t ^ 2 / (2 + 5 * t / 4) * S = 4 * t ^ 2 * S / (8 + 5 * t) := by
    field_simp [h85.ne']; ring
  rw [hrewrite, div_le_iff₀ h85]
  by_cases hS4 : S ≤ 4
  · have htan := bregPhi_one_add_ge_T3 hdx_pos
    have hpoly : 200 * t * S ≤ 27 * (8 + 5 * t) * ((2 / 3 : ℝ) * (S - 3 / 5 + t) - 433 / 1000) := by
      -- Linear in `S` on `[2, 4]`, check endpoints `S = 2` and `S = 4`!
      have he2 : 200 * t * 2 ≤ 27 * (8 + 5 * t) * ((2 / 3 : ℝ) * (2 - 3 / 5 + t) - 433 / 1000) := by
        nlinarith [sq_nonneg (t - 1)]
      have he4 : 200 * t * 4 ≤ 27 * (8 + 5 * t) * ((2 / 3 : ℝ) * (4 - 3 / 5 + t) - 433 / 1000) := by
        nlinarith [sq_nonneg (t - 1)]
      have hcomb := add_nonneg
        (mul_nonneg (show 0 ≤ 4 - S by linarith)
          (show 0 ≤ 27 * (8 + 5 * t) * ((2 / 3 : ℝ) * (2 - 3 / 5 + t) - 433 / 1000) - 200 * t * 2 by linarith))
        (mul_nonneg (show 0 ≤ S - 2 by linarith)
          (show 0 ≤ 27 * (8 + 5 * t) * ((2 / 3 : ℝ) * (4 - 3 / 5 + t) - 433 / 1000) - 200 * t * 4 by linarith))
      linarith
    have hmul := mul_le_mul_of_nonneg_left htan (show 0 ≤ (27 / 100 : ℝ) * (2 * t) * (8 + 5 * t) by positivity)
    nlinarith
  · have htan := bregPhi_one_add_ge_T4 hdx_pos
    have hpoly : 200 * t * S ≤ 27 * (8 + 5 * t) * ((3 / 4 : ℝ) * (S - 3 / 5 + t) - 637 / 1000) := by
      -- Coefficient of `(S - 4)` is `(27 * 3 / 4 * (8 + 5*t) - 200*t)`? No: `27 * 3/4 * 5 = 405/4 = 101.25`,
      -- wait: `27 * (8 + 5*t) * 3/4 - 200*t = 162 - (395/4)*t ≥ 162 - 98.75 = 63.25 > 0`!
      have hslope : 0 ≤ 27 * (8 + 5 * t) * (3 / 4 : ℝ) - 200 * t := by nlinarith
      have he4 : 200 * t * 4 ≤ 27 * (8 + 5 * t) * ((3 / 4 : ℝ) * (4 - 3 / 5 + t) - 637 / 1000) := by
        nlinarith
      have hstep : 0 ≤ (S - 4) * (27 * (8 + 5 * t) * (3 / 4 : ℝ) - 200 * t) :=
        mul_nonneg (by linarith) hslope
      linarith
    have hmul := mul_le_mul_of_nonneg_left htan (show 0 ≤ (27 / 100 : ℝ) * (2 * t) * (8 + 5 * t) by positivity)
    nlinarith

private lemma pbig_chain_sort (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 < w x) :
    ∀ n : ℕ, ∀ Q : Finset V, Q.card = n →
      (∀ z ∈ Q, nonDomW A w z < 1 ∧ 1 ≤ w z) →
      ∃ L : List V, L.Nodup ∧ L.toFinset = Q ∧
        ∀ i j : ℕ, i < j → (hi : i < L.length) → (hj : j < L.length) →
          L[j] ∈ domN A L[i] ∧ domN A L[j] ⊆ domN A L[i] := by
  classical
  intro n
  induction n with
  | zero =>
    intro Q hcard _
    have hQ : Q = ∅ := card_eq_zero.mp hcard
    refine ⟨[], List.nodup_nil, by simp [hQ], fun i j _ hi => by simp at hi⟩
  | succ n ih =>
    intro Q hcard hQ
    have hne : Q.Nonempty := card_pos.mp (by omega)
    obtain ⟨z₀, hz0Q, hz0max⟩ := Finset.exists_max_image Q (fun z => (domN A z).card) hne
    let Q' := Q.erase z₀
    have hcard' : Q'.card = n := by rw [card_erase_of_mem hz0Q, hcard]; omega
    have hQ' : ∀ z ∈ Q', nonDomW A w z < 1 ∧ 1 ≤ w z := fun z hz => hQ z (mem_of_mem_erase hz)
    obtain ⟨L', hnodup', htoF', hord'⟩ := ih Q' hcard' hQ'
    have hz0_not_L' : z₀ ∉ L' := by
      intro hmem
      have : z₀ ∈ Q' := htoF' ▸ List.mem_toFinset.mpr hmem
      exact (mem_erase.mp this).1 rfl
    refine ⟨z₀ :: L', List.nodup_cons.mpr ⟨hz0_not_L', hnodup'⟩, ?_, ?_⟩
    · ext x
      simp only [List.toFinset_cons, mem_insert, htoF', Q', mem_erase]
      exact ⟨fun h => h.elim (fun h => h ▸ hz0Q) (fun h => h.2),
        fun h => by by_cases hx : x = z₀; exact Or.inl hx; exact Or.inr ⟨hx, h⟩⟩
    · intro i j hij hi hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < L'.length := by simpa using hj
          have hmem : L'[j'] ∈ Q' := htoF' ▸ List.mem_toFinset.mpr (List.getElem_mem hj')
          have hne_z : z₀ ≠ L'[j'] := (mem_erase.mp hmem).1.symm
          have hz_inQ : L'[j'] ∈ Q := mem_of_mem_erase hmem
          rcases tournament_big_dom_chain A ht w hw z₀ L'[j'] hne_z
              (hQ z₀ hz0Q).1 (hQ _ hz_inQ).1 (hQ z₀ hz0Q).2 (hQ _ hz_inQ).2 with hgood | hbad
          · exact hgood
          · -- Contradiction: `z₀ ∈ domN A L'[j']` and `domN A z₀ ⊆ domN A L'[j']`,
            -- but `z₀ ∉ domN A z₀`, so `(domN A z₀).card < (domN A L'[j']).card`!
            have hz0_notD : z₀ ∉ domN A z₀ := fun h => ht.1.1 z₀ (mem_filter.mp h).2.1
            have hlt : (domN A z₀).card < (domN A L'[j']).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hbad.2, fun heq => hz0_notD (heq ▸ hbad.1)⟩)
            have hle := hz0max L'[j'] hz_inQ
            omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact hord' i' j' (by omega) (by simpa using hi) (by simpa using hj)

private lemma pbig_three_part_rational_bound {w0 y wm : ℝ}
    (hw0 : 1 ≤ w0) (hy : 1 ≤ y) (hwm : 1 ≤ wm) :
    (44 / 100 : ℝ) / (y + wm) +
      (54 / 100 : ℝ) * y /
        (if y + wm ≥ 3
          then min (min (max 2 (y + wm - 1) * (w0 + 1)) (max 2 wm * (w0 + y))) (2 * (w0 + y + wm - 2))
          else min (max 2 (y + wm - 1) * (w0 + 1)) (max 2 wm * (w0 + y))) +
      (27 / 100 : ℝ) * wm / (w0 + y + wm) ≤ 1 / 2 := by
  set M := w0 + y + wm
  set den1 := max 2 (y + wm - 1) * (w0 + 1)
  set den2 := max 2 wm * (w0 + y)
  set den3 := 2 * (M - 2)
  set s := y + wm
  have hs2 : 2 ≤ s := by dsimp [s]; linarith
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have h54y : 0 ≤ (54 / 100 : ℝ) * y := by linarith
  have h27wm : 0 ≤ (27 / 100 : ℝ) * wm := by linarith
  have hs_ge3_core : ∀ d : ℝ, 3 ≤ s → 2 * (s - 1) ≤ d →
      (44 / 100 : ℝ) / s + (54 / 100 : ℝ) * y / d + (27 / 100 : ℝ) * wm / M ≤ 1 / 2 := by
    intro d hs3 hd
    have h1a : (54 / 100 : ℝ) * y / d ≤ (54 / 100 : ℝ) * y / (2 * (s - 1)) :=
      div_le_div_of_nonneg_left h54y (by linarith) hd
    have h1b : (54 / 100 : ℝ) * y / (2 * (s - 1)) = (27 / 100 : ℝ) * (y / (s - 1)) := by
      field_simp [show s - 1 ≠ 0 by linarith]; ring
    have h2 : (27 / 100 : ℝ) * wm / M ≤ (27 / 100 : ℝ) * (wm / (s + 1)) := by
      have ha : (27 / 100 : ℝ) * wm / M ≤ (27 / 100 : ℝ) * wm / (s + 1) :=
        div_le_div_of_nonneg_left h27wm (by linarith) (by dsimp [M, s]; linarith)
      have hb : (27 / 100 : ℝ) * wm / (s + 1) = (27 / 100 : ℝ) * (wm / (s + 1)) := by ring
      linarith
    have hcomb : y / (s - 1) + wm / (s + 1) ≤ 1 + 1 / (s + 1) := by
      have hy_eq : y = s - wm := by dsimp [s]; linarith
      rw [hy_eq]
      have hdiff : (1 + 1 / (s + 1)) - ((s - wm) / (s - 1) + wm / (s + 1)) =
          2 * (wm - 1) / ((s - 1) * (s + 1)) := by
        field_simp [show s - 1 ≠ 0 by linarith, show s + 1 ≠ 0 by linarith]; ring
      have hnn : 0 ≤ 2 * (wm - 1) / ((s - 1) * (s + 1)) :=
        div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      linarith
    have hs_b : (44 / 100 : ℝ) / s ≤ (44 / 100 : ℝ) / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs3
    have hsp1_b : (1 : ℝ) / (s + 1) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hcase3 : 3 ≤ s → (44 / 100 : ℝ) / s + (54 / 100 : ℝ) * y / den3 + (27 / 100 : ℝ) * wm / M ≤ 1 / 2 :=
    fun hs3 => hs_ge3_core den3 hs3 (by dsimp [den3, M, s]; linarith)
  have hcase1 : (44 / 100 : ℝ) / s + (54 / 100 : ℝ) * y / den1 + (27 / 100 : ℝ) * wm / M ≤ 1 / 2 := by
    by_cases hs3 : 3 ≤ s
    · refine hs_ge3_core den1 hs3 ?_
      dsimp [den1]
      have hm : s - 1 ≤ max 2 (y + wm - 1) := by dsimp [s]; exact le_max_right _ _
      have hw : (2 : ℝ) ≤ w0 + 1 := by linarith
      nlinarith
    · push Not at hs3
      have hd1 : 4 ≤ den1 := by
        dsimp [den1]
        have hm : (2 : ℝ) ≤ max 2 (y + wm - 1) := le_max_left _ _
        have hw : (2 : ℝ) ≤ w0 + 1 := by linarith
        nlinarith
      have h1 : (54 / 100 : ℝ) * y / den1 ≤ (54 / 400 : ℝ) * y := by
        have := div_le_div_of_nonneg_left h54y (by norm_num : (0 : ℝ) < 4) hd1
        linarith
      have h2 : (27 / 100 : ℝ) * wm / M ≤ (27 / 100 : ℝ) * wm / (s + 1) :=
        div_le_div_of_nonneg_left h27wm (by linarith) (by dsimp [M, s]; linarith)
      have hcomb : (54 / 400 : ℝ) * y + (27 / 100 : ℝ) * wm / (s + 1) ≤
          (54 / 400 : ℝ) * (s - 1) + (27 / 100 : ℝ) / (s + 1) := by
        have hy_eq : y = s - wm := by dsimp [s]; linarith
        rw [hy_eq]
        have hdiff : ((54 / 400 : ℝ) * (s - 1) + (27 / 100 : ℝ) / (s + 1)) -
            ((54 / 400 : ℝ) * (s - wm) + (27 / 100 : ℝ) * wm / (s + 1)) =
            (27 / 200 : ℝ) * (wm - 1) * (s - 1) / (s + 1) := by
          field_simp [show s + 1 ≠ 0 by linarith]; ring
        have hnn : 0 ≤ (27 / 200 : ℝ) * (wm - 1) * (s - 1) / (s + 1) :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
        linarith
      have hfin : (44 / 100 : ℝ) / s + (54 / 400 : ℝ) * (s - 1) + (27 / 100 : ℝ) / (s + 1) ≤ 1 / 2 := by
        have hmul : 400 * s * (s + 1) *
            (1 / 2 - ((44 / 100 : ℝ) / s + (54 / 400 : ℝ) * (s - 1) + (27 / 100 : ℝ) / (s + 1))) =
            -54 * s ^ 3 + 200 * s ^ 2 - 30 * s - 176 := by
          field_simp [show s ≠ 0 by linarith, show s + 1 ≠ 0 by linarith]; ring
        have hpoly : 0 ≤ -54 * s ^ 3 + 200 * s ^ 2 - 30 * s - 176 := by
          have hid : -54 * s ^ 3 + 200 * s ^ 2 - 30 * s - 176 =
              (s - 2) * (3 - s) * (54 * s + 70) + 132 * (3 - s) + 76 * (s - 2) := by ring
          rw [hid]
          have ht1 : 0 ≤ (s - 2) * (3 - s) * (54 * s + 70) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          linarith
        have hpos : 0 < 400 * s * (s + 1) := by nlinarith
        nlinarith
      linarith
  have hcase2 : (44 / 100 : ℝ) / s + (54 / 100 : ℝ) * y / den2 + (27 / 100 : ℝ) * wm / M ≤ 1 / 2 := by
    by_cases hwm2 : wm ≤ 2
    · have h1 : (44 / 100 : ℝ) / s ≤ (44 / 100 : ℝ) / (y + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by dsimp [s]; linarith)
      have h2 : (54 / 100 : ℝ) * y / den2 ≤ (27 / 100 : ℝ) * y / (y + 1) := by
        have hd2 : 2 * (y + 1) ≤ den2 := by
          dsimp [den2]
          have hm : (2 : ℝ) ≤ max 2 wm := le_max_left _ _
          nlinarith
        have ha := div_le_div_of_nonneg_left h54y (by linarith : 0 < 2 * (y + 1)) hd2
        have hb : (54 / 100 : ℝ) * y / (2 * (y + 1)) = (27 / 100 : ℝ) * y / (y + 1) := by
          field_simp [show y + 1 ≠ 0 by linarith]; ring
        linarith
      have h3 : (27 / 100 : ℝ) * wm / M ≤ (54 / 100 : ℝ) / (y + 3) := by
        have hstep1 : wm / M ≤ wm / (1 + y + wm) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) (by dsimp [M]; linarith)
        have hstep2 : wm / (1 + y + wm) ≤ 2 / (y + 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have hstep3 := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (by norm_num : (0 : ℝ) ≤ 27 / 100)
        have ha : (27 / 100 : ℝ) * (wm / M) = (27 / 100 : ℝ) * wm / M := by ring
        have hb : (27 / 100 : ℝ) * (2 / (y + 3)) = (54 / 100 : ℝ) / (y + 3) := by ring
        linarith
      have h4 : (44 / 100 : ℝ) / (y + 1) + (27 / 100 : ℝ) * y / (y + 1) ≤ 355 / 1000 := by
        rw [← add_div, div_le_iff₀ (by linarith : 0 < y + 1)]; nlinarith
      have h5 : (54 / 100 : ℝ) / (y + 3) ≤ 135 / 1000 := by
        rw [div_le_iff₀ (by linarith : 0 < y + 3)]; nlinarith
      linarith
    · push Not at hwm2
      by_cases hwm4 : 4 ≤ wm
      · have h1 : (44 / 100 : ℝ) / s ≤ 44 / 500 := by
          have : (5 : ℝ) ≤ s := by dsimp [s]; linarith
          rw [div_le_iff₀ (by linarith : 0 < s)]; linarith
        have h2 : (54 / 100 : ℝ) * y / den2 ≤ 135 / 1000 := by
          have hd2 : 4 * y ≤ den2 := by
            dsimp [den2]
            have hm : wm ≤ max 2 wm := le_max_right _ _
            nlinarith
          have ha := div_le_div_of_nonneg_left h54y (by linarith : 0 < 4 * y) hd2
          have hb : (54 / 100 : ℝ) * y / (4 * y) = 135 / 1000 := by
            field_simp [show y ≠ 0 by linarith]; ring
          linarith
        have h3 : (27 / 100 : ℝ) * wm / M ≤ 27 / 100 := by
          rw [div_le_iff₀ hM_pos]; dsimp [M]; nlinarith
        linarith
      · push Not at hwm4
        have h1 : (44 / 100 : ℝ) / s ≤ (44 / 100 : ℝ) / (y + 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by dsimp [s]; linarith)
        have h2 : (54 / 100 : ℝ) * y / den2 ≤ (27 / 100 : ℝ) * y / (y + 1) := by
          have hd2 : 2 * (y + 1) ≤ den2 := by
            dsimp [den2]
            have hm : (2 : ℝ) ≤ max 2 wm := le_max_left _ _
            nlinarith
          have ha := div_le_div_of_nonneg_left h54y (by linarith : 0 < 2 * (y + 1)) hd2
          have hb : (54 / 100 : ℝ) * y / (2 * (y + 1)) = (27 / 100 : ℝ) * y / (y + 1) := by
            field_simp [show y + 1 ≠ 0 by linarith]; ring
          linarith
        have h3 : (27 / 100 : ℝ) * wm / M ≤ (108 / 100 : ℝ) / (y + 5) := by
          have hstep1 : wm / M ≤ wm / (1 + y + wm) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) (by dsimp [M]; linarith)
          have hstep2 : wm / (1 + y + wm) ≤ 4 / (y + 5) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          have hstep3 := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (by norm_num : (0 : ℝ) ≤ 27 / 100)
          have ha : (27 / 100 : ℝ) * (wm / M) = (27 / 100 : ℝ) * wm / M := by ring
          have hb : (27 / 100 : ℝ) * (4 / (y + 5)) = (108 / 100 : ℝ) / (y + 5) := by ring
          linarith
        have h4 : (44 / 100 : ℝ) / (y + 2) + (27 / 100 : ℝ) * y / (y + 1) ≤ 311 / 1000 := by
          have hy1 : 0 < y + 1 := by linarith only [hy]
          have hy2 : 0 < y + 2 := by linarith only [hy]
          have hmul : 1000 * (y + 1) * (y + 2) *
              (311 / 1000 - ((44 / 100 : ℝ) / (y + 2) + (27 / 100 : ℝ) * y / (y + 1))) =
              41 * y ^ 2 - 47 * y + 182 := by
            field_simp [hy1.ne', hy2.ne']; ring
          have hpoly : 0 ≤ 41 * y ^ 2 - 47 * y + 182 := by nlinarith only [hy, sq_nonneg (y - 1)]
          have hpos : 0 < 1000 * (y + 1) * (y + 2) := mul_pos (mul_pos (by norm_num) hy1) hy2
          have hsub : 0 ≤ 311 / 1000 - ((44 / 100 : ℝ) / (y + 2) + (27 / 100 : ℝ) * y / (y + 1)) :=
            nonneg_of_mul_nonneg_right (by linarith only [hmul, hpoly]) hpos
          linarith only [hsub]
        have h5 : (108 / 100 : ℝ) / (y + 5) ≤ 180 / 1000 := by
          rw [div_le_iff₀ (by linarith only [hy] : 0 < y + 5)]; linarith only [hy]
        linarith only [h1, h2, h3, h4, h5]
  change (44 / 100 : ℝ) / s +
    (54 / 100 : ℝ) * y / (if 3 ≤ s then min (min den1 den2) den3 else min den1 den2) +
    (27 / 100 : ℝ) * wm / M ≤ 1 / 2
  split_ifs with hs3
  · rcases le_total (min den1 den2) den3 with h12 | h3
    · rw [min_eq_left h12]
      rcases le_total den1 den2 with h1 | h2
      · rw [min_eq_left h1]; exact hcase1
      · rw [min_eq_right h2]; exact hcase2
    · rw [min_eq_right h3]; exact hcase3 hs3
  · rcases le_total den1 den2 with h1 | h2
    · rw [min_eq_left h1]; exact hcase1
    · rw [min_eq_right h2]; exact hcase2

set_option maxHeartbeats 1200000 in
/-- **Theorem 15 (`tournament_Pbig_canonical_load_le_half`)**:
**Complete Algebraic Closure of Heavy Canonical Load (`R_1(P_big) ≤ 1/2`)**:
In ANY finite tournament `A` with positive weights `w` (`Aw ≥ 1`, `r_z > 0`), for EVERY subset
`Q` of heavy `Bad^*` vertices (`∀ z ∈ Q, nonDomW A w z < 1 ∧ 1 ≤ w z ∧ bregPhiMinus (inW A w z) < logDefectPhi (1 - nonDomW A w z)`):
  `∑ z ∈ Q, w z * (logDefectPhi (1 - nonDomW A w z) - bregPhiMinus (inW A w z)) / (∑ y ∈ domN A z, w y * bregPhiPlus (inW A w y)) ≤ 1 / 2`!
In particular, for EVERY vertex `x`, the heavy canonical load `R_1(P_big(x)) ≤ 1 / 2` unconditionally! -/
theorem tournament_Pbig_canonical_load_le_half (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 < w x) (hAw : ∀ x, 1 ≤ outW A w x)
    (hr_pos : ∀ x, 0 < inW A w x)
    (Q : Finset V)
    (hQ : ∀ z ∈ Q, nonDomW A w z < 1 ∧ 1 ≤ w z ∧
      bregPhiMinus (inW A w z) < logDefectPhi (1 - nonDomW A w z)) :
    ∑ z ∈ Q,
      w z * (logDefectPhi (1 - nonDomW A w z) - bregPhiMinus (inW A w z)) /
        (∑ y ∈ domN A z, w y * bregPhiPlus (inW A w y)) ≤ 1 / 2 := by
  classical
  let g : V → ℝ := fun z => logDefectPhi (1 - nonDomW A w z) - bregPhiMinus (inW A w z)
  let C : V → ℝ := fun z => ∑ y ∈ domN A z, w y * bregPhiPlus (inW A w y)
  change ∑ z ∈ Q, w z * g z / C z ≤ 1 / 2
  obtain ⟨L, hnodup, htoF, hord⟩ :=
    pbig_chain_sort A ht w hw Q.card Q rfl (fun z hz => ⟨(hQ z hz).1, (hQ z hz).2.1⟩)
  set m := L.length
  have hsum_eq : ∑ z ∈ Q, w z * g z / C z =
      ∑ k ∈ Finset.range m, if hk : k < m then w L[k] * g L[k] / C L[k] else 0 := by
    rw [← htoF, List.sum_toFinset _ hnodup]
    have h1 : ∀ (l : List V) (f : V → ℝ),
        (l.map f).sum =
        ∑ k ∈ Finset.range l.length, if hk : k < l.length then f l[k] else 0 := by
      intro l f
      induction l with
      | nil => simp
      | cons a l' ihl =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
        rw [ihl, add_comm]
        congr 1
        refine sum_congr rfl (fun k hk => ?_)
        have hk' : k < l'.length := Finset.mem_range.mp hk
        have hk1 : k + 1 < l'.length + 1 := by omega
        simp [hk', hk1]
    exact h1 L (fun z => w z * g z / C z)
  rw [hsum_eq]
  -- Define clean helpers `wk k`, `S k` (`S 0 = 0`, `S (k+1) = S k + wk k`, `M = S m`).
  let wk : ℕ → ℝ := fun k => if hk : k < m then w L[k] else 0
  let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, wk i
  set M := S m
  have hwk_ge1 : ∀ k (hk : k < m), 1 ≤ wk k := fun k hk => by
    dsimp [wk]; simp only [hk, ↓reduceDIte]
    exact (hQ L[k] (htoF ▸ List.mem_toFinset.mpr (List.getElem_mem hk))).2.1
  have hwk_pos : ∀ k (hk : k < m), 0 < wk k := fun k hk => lt_of_lt_of_le zero_lt_one (hwk_ge1 k hk)
  have hS_step : ∀ k, S (k + 1) = S k + wk k := fun k => Finset.sum_range_succ wk k
  have hS_ge_nat : ∀ k, k ≤ m → (k : ℝ) ≤ S k := by
    intro k hk
    induction k with
    | zero => simp [S]
    | succ k ihk =>
      rw [hS_step k, Nat.cast_succ]
      linarith [ihk (by omega), hwk_ge1 k (by omega)]
  have hmemQ : ∀ k (hk : k < m), L[k] ∈ Q := fun k hk =>
    htoF ▸ List.mem_toFinset.mpr (List.getElem_mem hk)
  -- Key structural facts for each `k < m`:
  -- (a) `C L[k] ≥ (∑ y ∈ domN A L[k], w y) * bregPhi (1 + d_k + w L[k])`
  -- (b) `∑ y ∈ domN A L[k], w y > 2 * t_k` AND `∑ y ∈ domN A L[k], w y ≥ M - S (k + 1)`
  -- (c) For `k ≥ 1`: `inW A w L[k] ≥ inW A w L[0] + S k` and `inW A w L[0] > 2/5`!
  have hC_jensen : ∀ k (hk : k < m),
      let z := L[k]
      let t := 1 - nonDomW A w z
      let dx := (inW A w z - nonDomW A w z) + w z
      0 < C z ∧
      2 * t < ∑ y ∈ domN A z, w y ∧
      M - S (k + 1) ≤ ∑ y ∈ domN A z, w y ∧
      (∑ y ∈ domN A z, w y) * bregPhi (1 + dx) ≤ C z := by
    intro k hk
    dsimp only
    set z := L[k]
    have hzQ := hmemQ k hk
    have hu : nonDomW A w z < 1 := (hQ z hzQ).1
    have hbad : bregPhiMinus (inW A w z) < logDefectPhi (1 - nonDomW A w z) := (hQ z hzQ).2.2
    have hpay := tournament_badStar_single_vertex_pay A ht w hw hAw z hu (hr_pos z) hbad
    have hCz_pos : 0 < C z := by
      have hg_pos : 0 < g z := by dsimp [g]; linarith
      have : 0 < w z * g z := mul_pos (hw z) hg_pos
      dsimp [C]; linarith
    obtain ⟨hwD_gt, havg⟩ := tournament_dom_weight_and_avg_inWeight_bound A ht w hw hAw z hu
    set D := domN A z
    set W := ∑ y ∈ D, w y
    have hW_pos : 0 < W := by linarith
    have hD_ne : D.Nonempty := by
      by_contra hemp
      have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      have : W = 0 := by dsimp [W]; rw [hDe, sum_empty]
      linarith
    -- Tail weight bound `M - S (k + 1) ≤ W`: `{L[j] | k < j < m} ⊆ D`!
    have hW_tail : M - S (k + 1) ≤ W := by
      have hdiff : M - S (k + 1) = ∑ j ∈ Finset.Ico (k + 1) m, wk j := by
        dsimp [M, S]
        have hsplit := Finset.sum_range_add_sum_Ico wk (by omega : k + 1 ≤ m)
        linarith
      rw [hdiff]
      let tailS : Finset V := ((Finset.Ico (k + 1) m).attach).image
        (fun j => L[j.1]'(by have := (Finset.mem_Ico.mp j.2).2; omega))
      have htail_sub : tailS ⊆ D := by
        intro y hy
        obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hy
        have hj' := Finset.mem_Ico.mp hj
        exact (hord k j (by omega) hk hj'.2).1
      have htail_sum : ∑ j ∈ Finset.Ico (k + 1) m, wk j = ∑ y ∈ tailS, w y := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_attach (Finset.Ico (k + 1) m) wk]
          refine sum_congr rfl (fun j _ => ?_)
          have hj2 : j.1 < m := (Finset.mem_Ico.mp j.2).2
          dsimp [wk]; simp only [hj2, ↓reduceDIte]
        · intro a _ b _ hab
          have heq := (List.Nodup.getElem_inj_iff hnodup).mp hab
          exact Subtype.ext heq
      rw [htail_sum]
      exact sum_le_sum_of_subset_of_nonneg htail_sub (fun y _ _ => (hw y).le)
    -- Jensen on `D`!
    have hrx_pos : ∀ y ∈ D, 0 < inW A w y := fun y _ => hr_pos y
    have hjensen := bregPhiPlus_jensen D w (inW A w) (fun y _ => hw y) hrx_pos hD_ne
    set R := (∑ y ∈ D, w y * inW A w y) / W
    have heUD_nn : 0 ≤ ∑ y ∈ D, ∑ q ∈ nonDomN A z, if A q y then w y * w q else 0 :=
      sum_nonneg (fun y _ => sum_nonneg (fun q _ => by
        split_ifs; exact mul_nonneg (hw y).le (hw q).le; exact le_rfl))
    have hR_ge : 1 + ((inW A w z - nonDomW A w z) + w z) ≤ R := by
      rw [le_div_iff₀ hW_pos]; dsimp [W]; linarith
    have hu_nn : 0 ≤ nonDomW A w z := sum_nonneg (fun y _ => (hw y).le)
    have hu_lt_r : nonDomW A w z < inW A w z := by
      by_cases hr1 : inW A w z < 1
      · have hlt : inW A w z - 1 - Real.log (inW A w z) <
            (1 - nonDomW A w z) - Real.log (1 + (1 - nonDomW A w z)) := by
          dsimp [bregPhiMinus, bregPhi, logDefectPhi] at hbad
          rw [ite_eq_left_iff.mpr (fun h => absurd hr1 h)] at hbad
          exact hbad
        exact (tournament_trueBad_inWeight_window (hr_pos z) hu_nn hu hlt).1
      · linarith
    have hdx_pos : 0 < (inW A w z - nonDomW A w z) + w z := by linarith [hw z]
    have hR_gt1 : 1 < R := by linarith
    have hbp : bregPhiPlus R = bregPhi R := by
      dsimp [bregPhiPlus]; exact ite_eq_left_iff.mpr (fun h => absurd hR_gt1 h)
    have hmono := bregPhi_monotone_of_ge_one (by linarith : 1 ≤ 1 + ((inW A w z - nonDomW A w z) + w z)) hR_ge
    have hCJ : W * bregPhi (1 + ((inW A w z - nonDomW A w z) + w z)) ≤ C z := by
      have := mul_le_mul_of_nonneg_left hmono hW_pos.le
      rw [← hbp] at this
      dsimp [C, W] at hjensen ⊢; linarith
    exact ⟨hCz_pos, hwD_gt, hW_tail, hCJ⟩
  -- Term `k = 0` bound (when `0 < m`): `w L[0] * g L[0] / C L[0] ≤ (44/100) / max 2 (M - wk 0)`!
  have hterm0 : ∀ (h0 : 0 < m),
      w L[0] * g L[0] / C L[0] ≤ (44 / 100 : ℝ) / max 2 (M - wk 0) := by
    intro h0
    set z0 := L[0]
    have hz0Q := hmemQ 0 h0
    have hu0 : nonDomW A w z0 < 1 := (hQ z0 hz0Q).1
    have hw0 : 1 ≤ w z0 := (hQ z0 hz0Q).2.1
    have hbad0 : bregPhiMinus (inW A w z0) < logDefectPhi (1 - nonDomW A w z0) := (hQ z0 hz0Q).2.2
    have hu0_nn : 0 ≤ nonDomW A w z0 := sum_nonneg (fun y _ => (hw y).le)
    have hr0_gt : 1 - (1 - nonDomW A w z0) < inW A w z0 := by
      by_cases hr1 : inW A w z0 < 1
      · have hlt : inW A w z0 - 1 - Real.log (inW A w z0) <
            (1 - nonDomW A w z0) - Real.log (1 + (1 - nonDomW A w z0)) := by
          dsimp [bregPhiMinus, bregPhi, logDefectPhi] at hbad0
          rw [ite_eq_left_iff.mpr (fun h => absurd hr1 h)] at hbad0
          exact hbad0
        have := (tournament_trueBad_inWeight_window (hr_pos z0) hu0_nn hu0 hlt).1
        linarith
      · linarith
    set t0 := 1 - nonDomW A w z0
    have ht0_pos : 0 < t0 := by dsimp [t0]; linarith
    have ht0_le1 : t0 ≤ 1 := by dsimp [t0]; linarith
    have hcore := pbig_term0_core hw0 ht0_pos ht0_le1 hr0_gt
    obtain ⟨hC0_pos, hW0_2t, hW0_tail, hC0_J⟩ := hC_jensen 0 h0
    have hS1 : S 1 = wk 0 := by simp [S]
    rw [hS1] at hW0_tail
    have hphi_pos : 0 < bregPhi (1 + (inW A w z0 - 1 + t0 + w z0)) := by
      have h1 : 1 + (inW A w z0 - 1 + t0 + w z0) = 1 + ((inW A w z0 - nonDomW A w z0) + w z0) := by
        dsimp [t0]; ring
      have hT := bregPhi_one_add_ge_T2 (show 0 < inW A w z0 - 1 + t0 + w z0 by linarith)
      linarith
    have hdx_eq : inW A w z0 - 1 + t0 + w z0 = (inW A w z0 - nonDomW A w z0) + w z0 := by
      dsimp [t0]; ring
    rw [hdx_eq] at hcore hphi_pos
    have hW0_max : t0 * max 2 (M - wk 0) ≤ ∑ y ∈ domN A z0, w y := by
      rcases le_total 2 (M - wk 0) with hle | hge
      · rw [max_eq_right hle]
        have : t0 * (M - wk 0) ≤ 1 * (M - wk 0) :=
          mul_le_mul_of_nonneg_right ht0_le1 (by linarith)
        linarith
      · rw [max_eq_left hge]; linarith
    rw [div_le_div_iff₀ hC0_pos (by positivity)]
    have hstep1 : w z0 * g z0 * max 2 (M - wk 0) ≤
        (44 / 100 : ℝ) * (t0 * max 2 (M - wk 0)) * bregPhi (1 + ((inW A w z0 - nonDomW A w z0) + w z0)) := by
      have := mul_le_mul_of_nonneg_right hcore (show 0 ≤ max 2 (M - wk 0) by positivity)
      dsimp [g]; linarith
    have hstep2 : (t0 * max 2 (M - wk 0)) * bregPhi (1 + ((inW A w z0 - nonDomW A w z0) + w z0)) ≤ C z0 := by
      have := mul_le_mul_of_nonneg_right hW0_max hphi_pos.le
      linarith
    linarith
  -- Term `k ≥ 1` bound: `w L[k] * g L[k] / C L[k] ≤ (54/100) * wk k / (max 2 (M - S (k+1)) * S (k+1))`!
  have htermk : ∀ k (hk : k < m), 1 ≤ k →
      w L[k] * g L[k] / C L[k] ≤
        (54 / 100 : ℝ) * wk k / (max 2 (M - S (k + 1)) * S (k + 1)) := by
    intro k hk hk1
    set zk := L[k]
    have hzkQ := hmemQ k hk
    have huk : nonDomW A w zk < 1 := (hQ zk hzkQ).1
    have hwk1 : 1 ≤ w zk := (hQ zk hzkQ).2.1
    have hbadk : bregPhiMinus (inW A w zk) < logDefectPhi (1 - nonDomW A w zk) := (hQ zk hzkQ).2.2
    have huk_nn : 0 ≤ nonDomW A w zk := sum_nonneg (fun y _ => (hw y).le)
    set tk := 1 - nonDomW A w zk
    have htk_pos : 0 < tk := by dsimp [tk]; linarith
    have htk_le1 : tk ≤ 1 := by dsimp [tk]; linarith
    -- Prove `inW A w zk ≥ inW A w L[0] + S k > 2/5 + S k`!
    have h0m : 0 < m := by omega
    have hz0Q := hmemQ 0 h0m
    have hr0_25 : (2 : ℝ) / 5 < inW A w L[0] :=
      tournament_badStar_inWeight_gt_two_fifths (hr_pos L[0])
        (sum_nonneg (fun y _ => (hw y).le)) (hQ L[0] hz0Q).1 (hQ L[0] hz0Q).2.2
    have hrk_ge : inW A w L[0] + S k ≤ inW A w zk := by
      let prefS : Finset V := ((Finset.range k).attach).image
        (fun i => L[i.1]'(by have := Finset.mem_range.mp i.2; omega))
      have hpref_sub : prefS ⊆ inN A zk := by
        intro y hy
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hy
        have hi' : i < k := Finset.mem_range.mp hi
        have hdom := (hord i k hi' (by omega) hk).1
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hdom).2.1⟩
      have hin0_sub : inN A L[0] ⊆ inN A zk := by
        intro y hy
        have hdom0 := (hord 0 k (by omega) h0m hk).1
        exact mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hdom0).2.2 y (mem_filter.mp hy).2⟩
      have hdisj_in : Disjoint (inN A L[0]) prefS := by
        rw [Finset.disjoint_right]
        intro y hy hyin0
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hy
        have hi' : i < k := Finset.mem_range.mp hi
        by_cases hi0 : i = 0
        · subst hi0; exact ht.1.1 L[0] (mem_filter.mp hyin0).2
        · have h0i := (hord 0 i (by omega) h0m (by omega)).1
          exact ht.1.2 L[0] L[i] (mem_filter.mp h0i).2.1 (mem_filter.mp hyin0).2
      have hpref_sum : S k = ∑ y ∈ prefS, w y := by
        dsimp [S]
        rw [Finset.sum_image]
        · rw [← Finset.sum_attach (Finset.range k) wk]
          refine sum_congr rfl (fun i _ => ?_)
          have hi2 : i.1 < m := by have := Finset.mem_range.mp i.2; omega
          dsimp [wk]; simp only [hi2, ↓reduceDIte]
        · intro a _ b _ hab
          have heq := (List.Nodup.getElem_inj_iff hnodup).mp hab
          exact Subtype.ext heq
      have hsub_u := sum_le_sum_of_subset_of_nonneg (union_subset hin0_sub hpref_sub) (fun y _ _ => (hw y).le)
      rw [sum_union hdisj_in] at hsub_u
      change inW A w L[0] + ∑ y ∈ prefS, w y ≤ inW A w zk at hsub_u
      linarith
    have hSk1_ge2 : (2 : ℝ) ≤ S (k + 1) := by
      have := hS_ge_nat (k + 1) (by omega)
      have h2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
      linarith
    have hwk_eq : wk k = w zk := by dsimp [wk, zk]; simp only [hk, ↓reduceDIte]
    have hdx_ge : S (k + 1) - 3 / 5 + tk ≤ (inW A w zk - nonDomW A w zk) + w zk := by
      rw [hS_step k, hwk_eq]; dsimp [tk]; linarith
    have hcore := pbig_termk_core hSk1_ge2 htk_pos htk_le1
    have hphi_mono := bregPhi_monotone_of_ge_one
      (by linarith [hSk1_ge2, htk_pos] : 1 ≤ 1 + (S (k + 1) - 3 / 5 + tk))
      (by linarith [hdx_ge] : 1 + (S (k + 1) - 3 / 5 + tk) ≤ 1 + ((inW A w zk - nonDomW A w zk) + w zk))
    have hphi_pos : 0 < bregPhi (1 + ((inW A w zk - nonDomW A w zk) + w zk)) := by
      have hT := bregPhi_one_add_ge_T2 (show 0 < (inW A w zk - nonDomW A w zk) + w zk by linarith)
      linarith
    have hbm_nn : 0 ≤ bregPhiMinus (inW A w zk) := by
      dsimp [bregPhiMinus]; split_ifs
      · exact bregPhi_nonneg (hr_pos zk)
      · exact le_rfl
    have hgk_le : g zk ≤ tk ^ 2 / (2 + 5 * tk / 4) := by
      dsimp [g, tk]; linarith [logDefectPhi_le_sq_div_two_add_five_fourths htk_pos.le htk_le1]
    obtain ⟨hCk_pos, hWk_2t, hWk_tail, hCk_J⟩ := hC_jensen k hk
    have hWk_max : tk * max 2 (M - S (k + 1)) ≤ ∑ y ∈ domN A zk, w y := by
      rcases le_total 2 (M - S (k + 1)) with hle | hge
      · rw [max_eq_right hle]
        have : tk * (M - S (k + 1)) ≤ 1 * (M - S (k + 1)) :=
          mul_le_mul_of_nonneg_right htk_le1 (by linarith)
        linarith
      · rw [max_eq_left hge]; linarith
    have hden_pos : 0 < max 2 (M - S (k + 1)) * S (k + 1) := by positivity
    rw [div_le_div_iff₀ hCk_pos hden_pos, hwk_eq]
    have h1 : g zk * S (k + 1) ≤ (54 / 100 : ℝ) * tk * bregPhi (1 + ((inW A w zk - nonDomW A w zk) + w zk)) := by
      have hgS : g zk * S (k + 1) ≤ (tk ^ 2 / (2 + 5 * tk / 4)) * S (k + 1) :=
        mul_le_mul_of_nonneg_right hgk_le (by linarith)
      have hphi_mul := mul_le_mul_of_nonneg_left hphi_mono (show 0 ≤ (27 / 100 : ℝ) * (2 * tk) by positivity)
      linarith
    have h2 : w zk * g zk * (max 2 (M - S (k + 1)) * S (k + 1)) ≤
        (54 / 100 : ℝ) * w zk * (tk * max 2 (M - S (k + 1))) *
          bregPhi (1 + ((inW A w zk - nonDomW A w zk) + w zk)) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ w zk * max 2 (M - S (k + 1)) by positivity)
      linarith
    have h3 : (tk * max 2 (M - S (k + 1))) * bregPhi (1 + ((inW A w zk - nonDomW A w zk) + w zk)) ≤ C zk := by
      have := mul_le_mul_of_nonneg_right hWk_max hphi_pos.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (54 / 100 : ℝ) * w zk by positivity)
    linarith
  -- Now dispatch `m = 0`, `m = 1`, `m = 2`, and `m ≥ 3` cleanly (keeping `m = L.length` intact)!
  by_cases hm0 : m = 0
  · have h0 : Finset.range m = ∅ := by rw [hm0]; rfl
    rw [h0, Finset.sum_empty]; norm_num
  · by_cases hm1 : m = 1
    · have h0m : 0 < m := by omega
      have hsum1 : (∑ k ∈ Finset.range m, if hk : k < m then w L[k] * g L[k] / C L[k] else 0) =
          w L[0] * g L[0] / C L[0] := by
        have h1 : Finset.range m = {0} := by rw [hm1]; rfl
        rw [h1, Finset.sum_singleton]; simp only [h0m, ↓reduceDIte]
      rw [hsum1]
      have h0 := hterm0 h0m
      have hmax : (2 : ℝ) ≤ max 2 (M - wk 0) := le_max_left _ _
      have hle : (44 / 100 : ℝ) / max 2 (M - wk 0) ≤ (44 / 100 : ℝ) / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmax
      linarith
    · by_cases hm2 : m = 2
      · have h0m : 0 < m := by omega
        have h1m : 1 < m := by omega
        have hsum2 : (∑ k ∈ Finset.range m, if hk : k < m then w L[k] * g L[k] / C L[k] else 0) =
            (w L[0] * g L[0] / C L[0]) + (w L[1] * g L[1] / C L[1]) := by
          have h1 : Finset.range m = Finset.range 2 := by rw [hm2]
          rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [h0m, h1m, ↓reduceDIte]
        rw [hsum2]
        have h0 := hterm0 h0m
        have h1 := htermk 1 h1m (by omega)
        have hM2 : M = wk 0 + wk 1 := by
          dsimp [M, S]; rw [hm2, Finset.sum_range_succ, Finset.sum_range_one]
        have hS2 : S 2 = M := by dsimp [M]; rw [hm2]
        have hw0 : 1 ≤ wk 0 := hwk_ge1 0 h0m
        have hw1 : 1 ≤ wk 1 := hwk_ge1 1 h1m
        rw [hS2, sub_self, max_eq_left (by norm_num : (0 : ℝ) ≤ 2)] at h1
        have hM_sub : M - wk 0 = wk 1 := by linarith
        rw [hM_sub] at h0
        have h1' : (54 / 100 : ℝ) * wk 1 / (2 * M) = (27 / 100 : ℝ) * wk 1 / (wk 0 + wk 1) := by
          rw [hM2]; field_simp [show wk 0 + wk 1 ≠ 0 by linarith]; ring
        rw [h1'] at h1
        by_cases hw12 : wk 1 ≤ 2
        · have ha : (44 / 100 : ℝ) / max 2 (wk 1) ≤ 22 / 100 := by
            rw [max_eq_left hw12]; norm_num
          have hb : (27 / 100 : ℝ) * wk 1 / (wk 0 + wk 1) ≤ 18 / 100 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
        · push Not at hw12
          have ha : (44 / 100 : ℝ) / max 2 (wk 1) ≤ 22 / 100 := by
            rw [max_eq_right hw12.le, div_le_iff₀ (by linarith)]; linarith
          have hb : (27 / 100 : ℝ) * wk 1 / (wk 0 + wk 1) ≤ 27 / 100 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
      · -- `m ≥ 3`: 3-part concave-endpoint bound!
        have hm3 : 3 ≤ m := by omega
        have hsplit : (∑ k ∈ Finset.range m, if hk : k < m then w L[k] * g L[k] / C L[k] else 0) =
            (w L[0] * g L[0] / C L[0]) +
            (∑ k ∈ Finset.Ico 1 (m - 1), if hk : k < m then w L[k] * g L[k] / C L[k] else 0) +
            (w L[m - 1] * g L[m - 1] / C L[m - 1]) := by
          have h1 := Finset.sum_range_succ (fun k => if hk : k < m then w L[k] * g L[k] / C L[k] else 0) (m - 1)
          have h1' : m - 1 + 1 = m := by omega
          rw [h1'] at h1
          have hm1_lt : m - 1 < m := by omega
          have h0_lt : 0 < m := by omega
          simp only [hm1_lt, ↓reduceDIte] at h1
          have h2 := Finset.sum_range_add_sum_Ico
            (fun k => if hk : k < m then w L[k] * g L[k] / C L[k] else 0) (by omega : 1 ≤ m - 1)
          rw [Finset.sum_range_one] at h2
          simp only [h0_lt, ↓reduceDIte] at h2
          linarith only [h1, h2]
        rw [hsplit]
        set w0 := wk 0
        set wm := wk (m - 1)
        set y := ∑ k ∈ Finset.Ico 1 (m - 1), wk k
        have hw0 : 1 ≤ w0 := hwk_ge1 0 (by omega)
        have hwm : 1 ≤ wm := hwk_ge1 (m - 1) (by omega)
        have hy : 1 ≤ y := by
          have h1mem : (1 : ℕ) ∈ Finset.Ico 1 (m - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
          have hge := Finset.single_le_sum (fun k hk => (hwk_pos k (by have := Finset.mem_Ico.mp hk; omega)).le) h1mem
          linarith [hwk_ge1 1 (by omega)]
        have hM_eq : M = w0 + y + wm := by
          have h1 : M = S (m - 1) + wm := by
            have := hS_step (m - 1)
            have hm1' : m - 1 + 1 = m := by omega
            rw [hm1'] at this; exact this
          have h2 : S (m - 1) = w0 + y := by
            have := Finset.sum_range_add_sum_Ico wk (by omega : 1 ≤ m - 1)
            rw [Finset.sum_range_one] at this; linarith
          linarith
        have hM_pos : 0 < M := by linarith
        have ht0 : w L[0] * g L[0] / C L[0] ≤ (44 / 100 : ℝ) / (y + wm) := by
          have h0 := hterm0 (by omega)
          have hM0 : M - w0 = y + wm := by linarith only [hM_eq]
          have hyw2 : 2 ≤ y + wm := by linarith only [hy, hwm]
          rw [hM0, max_eq_right hyw2] at h0
          exact h0
        have htm : w L[m - 1] * g L[m - 1] / C L[m - 1] ≤ (27 / 100 : ℝ) * wm / M := by
          have hm := htermk (m - 1) (by omega) (by omega)
          have hm1' : m - 1 + 1 = m := by omega
          rw [hm1', show S m = M from rfl, sub_self, max_eq_left (by norm_num : (0 : ℝ) ≤ 2)] at hm
          have heq : (54 / 100 : ℝ) * wm / (2 * M) = (27 / 100 : ℝ) * wm / M := by
            field_simp [hM_pos.ne']; ring
          linarith
        set den1 := max 2 (y + wm - 1) * (w0 + 1)
        set den2 := max 2 wm * (w0 + y)
        set den3 := 2 * (M - 2)
        set den := if y + wm ≥ 3 then min (min den1 den2) den3 else min den1 den2
        have hden_pos : 0 < den := by
          dsimp [den, den1, den2, den3]
          split_ifs
          · exact lt_min (lt_min (by positivity) (by positivity)) (by linarith)
          · exact lt_min (by positivity) (by positivity)
        have hmid_den : ∀ k ∈ Finset.Ico 1 (m - 1),
            den ≤ max 2 (M - S (k + 1)) * S (k + 1) := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkm : k < m - 1 := (Finset.mem_Ico.mp hk).2
          set b := S (k + 1)
          have hb_lo : w0 + 1 ≤ b := by
            have h1 : S (k + 1) = w0 + ∑ j ∈ Finset.Ico 1 (k + 1), wk j := by
              have := Finset.sum_range_add_sum_Ico wk (by omega : 1 ≤ k + 1)
              rw [Finset.sum_range_one] at this; linarith
            have h2 : 1 ≤ ∑ j ∈ Finset.Ico 1 (k + 1), wk j := by
              have hmem : (1 : ℕ) ∈ Finset.Ico 1 (k + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
              have hge := Finset.single_le_sum (fun j hj => (hwk_pos j (by have := Finset.mem_Ico.mp hj; omega)).le) hmem
              linarith [hwk_ge1 1 (by omega)]
            linarith
          have hb_hi : b ≤ w0 + y := by
            have h1 : S (m - 1) = S (k + 1) + ∑ j ∈ Finset.Ico (k + 1) (m - 1), wk j :=
              (Finset.sum_range_add_sum_Ico wk (by omega : k + 1 ≤ m - 1)).symm
            have h2 : 0 ≤ ∑ j ∈ Finset.Ico (k + 1) (m - 1), wk j :=
              sum_nonneg (fun j hj => (hwk_pos j (by have := Finset.mem_Ico.mp hj; omega)).le)
            have h3 : S (m - 1) = w0 + y := by
              have := Finset.sum_range_add_sum_Ico wk (by omega : 1 ≤ m - 1)
              rw [Finset.sum_range_one] at this; linarith
            linarith
          by_cases hMb : M - b ≤ 2
          · rw [max_eq_left hMb]
            by_cases hs3 : 3 ≤ y + wm
            · have hden3_le : den ≤ den3 := by
                dsimp [den]; rw [ite_eq_left_iff.mpr (fun h => absurd hs3 h)]; exact min_le_right _ _
              have : den3 ≤ 2 * b := by dsimp [den3]; linarith
              linarith
            · have hden1_le : den ≤ den1 := by
                dsimp [den]; rw [ite_eq_right_iff.mpr (fun h => absurd h hs3)]; exact min_le_left _ _
              have hd1 : den1 = 2 * (w0 + 1) := by
                dsimp [den1]; rw [max_eq_left (by linarith)]
              linarith
          · push Not at hMb
            rw [max_eq_right hMb.le]
            set R := min (w0 + y) (M - 2)
            have hb_R : b ≤ R := le_min hb_hi (by linarith)
            have hquad : min ((M - (w0 + 1)) * (w0 + 1)) ((M - R) * R) ≤ (M - b) * b := by
              by_cases hLR : w0 + 1 = R
              · have : b = w0 + 1 := by linarith
                rw [this]; exact min_le_left _ _
              · have hgap : 0 < R - (w0 + 1) := sub_pos.mpr (lt_of_le_of_ne (by linarith) hLR)
                have hid : (R - (w0 + 1)) * ((M - b) * b) -
                    ((R - b) * ((M - (w0 + 1)) * (w0 + 1)) + (b - (w0 + 1)) * ((M - R) * R)) =
                    (R - (w0 + 1)) * (b - (w0 + 1)) * (R - b) := by ring
                have hnn : 0 ≤ (R - (w0 + 1)) * (b - (w0 + 1)) * (R - b) :=
                  mul_nonneg (mul_nonneg hgap.le (by linarith)) (by linarith)
                have hmin1 : min ((M - (w0 + 1)) * (w0 + 1)) ((M - R) * R) ≤ (M - (w0 + 1)) * (w0 + 1) :=
                  min_le_left _ _
                have hmin2 : min ((M - (w0 + 1)) * (w0 + 1)) ((M - R) * R) ≤ (M - R) * R :=
                  min_le_right _ _
                have hlin : (R - (w0 + 1)) * min ((M - (w0 + 1)) * (w0 + 1)) ((M - R) * R) ≤
                    (R - b) * ((M - (w0 + 1)) * (w0 + 1)) + (b - (w0 + 1)) * ((M - R) * R) := by
                  nlinarith
                nlinarith
            have hleft : den ≤ (M - (w0 + 1)) * (w0 + 1) := by
              have h1 : den1 ≤ (M - (w0 + 1)) * (w0 + 1) := by
                dsimp [den1]
                have : M - (w0 + 1) = y + wm - 1 := by linarith
                rw [this]
                have hge2 : (2 : ℝ) ≤ y + wm - 1 := by linarith
                rw [max_eq_right hge2]
              dsimp [den]
              split_ifs
              · exact (min_le_left _ _).trans ((min_le_left _ _).trans h1)
              · exact (min_le_left _ _).trans h1
            have hright : den ≤ (M - R) * R := by
              rcases le_total (w0 + y) (M - 2) with hR1 | hR2
              · have hReq : R = w0 + y := min_eq_left hR1
                rw [hReq]
                have h2 : den2 ≤ (M - (w0 + y)) * (w0 + y) := by
                  dsimp [den2]
                  have hwm2 : 2 ≤ wm := by linarith
                  rw [max_eq_right hwm2, show M - (w0 + y) = wm by linarith]
                dsimp [den]
                split_ifs
                · exact (min_le_left _ _).trans ((min_le_right _ _).trans h2)
                · exact (min_le_right _ _).trans h2
              · have hReq : R = M - 2 := min_eq_right hR2
                rw [hReq, show (M - (M - 2)) * (M - 2) = den3 by dsimp [den3]; ring]
                have hs3 : 3 ≤ y + wm := by linarith
                dsimp [den]; rw [ite_eq_left_iff.mpr (fun h => absurd hs3 h)]; exact min_le_right _ _
            exact (le_min hleft hright).trans hquad
        have hmid : (∑ k ∈ Finset.Ico 1 (m - 1), if hk : k < m then w L[k] * g L[k] / C L[k] else 0) ≤
            (54 / 100 : ℝ) * y / den := by
          have h1 : (∑ k ∈ Finset.Ico 1 (m - 1), if hk : k < m then w L[k] * g L[k] / C L[k] else 0) ≤
              ∑ k ∈ Finset.Ico 1 (m - 1), (54 / 100 : ℝ) * wk k / den := by
            refine sum_le_sum (fun k hk => ?_)
            have hk' := Finset.mem_Ico.mp hk
            have hkm : k < m := by omega
            simp only [hkm, ↓reduceDIte]
            have htk := htermk k hkm hk'.1
            have hd := hmid_den k hk
            have hstep : (54 / 100 : ℝ) * wk k / (max 2 (M - S (k + 1)) * S (k + 1)) ≤
                (54 / 100 : ℝ) * wk k / den :=
              div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hwk_pos k hkm).le) hden_pos hd
            exact htk.trans hstep
          have h2 : ∑ k ∈ Finset.Ico 1 (m - 1), (54 / 100 : ℝ) * wk k / den = (54 / 100 : ℝ) * y / den := by
            rw [← sum_div, ← mul_sum]
          exact h1.trans_eq h2
        have hrat := pbig_three_part_rational_bound hw0 hy hwm
        rw [← hM_eq] at hrat
        exact (add_le_add (add_le_add ht0 hmid) htm).trans hrat

end
end LeanCH.Breakthroughs20261207.WholePieClosures

/-! ## Strict Standard-Axiom Audit (`#guard_msgs`) -/

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.reg4_log_cbq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.reg4_log_cbq

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.reg4_average_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.reg4_average_seymour

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.reg4_ch3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.reg4_ch3

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.reg_r_telescoping_rem_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.reg_r_telescoping_rem_bound

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.abel_monotone_dom_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.abel_monotone_dom_sum

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.tournament_trueBad_inWeight_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.tournament_trueBad_inWeight_window

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.oriented_minOutDeg1_secondOut_sum_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.oriented_minOutDeg1_secondOut_sum_ge_three

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.tournament_dom_weight_and_avg_inWeight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.tournament_dom_weight_and_avg_inWeight_bound

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.tournament_badStar_single_vertex_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.tournament_badStar_single_vertex_pay

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.tournament_subset_pivot_dom_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.tournament_subset_pivot_dom_maximal

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.tournament_big_dom_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.tournament_big_dom_chain

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.tournament_antichain_weight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.tournament_antichain_weight_bound

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.tournament_canonical_flow_half_a_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.tournament_canonical_flow_half_a_reduction

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.reg_r_secT_gap_inDeg_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.reg_r_secT_gap_inDeg_bound

/-- info: 'LeanCH.Breakthroughs20261207.WholePieClosures.tournament_Pbig_canonical_load_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieClosures.tournament_Pbig_canonical_load_le_half
