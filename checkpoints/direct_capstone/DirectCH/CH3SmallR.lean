import OAI.Combinatorics.SecondNeighborhood.Main
import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions

/-! # Direct Capstone §4.3: Unconditional Literal `CH(3)` for All `1 ≤ r ≤ 8` (`n ≤ 24`)

Self-contained unconditional proof of literal `CH(3)` for every `1 ≤ r ≤ 8`
(`n ≤ 24`) together with the universal `Z₀`-layer cardinality bound.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 23: Unconditional Literal `CH(3)` for All `1 ≤ r ≤ 8` (`n ≤ 24`) and Universal `Z₀`-Layer Bound -/

namespace CH3SmallR

open OAI.SeymourSecondNeighborhood

section Core

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Number of arcs from `A` to `B`. -/
def arcCount (D : V → V → Prop) [DecidableRel D] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (outN D u ∩ B).card

/-- Exact second out-neighbors of `x` within a subset `S`. -/
def secondIn (D : V → V → Prop) [DecidableRel D] (S : Finset V) (x : V) : Finset V :=
  S.filter (fun w => w ≠ x ∧ ¬ D x w ∧ ∃ u ∈ S, D x u ∧ D u w)

lemma arcCount_eq_sum_inN (D : V → V → Prop) [DecidableRel D] (A B : Finset V) :
    arcCount D A B = ∑ v ∈ B, (inN D v ∩ A).card := by
  unfold arcCount
  have h1 : ∀ u, (outN D u ∩ B).card = ∑ v ∈ B, if D u v then 1 else 0 := by
    intro u
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext v; simp [mem_outN, and_comm]
  have h2 : ∀ v, (inN D v ∩ A).card = ∑ u ∈ A, if D u v then 1 else 0 := by
    intro v
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext u; simp [mem_inN, and_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

lemma sum_outN_eq_sum_inN (D : V → V → Prop) [DecidableRel D] :
    ∑ u : V, (outN D u).card = ∑ v : V, (inN D v).card := by
  have h := arcCount_eq_sum_inN D univ univ
  simpa [arcCount] using h

lemma arcCount_le_mul (D : V → V → Prop) [DecidableRel D] (A B : Finset V) :
    arcCount D A B ≤ A.card * B.card := by
  unfold arcCount
  calc
    ∑ u ∈ A, (outN D u ∩ B).card ≤ ∑ _u ∈ A, B.card :=
      Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
    _ = A.card * B.card := by simp

lemma arcCount_add_rev_le (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (A B : Finset V) :
    arcCount D A B + arcCount D B A ≤ A.card * B.card := by
  rw [arcCount_eq_sum_inN D B A]
  unfold arcCount
  rw [← Finset.sum_add_distrib]
  calc
    ∑ u ∈ A, ((outN D u ∩ B).card + (inN D u ∩ B).card)
      = ∑ u ∈ A, ((outN D u ∩ B) ∪ (inN D u ∩ B)).card := by
        refine Finset.sum_congr rfl fun u _ => (Finset.card_union_of_disjoint ?_).symm
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact isQFree_asym (by decide) hf (mem_outN.mp (Finset.mem_inter.mp hv1).1)
          (mem_inN.mp (Finset.mem_inter.mp hv2).1)
    _ ≤ ∑ _u ∈ A, B.card := by
        refine Finset.sum_le_sum fun u _ => Finset.card_le_card ?_
        intro v hv
        rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_inter.mp h).2
    _ = A.card * B.card := by simp

lemma arcCount_self_le (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) (S : Finset V) :
    2 * arcCount D S S ≤ S.card * (S.card - 1) := by
  have hrev := arcCount_eq_sum_inN D S S
  have h2 : 2 * arcCount D S S = ∑ u ∈ S, ((outN D u ∩ S).card + (inN D u ∩ S).card) := by
    rw [Finset.sum_add_distrib, ← hrev]
    unfold arcCount
    omega
  rw [h2]
  calc
    ∑ u ∈ S, ((outN D u ∩ S).card + (inN D u ∩ S).card)
      = ∑ u ∈ S, ((outN D u ∩ S) ∪ (inN D u ∩ S)).card := by
        refine Finset.sum_congr rfl fun u _ => (Finset.card_union_of_disjoint ?_).symm
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact isQFree_asym (by decide) hf (mem_outN.mp (Finset.mem_inter.mp hv1).1)
          (mem_inN.mp (Finset.mem_inter.mp hv2).1)
    _ ≤ ∑ u ∈ S, (S.erase u).card := by
        refine Finset.sum_le_sum fun u _ => Finset.card_le_card ?_
        intro v hv
        rcases Finset.mem_union.mp hv with h | h
        · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
          have h1' : D u v := mem_outN.mp h1
          exact Finset.mem_erase.mpr ⟨fun he => isQFree_irrefl (by decide) hf u (he ▸ h1'), h2⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
          have h1' : D v u := mem_inN.mp h1
          exact Finset.mem_erase.mpr ⟨fun he => isQFree_irrefl (by decide) hf u (he ▸ h1'), h2⟩
    _ = S.card * (S.card - 1) := by
        have : ∑ u ∈ S, (S.erase u).card = ∑ _u ∈ S, (S.card - 1) :=
          Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
        rw [this, Finset.sum_const, smul_eq_mul]

/-- Any sinkless 3-free induced subgraph on `S` misses at least 2 undirected pairs,
    so `2 * e(S, S) + 4 ≤ |S|(|S| - 1)`. -/
lemma arcCount_self_le_sub_four_of_sinkless (D : V → V → Prop) [DecidableRel D]
    (hf : IsQFree D 3) (S : Finset V) (hS : S.Nonempty)
    (hsink : ∀ u ∈ S, 1 ≤ (outN D u ∩ S).card) :
    2 * arcCount D S S + 4 ≤ S.card * (S.card - 1) := by
  classical
  let nonAdj (u : V) : Finset V := (S.erase u).filter (fun v => ¬ D u v ∧ ¬ D v u)
  have hsplit : ∀ u ∈ S, (outN D u ∩ S).card + (inN D u ∩ S).card + (nonAdj u).card = S.card - 1 := by
    intro u hu
    have hdisj1 : Disjoint (outN D u ∩ S) (inN D u ∩ S) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact isQFree_asym (by decide) hf (mem_outN.mp (Finset.mem_inter.mp h1).1)
        (mem_inN.mp (Finset.mem_inter.mp h2).1)
    have hdisj2 : Disjoint ((outN D u ∩ S) ∪ (inN D u ∩ S)) (nonAdj u) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hna := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hna.1 (mem_outN.mp (Finset.mem_inter.mp h).1)
      · exact hna.2 (mem_inN.mp (Finset.mem_inter.mp h).1)
    have hunion : (outN D u ∩ S) ∪ (inN D u ∩ S) ∪ nonAdj u = S.erase u := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, mem_outN, mem_inN, nonAdj,
        Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ((⟨huv, hvS⟩ | ⟨hvu, hvS⟩) | ⟨⟨hne, hvS⟩, _⟩)
        · exact ⟨fun h => isQFree_irrefl (by decide) hf u (h ▸ huv), hvS⟩
        · exact ⟨fun h => isQFree_irrefl (by decide) hf u (h ▸ hvu), hvS⟩
        · exact ⟨hne, hvS⟩
      · rintro ⟨hne, hvS⟩
        by_cases h1 : D u v
        · exact Or.inl (Or.inl ⟨h1, hvS⟩)
        · by_cases h2 : D v u
          · exact Or.inl (Or.inr ⟨h2, hvS⟩)
          · exact Or.inr ⟨⟨hne, hvS⟩, h1, h2⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_erase_of_mem hu] at hc
    exact hc
  have hsum : 2 * arcCount D S S + ∑ u ∈ S, (nonAdj u).card = S.card * (S.card - 1) := by
    have hrev := arcCount_eq_sum_inN D S S
    have h2 : 2 * arcCount D S S = ∑ u ∈ S, ((outN D u ∩ S).card + (inN D u ∩ S).card) := by
      rw [Finset.sum_add_distrib, ← hrev]; unfold arcCount; omega
    rw [h2, ← Finset.sum_add_distrib]
    have : ∑ u ∈ S, ((outN D u ∩ S).card + (inN D u ∩ S).card + (nonAdj u).card) =
        ∑ _u ∈ S, (S.card - 1) := Finset.sum_congr rfl hsplit
    simpa [Finset.sum_const, smul_eq_mul] using this
  suffices hge4 : 4 ≤ ∑ u ∈ S, (nonAdj u).card by omega
  obtain ⟨u, huS, humin⟩ := Finset.exists_min_image S (fun x => (outN D x ∩ S).card) hS
  set OutU := outN D u ∩ S
  have hOutU_pos : 1 ≤ OutU.card := hsink u huS
  have hv_sub : ∀ v ∈ OutU, outN D v ∩ S ⊆ OutU.erase v ∪ nonAdj u := by
    intro v hv w hw
    obtain ⟨hvw, hwS⟩ := Finset.mem_inter.mp hw
    have hvw' : D v w := mem_outN.mp hvw
    have huv : D u v := mem_outN.mp (Finset.mem_inter.mp hv).1
    have hwv : w ≠ v := fun h => isQFree_irrefl (by decide) hf v (h ▸ hvw')
    have hwu : w ≠ u := fun h => isQFree_asym (by decide) hf huv (h ▸ hvw')
    have hnw : ¬ D w u := isQFree_no_tri le_rfl hf huv hvw'
    by_cases huw : D u w
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, Finset.mem_inter.mpr ⟨mem_outN.mpr huw, hwS⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hwS⟩, huw, hnw⟩)
  by_cases hna0 : (nonAdj u).card = 0
  · exfalso
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hOutU_pos
    have hvS : v ∈ S := (Finset.mem_inter.mp hv).2
    have h1 : OutU.card ≤ (outN D v ∩ S).card := humin v hvS
    have h2 : (outN D v ∩ S).card ≤ (OutU.erase v ∪ nonAdj u).card :=
      Finset.card_le_card (hv_sub v hv)
    have h3 : (OutU.erase v ∪ nonAdj u).card ≤ (OutU.erase v).card + (nonAdj u).card :=
      Finset.card_union_le _ _
    have h4 : (OutU.erase v).card = OutU.card - 1 := Finset.card_erase_of_mem hv
    omega
  · by_cases hna2 : 2 ≤ (nonAdj u).card
    · have hz_mem : ∀ z ∈ nonAdj u, 1 ≤ (nonAdj z).card := by
        intro z hz
        obtain ⟨hze, h1, h2⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzu, _⟩ := Finset.mem_erase.mp hze
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzu.symm, huS⟩, h2, h1⟩⟩
      have hsub : insert u (nonAdj u) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact huS
        · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
      have hunot : u ∉ nonAdj u := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hsum_ins : ∑ x ∈ insert u (nonAdj u), (nonAdj x).card =
          (nonAdj u).card + ∑ z ∈ nonAdj u, (nonAdj z).card := Finset.sum_insert hunot
      have hle_sum : ∑ x ∈ insert u (nonAdj u), (nonAdj x).card ≤ ∑ x ∈ S, (nonAdj x).card :=
        Finset.sum_le_sum_of_subset hsub
      have h1sum : (nonAdj u).card ≤ ∑ z ∈ nonAdj u, (nonAdj z).card := by
        calc (nonAdj u).card = ∑ _z ∈ nonAdj u, 1 := by simp
          _ ≤ ∑ z ∈ nonAdj u, (nonAdj z).card := Finset.sum_le_sum hz_mem
      omega
    · have hna1 : (nonAdj u).card = 1 := by omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hna1
      have hz_mem : z ∈ nonAdj u := hz_eq ▸ Finset.mem_singleton_self z
      obtain ⟨hze, hnuz, hnzu⟩ := Finset.mem_filter.mp hz_mem
      obtain ⟨hzu, hzS⟩ := Finset.mem_erase.mp hze
      have hOutU1 : OutU.card = 1 := by
        by_contra hne1
        have hk2 : 2 ≤ OutU.card := by omega
        have hself := arcCount_self_le D hf OutU
        have hver : ∀ v ∈ OutU, OutU.card - 1 ≤ (outN D v ∩ OutU).card := by
          intro v hv
          have hvS : v ∈ S := (Finset.mem_inter.mp hv).2
          have h1 : OutU.card ≤ (outN D v ∩ S).card := humin v hvS
          have hsub' : outN D v ∩ S ⊆ (outN D v ∩ OutU) ∪ nonAdj u := by
            intro w hw
            have hmem := hv_sub v hv hw
            rcases Finset.mem_union.mp hmem with h | h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, Finset.mem_of_mem_erase h⟩)
            · exact Finset.mem_union_right _ h
          have hc1 := Finset.card_le_card hsub'
          have hc2 := Finset.card_union_le (outN D v ∩ OutU) (nonAdj u)
          omega
        have hsum_out : OutU.card * (OutU.card - 1) ≤ arcCount D OutU OutU := by
          unfold arcCount
          calc
            OutU.card * (OutU.card - 1) = ∑ _v ∈ OutU, (OutU.card - 1) := by simp
            _ ≤ ∑ v ∈ OutU, (outN D v ∩ OutU).card := Finset.sum_le_sum hver
        have hpos : 0 < OutU.card * (OutU.card - 1) := Nat.mul_pos (by omega) (by omega)
        omega
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hOutU1
      have hv_mem : v ∈ OutU := hv_eq ▸ Finset.mem_singleton_self v
      obtain ⟨huv', hvS⟩ := Finset.mem_inter.mp hv_mem
      have huv : D u v := mem_outN.mp huv'
      have hvu_ne : v ≠ u := fun h => isQFree_irrefl (by decide) hf u (h ▸ huv)
      have hvz : D v z := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (hsink v hvS)
        have hmem := hv_sub v hv_mem hw
        rw [hv_eq, Finset.erase_singleton, Finset.empty_union, hz_eq, Finset.mem_singleton] at hmem
        exact hmem ▸ mem_outN.mp (Finset.mem_inter.mp hw).1
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (hsink z hzS)
      obtain ⟨hzw', hwS⟩ := Finset.mem_inter.mp hw
      have hzw : D z w := mem_outN.mp hzw'
      have hwu_ne : w ≠ u := fun h => hnzu (h ▸ hzw)
      have hwv_ne : w ≠ v := fun h => isQFree_asym (by decide) hf hvz (h ▸ hzw)
      have hwz_ne : w ≠ z := fun h => isQFree_irrefl (by decide) hf z (h ▸ hzw)
      have hwu : D w u := by
        by_contra hnwu
        have hnuw : ¬ D u w := by
          intro huw
          have : w ∈ OutU := Finset.mem_inter.mpr ⟨mem_outN.mpr huw, hwS⟩
          rw [hv_eq, Finset.mem_singleton] at this
          exact hwv_ne this
        have : w ∈ nonAdj u :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu_ne, hwS⟩, hnuw, hnwu⟩
        rw [hz_eq, Finset.mem_singleton] at this
        exact hwz_ne this
      have hnvw : ¬ D v w := fun hvw => isQFree_no_tri le_rfl hf huv hvw hwu
      have hnwv : ¬ D w v := fun hwv => isQFree_no_tri le_rfl hf hvz hzw hwv
      have hvz_ne : v ≠ z := fun h => isQFree_irrefl (by decide) hf z (h ▸ hvz)
      have h4sub : ({u, z, v, w} : Finset V) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have h4card : ({u, z, v, w} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hwv_ne.symm]
        · simp [hvz_ne.symm, hwz_ne.symm]
        · simp [hzu.symm, hvu_ne.symm, hwu_ne.symm]
      have h1each : ∀ x ∈ ({u, z, v, w} : Finset V), 1 ≤ (nonAdj x).card := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Finset.card_pos.mpr ⟨z, hz_mem⟩
        · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzu.symm, huS⟩, hnzu, hnuz⟩⟩
        · exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv_ne, hwS⟩, hnvw, hnwv⟩⟩
        · exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv_ne.symm, hvS⟩, hnwv, hnvw⟩⟩
      calc
        4 = ∑ _x ∈ ({u, z, v, w} : Finset V), 1 := by simp [h4card]
        _ ≤ ∑ x ∈ ({u, z, v, w} : Finset V), (nonAdj x).card := Finset.sum_le_sum h1each
        _ ≤ ∑ x ∈ S, (nonAdj x).card := Finset.sum_le_sum_of_subset h4sub

/-- Four disjoint layers inside any subset `S` for `x ∈ S`. -/
lemma card_four_layers_in_le (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {S : Finset V} {x : V} (hx : x ∈ S) :
    1 + (outN D x ∩ S).card + (secondIn D S x).card + (inN D x ∩ S).card ≤ S.card := by
  have hd1 : Disjoint ({x} : Finset V) (outN D x ∩ S) := by
    simp [mem_outN, isQFree_irrefl (by decide : 1 ≤ 3) hf x]
  have hd2 : Disjoint ({x} ∪ (outN D x ∩ S)) (secondIn D S x) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨_, hne, hno, _⟩ := Finset.mem_filter.mp hw2
    rcases Finset.mem_union.mp hw1 with h | h
    · exact hne (Finset.mem_singleton.mp h)
    · exact hno (mem_outN.mp (Finset.mem_inter.mp h).1)
  have hd3 : Disjoint ({x} ∪ (outN D x ∩ S) ∪ secondIn D S x) (inN D x ∩ S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    have hwx : D w x := mem_inN.mp (Finset.mem_inter.mp hw2).1
    rcases Finset.mem_union.mp hw1 with hw1' | hw1'
    · rcases Finset.mem_union.mp hw1' with h | h
      · exact isQFree_irrefl (by decide : 1 ≤ 3) hf x (Finset.mem_singleton.mp h ▸ hwx)
      · exact isQFree_asym (by decide : 2 ≤ 3) hf (mem_outN.mp (Finset.mem_inter.mp h).1) hwx
    · obtain ⟨_, _, _, u, _, hxu, huw⟩ := Finset.mem_filter.mp hw1'
      exact isQFree_no_tri le_rfl hf hxu huw hwx
  have hsub : {x} ∪ (outN D x ∩ S) ∪ secondIn D S x ∪ (inN D x ∩ S) ⊆ S := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter, secondIn,
      Finset.mem_filter] at hw
    rcases hw with (((rfl | ⟨_, h⟩) | ⟨h, _⟩) | ⟨_, h⟩) <;> assumption
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, Finset.card_singleton] at hc
  exact hc

lemma secondIn_card_ge_of_outN (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {S : Finset V} {x u : V} (hu : u ∈ outN D x ∩ S) :
    (outN D u ∩ S).card - (outN D u ∩ (outN D x ∩ S)).card ≤ (secondIn D S x).card := by
  have hsub : (outN D u ∩ S) \ (outN D x ∩ S) ⊆ secondIn D S x := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨huw, hwS⟩ := Finset.mem_inter.mp hw1
    have hxu : D x u := mem_outN.mp (Finset.mem_inter.mp hu).1
    have huw' : D u w := mem_outN.mp huw
    have hwx : w ≠ x := fun h => isQFree_asym (by decide) hf hxu (h ▸ huw')
    have hnxw : ¬ D x w := fun hxw => hw2 (Finset.mem_inter.mpr ⟨mem_outN.mpr hxw, hwS⟩)
    exact Finset.mem_filter.mpr ⟨hwS, hwx, hnxw, u, (Finset.mem_inter.mp hu).2, hxu, huw'⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_sdiff_add_card_inter (outN D u ∩ S) (outN D x ∩ S)
  have hinter : (outN D u ∩ S) ∩ (outN D x ∩ S) = outN D u ∩ (outN D x ∩ S) := by
    ext w; simp only [Finset.mem_inter]; tauto
  rw [hinter] at h2
  omega

lemma secondIn_subset_secondNeighbors (D : V → V → Prop) [DecidableRel D] (S : Finset V) (x : V) :
    secondIn D S x ⊆ secondNeighbors D x := by
  classical
  intro w hw
  obtain ⟨_, hne, hno, u, _, hxu, huw⟩ := Finset.mem_filter.mp hw
  exact mem_secondNeighbors.mpr ⟨hne, hno, u, hxu, huw⟩

/-- In any 3-free digraph, `{v}`, `N⁺(v)`, `N⁺⁺(v)`, `N⁻(v)` are pairwise disjoint. -/
lemma card_four_layers_le (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) (v : V) :
    1 + (outN D v).card + (secondNeighbors D v).card + (inN D v).card ≤ Fintype.card V := by
  classical
  have h := card_four_layers_in_le D hf (S := Finset.univ) (Finset.mem_univ v)
  have heq : secondIn D Finset.univ v = secondNeighbors D v := by
    ext w; simp [secondIn, mem_secondNeighbors]
  simpa [heq] using h

lemma secondNeighbors_card_ge_of_outN (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {v x : V} (hx : x ∈ outN D v) :
    (outN D x).card - (outN D x ∩ outN D v).card ≤ (secondNeighbors D v).card := by
  classical
  have h := secondIn_card_ge_of_outN D hf (S := Finset.univ)
    (Finset.mem_inter.mpr ⟨hx, Finset.mem_univ x⟩)
  have heq : secondIn D Finset.univ v = secondNeighbors D v := by
    ext w; simp [secondIn, mem_secondNeighbors]
  simpa [heq] using h

/-- Reduction to an `r`-out-regular 3-free spanning subgraph. -/
lemma exists_outReg_sub (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) {r : ℕ}
    (ho : ∀ v, r ≤ (outN D v).card) :
    ∃ D' : V → V → Prop, ∃ _ : DecidableRel D', IsQFree D' 3 ∧ ∀ v, (outN D' v).card = r := by
  classical
  have hch : ∀ v : V, ∃ S : Finset V, S ⊆ outN D v ∧ S.card = r :=
    fun v => Finset.exists_subset_card_eq (ho v)
  choose S hSsub hScard using hch
  let D' : V → V → Prop := fun u v => v ∈ S u
  refine ⟨D', inferInstance, isQFree_mono (fun u v huv => mem_outN.mp (hSsub u huv)) hf, ?_⟩
  intro v
  have heq : outN D' v = S v := by ext u; simp [outN, D']
  rw [heq, hScard v]

/-- **Eulerian CH(3) (all `r ≥ 1`):** from vendored `OAI.SeymourSecondNeighborhood.exists_goodVertex`. -/
theorem ch3_eulerian [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {r : ℕ} (ho : ∀ v, r ≤ (outN D v).card) (hi : ∀ v, r ≤ (inN D v).card) :
    3 * r + 1 ≤ Fintype.card V := by
  classical
  have hor : IsOriented D := ⟨isQFree_irrefl (by decide) hf, isQFree_asym (by decide) hf⟩
  obtain ⟨v, hv⟩ := exists_goodVertex D hor
  have h1 : (firstNeighbors D v).card = (outN D v).card := by
    congr 1; ext u; simp [mem_firstNeighbors, mem_outN]
  have h2 : (outN D v).card ≤ (secondNeighbors D v).card := h1 ▸ hv
  have h3 := card_four_layers_le D hf v
  have := ho v
  have := hi v
  omega

lemma not_all_inN_le_of_outReg [Nonempty V] (D : V → V → Prop) [DecidableRel D]
    (hf : IsQFree D 3) {r : ℕ} (ho : ∀ v, (outN D v).card = r)
    (hi : ∀ v, (inN D v).card ≤ r) (hn : Fintype.card V ≤ 3 * r) : False := by
  have hsum_eq : ∑ v : V, (inN D v).card = ∑ _v : V, r := by
    rw [← sum_outN_eq_sum_inN D]
    exact Finset.sum_congr rfl fun v _ => ho v
  have hall_eq : ∀ v : V, (inN D v).card = r := by
    intro v
    by_contra hne
    have hlt : (inN D v).card < r := lt_of_le_of_ne (hi v) hne
    have hstrict : ∑ u : V, (inN D u).card < ∑ _u : V, r :=
      Finset.sum_lt_sum (fun u _ => hi u) ⟨v, Finset.mem_univ v, hlt⟩
    omega
  have := ch3_eulerian D hf (fun v => (ho v).ge) (fun v => (hall_eq v).ge)
  omega

/-- Transfer a CH(3) theorem at out-degree `d` to any subset `S` of size `≤ 3d`:
    some `x ∈ S` has `< d` out-neighbors inside `S`. -/
lemma exists_lt_in_subset {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 3)
    {d : ℕ} (hch : ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (R : W → W → Prop) [DecidableRel R], IsQFree R 3 →
      (∀ w, d ≤ (outN R w).card) → 3 * d + 1 ≤ Fintype.card W)
    {S : Finset V} (hSne : S.Nonempty) (hScard : S.card ≤ 3 * d) :
    ∃ x ∈ S, (outN D x ∩ S).card < d := by
  classical
  by_contra hall
  push Not at hall
  let W := {u : V // u ∈ S}
  have : Nonempty W := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  let R : W → W → Prop := fun a b => D a.1 b.1
  have hRfree : IsQFree R 3 := isQFree_subtype hf (· ∈ S)
  have hRo : ∀ a : W, d ≤ (outN R a).card := by
    intro a
    have hcard : (outN R a).card = (outN D a.1 ∩ S).card := by
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb
        have hRab : R a b := mem_outN.mp hb
        exact Finset.mem_inter.mpr ⟨mem_outN.mpr hRab, b.2⟩
      · intro b₁ _ b₂ _ h; exact Subtype.ext h
      · intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        have hDay : D a.1 y := mem_outN.mp hy1
        exact ⟨⟨y, hy2⟩, mem_outN.mpr hDay, rfl⟩
    rw [hcard]
    exact hall a.1 a.2
  have hbig := hch W R hRfree hRo
  rw [Fintype.card_coe] at hbig
  omega

/-- Literal CH(3) for `r = 1`. -/
theorem ch3_r1 [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (ho : ∀ v, 1 ≤ (outN D v).card) : 4 ≤ Fintype.card V := by
  obtain ⟨D', _, hf', ho'⟩ := exists_outReg_sub D hf ho
  by_contra hlt
  have hi : ∀ v, (inN D' v).card ≤ 1 := by
    intro v
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [ho' v]; decide : 0 < (outN D' v).card)
    have h0 : (outN D' x ∩ outN D' v).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hxy, hvy⟩ := Finset.mem_inter.mp hy
      have hcard1 : (outN D' v).card = 1 := ho' v
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      have hx1 : x = z := Finset.mem_singleton.mp (hz ▸ hx)
      have hy1 : y = z := Finset.mem_singleton.mp (hz ▸ hvy)
      have hxy' : D' x y := mem_outN.mp hxy
      rw [hx1, hy1] at hxy'
      exact isQFree_irrefl (by decide) hf' z hxy'
    have hs := secondNeighbors_card_ge_of_outN D' hf' hx
    have h4 := card_four_layers_le D' hf' v
    rw [ho' x, h0] at hs
    rw [ho' v] at h4
    omega
  exact not_all_inN_le_of_outReg D' hf' ho' hi (by omega)

/-- Literal CH(3) for `r = 2`. -/
theorem ch3_r2 [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (ho : ∀ v, 2 ≤ (outN D v).card) : 7 ≤ Fintype.card V := by
  obtain ⟨D', _, hf', ho'⟩ := exists_outReg_sub D hf ho
  by_contra hlt
  have hi : ∀ v, (inN D' v).card ≤ 2 := by
    intro v
    have hself := arcCount_self_le D' hf' (outN D' v)
    rw [ho' v] at hself
    have hex : ∃ x ∈ outN D' v, (outN D' x ∩ outN D' v).card = 0 := by
      by_contra hall
      push Not at hall
      have hsum : 2 ≤ arcCount D' (outN D' v) (outN D' v) := by
        unfold arcCount
        calc 2 = ∑ _x ∈ outN D' v, 1 := by simp [ho' v]
          _ ≤ ∑ x ∈ outN D' v, (outN D' x ∩ outN D' v).card :=
            Finset.sum_le_sum fun x hx => Nat.pos_of_ne_zero (hall x hx)
      omega
    obtain ⟨x, hx, h0⟩ := hex
    have hs := secondNeighbors_card_ge_of_outN D' hf' hx
    have h4 := card_four_layers_le D' hf' v
    rw [ho' x, h0] at hs
    rw [ho' v] at h4
    omega
  exact not_all_inN_le_of_outReg D' hf' ho' hi (by omega)

/-- Literal CH(3) for all `1 ≤ r ≤ 6` (5-line proof from `ch3_r2` + `ch3_eulerian`). -/
theorem ch3_of_le_six [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {r : ℕ} (hr1 : 1 ≤ r) (hr6 : r ≤ 6) (ho : ∀ v, r ≤ (outN D v).card) :
    3 * r + 1 ≤ Fintype.card V := by
  obtain ⟨D', _, hf', ho'⟩ := exists_outReg_sub D hf ho
  by_contra hlt
  have hi : ∀ v, (inN D' v).card ≤ r := by
    intro v
    have hne : (outN D' v).Nonempty := Finset.card_pos.mp (by rw [ho' v]; omega)
    have hle6 : (outN D' v).card ≤ 6 := by rw [ho' v]; omega
    obtain ⟨x, hx, hinner⟩ := exists_lt_in_subset (d := 2) hf'
      (fun W _ _ _ R _ hRf hRo => ch3_r2 R hRf hRo) hne hle6
    have hs := secondNeighbors_card_ge_of_outN D' hf' hx
    have h4 := card_four_layers_le D' hf' v
    rw [ho' x] at hs
    rw [ho' v] at h4
    omega
  exact not_all_inN_le_of_outReg D' hf' ho' hi (by omega)

/-- Every 3-free subset `S` with `|S| ≤ 3` has a sink (`∃ x ∈ S, (outN D x ∩ S).card = 0`). -/
lemma exists_sink_of_card_le_three (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {S : Finset V} (hSne : S.Nonempty) (hSc : S.card ≤ 3) :
    ∃ x ∈ S, (outN D x ∩ S).card = 0 := by
  obtain ⟨x, hx, hlt⟩ := exists_lt_in_subset (d := 1) hf
    (fun W _ _ _ R _ hRf hRo => ch3_r1 R hRf hRo) hSne hSc
  exact ⟨x, hx, by omega⟩

/-- Every 3-free subset `S` with `|S| ≤ 6` has a vertex with `≤ 1` internal out-arc. -/
lemma exists_outdeg_le_one_of_card_le_six (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {S : Finset V} (hSne : S.Nonempty) (hSc : S.card ≤ 6) :
    ∃ x ∈ S, (outN D x ∩ S).card ≤ 1 := by
  obtain ⟨x, hx, hlt⟩ := exists_lt_in_subset (d := 2) hf
    (fun W _ _ _ R _ hRf hRo => ch3_r2 R hRf hRo) hSne hSc
  exact ⟨x, hx, by omega⟩

/-- Every 3-free subset `S` with `|S| ≤ 9` has a vertex with `≤ 2` internal out-arcs. -/
lemma exists_outdeg_le_two_of_card_le_nine (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {S : Finset V} (hSne : S.Nonempty) (hSc : S.card ≤ 9) :
    ∃ x ∈ S, (outN D x ∩ S).card ≤ 2 := by
  obtain ⟨x, hx, hlt⟩ := exists_lt_in_subset (d := 3) hf
    (fun W _ _ _ R _ hRf hRo => ch3_of_le_six R hRf (by decide) (by decide) hRo) hSne hSc
  exact ⟨x, hx, by omega⟩

/-- **Rigidity of `(n = 7, δ⁺ ≥ 2)` on any subset `X` of size 7:**
    every `x ∈ X` has `d⁺_X(x) = d⁻_X(x) = |secondIn D X x| = 2`. -/
theorem rigidity_subset_n7_dmin2 (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {X : Finset V} (hXc : X.card = 7) (ho : ∀ x ∈ X, 2 ≤ (outN D x ∩ X).card) :
    ∀ x ∈ X, (outN D x ∩ X).card = 2 ∧ (inN D x ∩ X).card = 2 ∧ (secondIn D X x).card = 2 := by
  have hbound : ∀ x ∈ X, (inN D x ∩ X).card ≤ (outN D x ∩ X).card ∧
      (3 ≤ (outN D x ∩ X).card → (inN D x ∩ X).card < (outN D x ∩ X).card) ∧
      ((outN D x ∩ X).card = 2 → 2 ≤ (secondIn D X x).card) := by
    intro x hx
    have h4 := card_four_layers_in_le D hf hx
    have hne : (outN D x ∩ X).Nonempty := Finset.card_pos.mp (by have := ho x hx; omega)
    by_cases h2 : (outN D x ∩ X).card ≤ 3
    · obtain ⟨u, hu, hu0⟩ := exists_sink_of_card_le_three D hf hne h2
      have hs := secondIn_card_ge_of_outN D hf hu
      have hou := ho u (Finset.mem_inter.mp hu).2
      have hox := ho x hx
      omega
    · by_cases h4c : (outN D x ∩ X).card = 4
      · obtain ⟨u, hu, hu1⟩ := exists_outdeg_le_one_of_card_le_six D hf hne (by omega)
        have hs := secondIn_card_ge_of_outN D hf hu
        have hou := ho u (Finset.mem_inter.mp hu).2
        omega
      · have hox := ho x hx; omega
  have hsum : ∑ x ∈ X, (inN D x ∩ X).card = ∑ x ∈ X, (outN D x ∩ X).card := by
    simpa [arcCount] using (arcCount_eq_sum_inN D X X).symm
  have hall_eq : ∀ x ∈ X, (inN D x ∩ X).card = (outN D x ∩ X).card := by
    intro x hx
    by_contra hne
    have hlt : (inN D x ∩ X).card < (outN D x ∩ X).card := lt_of_le_of_ne (hbound x hx).1 hne
    have hstrict : ∑ u ∈ X, (inN D u ∩ X).card < ∑ u ∈ X, (outN D u ∩ X).card :=
      Finset.sum_lt_sum (fun u hu => (hbound u hu).1) ⟨x, hx, hlt⟩
    omega
  intro x hx
  have ho2 : (outN D x ∩ X).card = 2 := by
    have := ho x hx; have := hall_eq x hx; have := (hbound x hx).2.1; omega
  have hi2 : (inN D x ∩ X).card = 2 := (hall_eq x hx).trans ho2
  have hs_ge : 2 ≤ (secondIn D X x).card := (hbound x hx).2.2 ho2
  have h4 := card_four_layers_in_le D hf hx
  omega

/-- **Literal CH(3) for `r = 7` (`n ≥ 22` whenever `δ⁺ ≥ 7`).** -/
theorem ch3_r7 [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (ho : ∀ v, 7 ≤ (outN D v).card) : 22 ≤ Fintype.card V := by
  classical
  obtain ⟨D', _, hf', ho'⟩ := exists_outReg_sub D hf ho
  by_contra hlt
  have hn21 : Fintype.card V ≤ 21 := by omega
  have hin_le8 : ∀ v, (inN D' v).card ≤ 8 := by
    intro v
    have hne : (outN D' v).Nonempty := Finset.card_pos.mp (by rw [ho' v]; decide)
    obtain ⟨x, hx, hinner⟩ := exists_outdeg_le_two_of_card_le_nine D' hf' hne (by rw [ho' v]; decide)
    have hs := secondNeighbors_card_ge_of_outN D' hf' hx
    have h4 := card_four_layers_le D' hf' v
    rw [ho' x] at hs
    rw [ho' v] at h4
    omega
  have hkey : ∀ v, (inN D' v).card = 8 →
      Fintype.card V = 21 ∧ (∀ x ∈ outN D' v, (inN D' x).card ≤ 5) ∧
      ∃ y ∈ secondNeighbors D' v, ∃ z ∈ inN D' v, D' y z := by
    intro v hv8
    set X := outN D' v
    set Y := secondNeighbors D' v
    set Z := inN D' v
    have hXc : X.card = 7 := ho' v
    have hZc : Z.card = 8 := hv8
    have h4v : 1 + X.card + Y.card + Z.card ≤ Fintype.card V := card_four_layers_le D' hf' v
    have hY_le5 : Y.card ≤ 5 := by omega
    have hX_dmin : ∀ x ∈ X, 2 ≤ (outN D' x ∩ X).card := by
      intro x hx
      have hs : (outN D' x).card - (outN D' x ∩ X).card ≤ Y.card :=
        secondNeighbors_card_ge_of_outN D' hf' hx
      have hox := ho' x
      omega
    have hrig := rigidity_subset_n7_dmin2 D' hf' hXc hX_dmin
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hY5 : Y.card = 5 := by
      obtain ⟨x₀, hx₀⟩ := hXne
      have hs : (outN D' x₀).card - (outN D' x₀ ∩ X).card ≤ Y.card :=
        secondNeighbors_card_ge_of_outN D' hf' hx₀
      have hox₀ := ho' x₀
      have hx₀2 := (hrig x₀ hx₀).1
      omega
    have hn21' : Fintype.card V = 21 := by omega
    have hXY : ∀ x ∈ X, ∀ y ∈ Y, D' x y := by
      intro x hx y hy
      have hsub : outN D' x \ X ⊆ Y := by
        intro w hw
        obtain ⟨hxw, hnw⟩ := Finset.mem_sdiff.mp hw
        have hxw' : D' x w := mem_outN.mp hxw
        have hvx' : D' v x := mem_outN.mp hx
        have hwv : w ≠ v := fun h => isQFree_asym (by decide) hf' hvx' (h ▸ hxw')
        exact mem_secondNeighbors.mpr ⟨hwv, fun hvw => hnw (mem_outN.mpr hvw), x, hvx', hxw'⟩
      have hcard_sdiff : (outN D' x \ X).card = 5 := by
        have h1 := Finset.card_sdiff_add_card_inter (outN D' x) X
        have hox := ho' x; have hx2 := (hrig x hx).1; omega
      have heq : outN D' x \ X = Y := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact mem_outN.mp (Finset.mem_sdiff.mp (heq ▸ hy)).1
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hyY, hy_inY⟩ := exists_outdeg_le_one_of_card_le_six D' hf' hYne (by omega)
    have huniv : ({v} ∪ X ∪ Y ∪ Z : Finset V) = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      have hd1 : Disjoint ({v} : Finset V) X := by
        simp [X, mem_outN, isQFree_irrefl (by decide : 1 ≤ 3) hf' v]
      have hd2 : Disjoint ({v} ∪ X) Y := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        obtain ⟨hne, hno, _⟩ := mem_secondNeighbors.mp hu2
        rcases Finset.mem_union.mp hu1 with h | h
        · exact hne (Finset.mem_singleton.mp h)
        · exact hno (mem_outN.mp h)
      have hd3 : Disjoint ({v} ∪ X ∪ Y) Z := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have huv : D' u v := mem_inN.mp hu2
        rcases Finset.mem_union.mp hu1 with hu1' | hu1'
        · rcases Finset.mem_union.mp hu1' with h | h
          · exact isQFree_irrefl (by decide : 1 ≤ 3) hf' v (Finset.mem_singleton.mp h ▸ huv)
          · exact isQFree_asym (by decide : 2 ≤ 3) hf' (mem_outN.mp h) huv
        · obtain ⟨_, _, k, hvk, hku⟩ := mem_secondNeighbors.mp hu1'
          exact isQFree_no_tri le_rfl hf' hvk hku huv
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1, Finset.card_singleton, hXc, hY5, hZc, Finset.card_univ, hn21']
    have hy_out_sub : outN D' y ⊆ Y ∪ Z := by
      intro w hw
      have hyw : D' y w := mem_outN.mp hw
      have hnwv : w ≠ v := by
        rintro rfl
        obtain ⟨_, _, x, hvx, hxy⟩ := mem_secondNeighbors.mp hyY
        exact isQFree_no_tri le_rfl hf' hvx hxy hyw
      have hnwX : w ∉ X := fun hwX => isQFree_asym (by decide) hf' (hXY w hwX y hyY) hyw
      have hwU : w ∈ ({v} ∪ X ∪ Y ∪ Z : Finset V) := huniv ▸ Finset.mem_univ w
      simp only [Finset.mem_union, Finset.mem_singleton] at hwU
      rcases hwU with ((rfl | hwX) | hwY) | hwZ
      · exact absurd rfl hnwv
      · exact absurd hwX hnwX
      · exact Finset.mem_union_left _ hwY
      · exact Finset.mem_union_right _ hwZ
    have hyZ_ge6 : 6 ≤ (outN D' y ∩ Z).card := by
      have h1 : outN D' y = (outN D' y ∩ Y) ∪ (outN D' y ∩ Z) := by
        ext w; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hw => (Finset.mem_union.mp (hy_out_sub hw)).elim (fun h => Or.inl ⟨hw, h⟩) (fun h => Or.inr ⟨hw, h⟩),
          fun h => h.elim And.left And.left⟩
      have h2 := congrArg Finset.card h1
      have h3 := Finset.card_union_le (outN D' y ∩ Y) (outN D' y ∩ Z)
      rw [ho' y] at h2; omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < (outN D' y ∩ Z).card)
    refine ⟨hn21', ?_, y, hyY, z₀, (Finset.mem_inter.mp hz₀).2, mem_outN.mp (Finset.mem_inter.mp hz₀).1⟩
    intro x hx
    set S1 := secondIn D' X x
    set S2 := outN D' y ∩ Z
    have hS1_card : S1.card = 2 := (hrig x hx).2.2
    have hS1_sub : S1 ⊆ secondNeighbors D' x := secondIn_subset_secondNeighbors D' X x
    have hS2_sub : S2 ⊆ secondNeighbors D' x := by
      intro z hz
      obtain ⟨hyz, hzZ⟩ := Finset.mem_inter.mp hz
      have hzv : D' z v := mem_inN.mp hzZ
      have hvx : D' v x := mem_outN.mp hx
      have hzx_ne : z ≠ x := fun h => isQFree_asym (by decide) hf' hvx (h ▸ hzv)
      have hnxz : ¬ D' x z := fun hxz => isQFree_no_tri le_rfl hf' hvx hxz hzv
      exact mem_secondNeighbors.mpr ⟨hzx_ne, hnxz, y, hXY x hx y hyY, mem_outN.mp hyz⟩
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwX : w ∈ X := (Finset.mem_filter.mp hw1).1
      have hwZ : w ∈ Z := (Finset.mem_inter.mp hw2).2
      exact isQFree_asym (by decide) hf' (mem_outN.mp hwX) (mem_inN.mp hwZ)
    have hsec_ge8 : 8 ≤ (secondNeighbors D' x).card := by
      have hc := Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
      rw [Finset.card_union_of_disjoint hdisj, hS1_card] at hc
      omega
    have h4x := card_four_layers_le D' hf' x
    rw [ho' x, hn21'] at h4x
    omega
  have hex8 : ∃ v, (inN D' v).card = 8 := by
    by_contra hall
    have hle7 : ∀ v, (inN D' v).card ≤ 7 := fun v => by
      have := hin_le8 v; by_contra h; exact hall ⟨v, by omega⟩
    exact not_all_inN_le_of_outReg D' hf' ho' hle7 hn21
  obtain ⟨v, hv8⟩ := hex8
  obtain ⟨hn21', hX_le5, y, hyY, z₀, hz₀Z, hyz₀⟩ := hkey v hv8
  set X := outN D' v
  have hXc : X.card = 7 := ho' v
  have hcomp_c : (univ \ X).card = 14 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hn21', hXc]
  have hsum_all : ∑ u : V, (inN D' u).card = 147 := by
    rw [← sum_outN_eq_sum_inN D']; simp [ho', hn21']
  have hsum_split : ∑ u ∈ X, (inN D' u).card + ∑ u ∈ univ \ X, (inN D' u).card = 147 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
    exact hsum_all
  have hsum_X : ∑ u ∈ X, (inN D' u).card ≤ 35 := by
    calc ∑ u ∈ X, (inN D' u).card ≤ ∑ _u ∈ X, 5 := Finset.sum_le_sum hX_le5
      _ = 35 := by simp [hXc]
  have hall_comp8 : ∀ u ∈ univ \ X, (inN D' u).card = 8 := by
    intro u hu
    by_contra hne
    have hlt' : (inN D' u).card < 8 := lt_of_le_of_ne (hin_le8 u) hne
    have hstrict : ∑ w ∈ univ \ X, (inN D' w).card < ∑ _w ∈ univ \ X, 8 :=
      Finset.sum_lt_sum (fun w _ => hin_le8 w) ⟨u, hu, hlt'⟩
    simp [hcomp_c] at hstrict; omega
  have hy_comp : y ∈ univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    fun hyX => (mem_secondNeighbors.mp hyY).2.1 (mem_outN.mp hyX)⟩
  have hz₀_comp : z₀ ∈ univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    fun hzX => isQFree_asym (by decide) hf' (mem_outN.mp hzX) (mem_inN.mp hz₀Z)⟩
  have hy8 : (inN D' y).card = 8 := hall_comp8 y hy_comp
  have hz₀8 : (inN D' z₀).card = 8 := hall_comp8 z₀ hz₀_comp
  have hz₀5 : (inN D' z₀).card ≤ 5 := (hkey y hy8).2.1 z₀ (mem_outN.mpr hyz₀)
  omega

/-- **Universal `Z₀`-Layer Arc Inequality (all `r ≥ 1`, all `k = d⁻(v) - r`):**
    On any `r`-out-regular 3-free digraph of order `n = 3r` and any vertex `v`,
    with `X = N⁺(v)`, `Z = N⁻(v)`, `Y = V \ ({v} ∪ X ∪ Z)`, `Z₀ = {z ∈ Z : ∃ y ∈ Y, y → z}`:
    `t² + 2r|Y| ≤ 2(e(Y, X) + e(Z₀, X) + e(Y, Y)) + t(2r - 1)`. -/
theorem universal_Z0_arc_bound (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {r : ℕ} (ho : ∀ u, (outN D u).card = r) (hn : Fintype.card V = 3 * r) (v : V) :
    let X := outN D v
    let Z := inN D v
    let Y := Finset.univ \ ({v} ∪ X ∪ Z)
    let Z₀ := Z.filter (fun z => ∃ y ∈ Y, D y z)
    Z₀.card * Z₀.card + 2 * r * Y.card ≤
      2 * (arcCount D Y X + arcCount D Z₀ X + arcCount D Y Y) + Z₀.card * (2 * r - 1) := by
  classical
  dsimp only
  set X := outN D v
  set Z := inN D v
  set Y := Finset.univ \ ({v} ∪ X ∪ Z)
  set Z₀ := Z.filter (fun z => ∃ y ∈ Y, D y z)
  have hvX : Disjoint ({v} : Finset V) X := by
    simp [X, mem_outN, isQFree_irrefl (by decide : 1 ≤ 3) hf v]
  have hvXZ : Disjoint ({v} ∪ X) Z := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have huv : D u v := mem_inN.mp hu2
    rcases Finset.mem_union.mp hu1 with h | h
    · exact isQFree_irrefl (by decide : 1 ≤ 3) hf v (Finset.mem_singleton.mp h ▸ huv)
    · exact isQFree_asym (by decide : 2 ≤ 3) hf (mem_outN.mp h) huv
  have hY_card_add : Y.card + Z.card = 2 * r - 1 := by
    have h1 : Y.card = Fintype.card V - ({v} ∪ X ∪ Z).card := by
      simpa [Y, Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ ({v} ∪ X ∪ Z))
    rw [Finset.card_union_of_disjoint hvXZ, Finset.card_union_of_disjoint hvX,
      Finset.card_singleton, show X.card = r from ho v, hn] at h1
    have hZ_le : 1 + r + Z.card ≤ 3 * r := by
      have h4 : 1 + X.card + (secondNeighbors D v).card + Z.card ≤ Fintype.card V :=
        card_four_layers_le D hf v
      have hXc : X.card = r := ho v
      omega
    omega
  have heY : arcCount D Y X + arcCount D Y Y + arcCount D Y Z₀ = r * Y.card := by
    have hsplit : ∀ y ∈ Y,
        (outN D y ∩ X).card + (outN D y ∩ Y).card + (outN D y ∩ Z₀).card = r := by
      intro y hy
      have hunion : (outN D y ∩ X) ∪ (outN D y ∩ Y) ∪ (outN D y ∩ Z₀) = outN D y := by
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, mem_outN]
        refine ⟨fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h, fun hyw => ?_⟩
        by_cases hwv : w = v
        · exfalso
          have : y ∈ Z := mem_inN.mpr (hwv ▸ hyw)
          exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ this)
        · by_cases hwX : w ∈ X
          · exact Or.inl (Or.inl ⟨hyw, hwX⟩)
          · by_cases hwZ : w ∈ Z
            · exact Or.inr ⟨hyw, Finset.mem_filter.mpr ⟨hwZ, y, hy, hyw⟩⟩
            · exact Or.inl (Or.inr ⟨hyw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwv, hwX, hwZ]⟩⟩)
      have hd1 : Disjoint (outN D y ∩ X) (outN D y ∩ Y) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2))
      have hd2 : Disjoint ((outN D y ∩ X) ∪ (outN D y ∩ Y)) (outN D y ∩ Z₀) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        have hwZ : w ∈ Z := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1
        rcases Finset.mem_union.mp h1 with h | h
        · exact isQFree_asym (by decide) hf (mem_outN.mp (Finset.mem_inter.mp h).2) (mem_inN.mp hwZ)
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.mem_union_right _ hwZ)
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ho y] at hc
      exact hc
    unfold arcCount
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      ∑ y ∈ Y, ((outN D y ∩ X).card + (outN D y ∩ Y).card + (outN D y ∩ Z₀).card)
        = ∑ _y ∈ Y, r := Finset.sum_congr rfl hsplit
      _ = r * Y.card := by simp [mul_comm]
  have heZ₀ : Z₀.card + arcCount D Z₀ X + arcCount D Z₀ Y + arcCount D Z₀ (Z \ Z₀) + arcCount D Z₀ Z₀ =
      r * Z₀.card := by
    have hsplit : ∀ z ∈ Z₀,
        1 + (outN D z ∩ X).card + (outN D z ∩ Y).card + (outN D z ∩ (Z \ Z₀)).card +
        (outN D z ∩ Z₀).card = r := by
      intro z hz
      have hzZ : z ∈ Z := (Finset.mem_filter.mp hz).1
      have hzv : D z v := mem_inN.mp hzZ
      have hunion : ({v} : Finset V) ∪ (outN D z ∩ X) ∪ (outN D z ∩ Y) ∪
          (outN D z ∩ (Z \ Z₀)) ∪ (outN D z ∩ Z₀) = outN D z := by
        ext w
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter, mem_outN]
        constructor
        · rintro ((((rfl | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> assumption
        · intro hzw
          by_cases hwv : w = v
          · exact Or.inl (Or.inl (Or.inl (Or.inl hwv)))
          · by_cases hwX : w ∈ X
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hzw, hwX⟩)))
            · by_cases hwZ : w ∈ Z
              · by_cases hwZ0 : w ∈ Z₀
                · exact Or.inr ⟨hzw, hwZ0⟩
                · exact Or.inl (Or.inr ⟨hzw, Finset.mem_sdiff.mpr ⟨hwZ, hwZ0⟩⟩)
              · exact Or.inl (Or.inl (Or.inr ⟨hzw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwv, hwX, hwZ]⟩⟩))
      have hd1 : Disjoint ({v} : Finset V) (outN D z ∩ X) := by
        simp [X, mem_outN, isQFree_irrefl (by decide : 1 ≤ 3) hf v]
      have hd2 : Disjoint ({v} ∪ (outN D z ∩ X)) (outN D z ∩ Y) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        have hn := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        rcases Finset.mem_union.mp h1 with h | h
        · exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        · exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp h).2))
      have hd3 : Disjoint ({v} ∪ (outN D z ∩ X) ∪ (outN D z ∩ Y)) (outN D z ∩ (Z \ Z₀)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        have hwZ : w ∈ Z := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1
        have hwv : D w v := mem_inN.mp hwZ
        rcases Finset.mem_union.mp h1 with h1' | h1'
        · rcases Finset.mem_union.mp h1' with h | h
          · exact isQFree_irrefl (by decide : 1 ≤ 3) hf v (Finset.mem_singleton.mp h ▸ hwv)
          · exact isQFree_asym (by decide : 2 ≤ 3) hf (mem_outN.mp (Finset.mem_inter.mp h).2) hwv
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1').2).2 (Finset.mem_union_right _ hwZ)
      have hd4 : Disjoint ({v} ∪ (outN D z ∩ X) ∪ (outN D z ∩ Y) ∪ (outN D z ∩ (Z \ Z₀))) (outN D z ∩ Z₀) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        have hwZ0 : w ∈ Z₀ := (Finset.mem_inter.mp h2).2
        have hwZ : w ∈ Z := (Finset.mem_filter.mp hwZ0).1
        have hwv : D w v := mem_inN.mp hwZ
        rcases Finset.mem_union.mp h1 with h1' | h1'
        · rcases Finset.mem_union.mp h1' with h1'' | h1''
          · rcases Finset.mem_union.mp h1'' with h | h
            · exact isQFree_irrefl (by decide : 1 ≤ 3) hf v (Finset.mem_singleton.mp h ▸ hwv)
            · exact isQFree_asym (by decide : 2 ≤ 3) hf (mem_outN.mp (Finset.mem_inter.mp h).2) hwv
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1'').2).2 (Finset.mem_union_right _ hwZ)
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1').2).2 hwZ0
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, ho z] at hc
      exact hc
    unfold arcCount
    have hsum := Finset.sum_congr rfl hsplit
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    linarith
  have hYZ0 := arcCount_add_rev_le D hf Y Z₀
  have hZ0rest : arcCount D Z₀ (Z \ Z₀) ≤ Z₀.card * (Z.card - Z₀.card) := by
    have hle := arcCount_le_mul D Z₀ (Z \ Z₀)
    have hsub : Z₀ ⊆ Z := Finset.filter_subset _ Z
    rw [Finset.card_sdiff_of_subset hsub] at hle
    exact hle
  have hZ0self := arcCount_self_le D hf Z₀
  have hZ0leZ : Z₀.card ≤ Z.card := Finset.card_le_card (Finset.filter_subset _ Z)
  have hr1 : 1 ≤ 2 * r := by
    by_cases hr0 : r = 0
    · exfalso
      have h0 : Fintype.card V = 0 := by omega
      exact Finset.notMem_empty v (by
        have : (Finset.univ : Finset V) = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_univ]; exact h0)
        rw [← this]; exact Finset.mem_univ v)
    · omega
  zify [hZ0leZ, hr1] at hY_card_add heY heZ₀ hYZ0 hZ0rest hZ0self ⊢
  have hZ0self' : 2 * (arcCount D Z₀ Z₀ : ℤ) ≤ (Z₀.card : ℤ) * ((Z₀.card : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos Z₀.card with h0 | hpos
    · have : Z₀ = ∅ := Finset.card_eq_zero.mp h0
      simp [this, arcCount]
    · zify [hpos] at hZ0self; exact hZ0self
  nlinarith

/-- Helper for `r = 8`: in any 3-free subset `X` of size 8 with `δ⁺ ≥ 2`,
    `∑_{x ∈ X₃} (d⁺_X(x) - 1) ≤ 8`, hence `|X₃| ≤ 4` and `|X₂| ≥ 4`. -/
lemma subset_n8_dmin2_X3_sum (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {X : Finset V} (hXc : X.card = 8) (ho : ∀ x ∈ X, 2 ≤ (outN D x ∩ X).card) :
    let X₂ := X.filter (fun x => (outN D x ∩ X).card = 2)
    let X₃ := X.filter (fun x => 3 ≤ (outN D x ∩ X).card)
    (∑ x ∈ X₃, ((outN D x ∩ X).card - 1)) ≤ 8 ∧ X₃.card ≤ 4 ∧ 4 ≤ X₂.card ∧
    (∀ x ∈ X, (outN D x ∩ X).card ≤ 3 → 2 ≤ (secondIn D X x).card) ∧
    (∀ x ∈ X, (outN D x ∩ X).card = 4 → 1 ≤ (secondIn D X x).card) := by
  dsimp only
  set X₂ := X.filter (fun x => (outN D x ∩ X).card = 2)
  set X₃ := X.filter (fun x => 3 ≤ (outN D x ∩ X).card)
  have hpart : X₂ ∪ X₃ = X := by
    ext x; simp only [X₂, X₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; have hox := ho x hx
      by_cases h2 : (outN D x ∩ X).card = 2
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hdisj : Disjoint X₂ X₃ := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcards : X₂.card + X₃.card = 8 := by
    have := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, hXc] at this; exact this
  have hsec23 : ∀ x ∈ X, (outN D x ∩ X).card ≤ 3 → 2 ≤ (secondIn D X x).card := by
    intro x hx hle3
    have hne : (outN D x ∩ X).Nonempty := Finset.card_pos.mp (by have := ho x hx; omega)
    obtain ⟨u, hu, hu0⟩ := exists_sink_of_card_le_three D hf hne hle3
    have hs := secondIn_card_ge_of_outN D hf hu
    have hou := ho u (Finset.mem_inter.mp hu).2
    omega
  have hsec4 : ∀ x ∈ X, (outN D x ∩ X).card = 4 → 1 ≤ (secondIn D X x).card := by
    intro x hx h4c
    have hne : (outN D x ∩ X).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu, hu1⟩ := exists_outdeg_le_one_of_card_le_six D hf hne (by omega)
    have hs := secondIn_card_ge_of_outN D hf hu
    have hou := ho u (Finset.mem_inter.mp hu).2
    omega
  have hX₂_in : ∀ x ∈ X₂, (inN D x ∩ X).card ≤ (outN D x ∩ X).card + 1 := by
    intro x hx
    obtain ⟨hxX, hx2⟩ := Finset.mem_filter.mp hx
    have h4 := card_four_layers_in_le D hf hxX
    have hs := hsec23 x hxX (by omega)
    omega
  have hX₃_in : ∀ x ∈ X₃, (inN D x ∩ X).card + ((outN D x ∩ X).card - 2) ≤ (outN D x ∩ X).card := by
    intro x hx
    obtain ⟨hxX, hx3⟩ := Finset.mem_filter.mp hx
    have h4 := card_four_layers_in_le D hf hxX
    by_cases h3 : (outN D x ∩ X).card = 3
    · have hs := hsec23 x hxX (by omega); omega
    · by_cases h4c : (outN D x ∩ X).card = 4
      · have hs := hsec4 x hxX h4c; omega
      · omega
  have hsum_eq : ∑ x ∈ X, (inN D x ∩ X).card = ∑ x ∈ X, (outN D x ∩ X).card := by
    simpa [arcCount] using (arcCount_eq_sum_inN D X X).symm
  have hsum_in : ∑ x ∈ X₂, (inN D x ∩ X).card + ∑ x ∈ X₃, (inN D x ∩ X).card =
      ∑ x ∈ X₂, (outN D x ∩ X).card + ∑ x ∈ X₃, (outN D x ∩ X).card := by
    rw [← Finset.sum_union hdisj, ← Finset.sum_union hdisj, hpart]
    exact hsum_eq
  have hs2 : ∑ x ∈ X₂, (inN D x ∩ X).card ≤ ∑ x ∈ X₂, (outN D x ∩ X).card + X₂.card := by
    calc ∑ x ∈ X₂, (inN D x ∩ X).card ≤ ∑ x ∈ X₂, ((outN D x ∩ X).card + 1) := Finset.sum_le_sum hX₂_in
      _ = ∑ x ∈ X₂, (outN D x ∩ X).card + X₂.card := by rw [Finset.sum_add_distrib]; simp
  have hs3 : ∑ x ∈ X₃, (inN D x ∩ X).card + ∑ x ∈ X₃, ((outN D x ∩ X).card - 2) ≤
      ∑ x ∈ X₃, (outN D x ∩ X).card := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hX₃_in
  have hsum_sub2 : ∑ x ∈ X₃, ((outN D x ∩ X).card - 2) ≤ X₂.card := by omega
  have hsum_sub1 : ∑ x ∈ X₃, ((outN D x ∩ X).card - 1) ≤ 8 := by
    have heq : ∑ x ∈ X₃, ((outN D x ∩ X).card - 1) =
        ∑ x ∈ X₃, ((outN D x ∩ X).card - 2) + X₃.card := by
      have : ∀ x ∈ X₃, (outN D x ∩ X).card - 1 = ((outN D x ∩ X).card - 2) + 1 := fun x hx => by
        have := (Finset.mem_filter.mp hx).2; omega
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; simp
    omega
  have h2k3 : 2 * X₃.card ≤ ∑ x ∈ X₃, ((outN D x ∩ X).card - 1) := by
    calc 2 * X₃.card = ∑ _x ∈ X₃, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ X₃, ((outN D x ∩ X).card - 1) :=
        Finset.sum_le_sum fun x hx => by have := (Finset.mem_filter.mp hx).2; omega
  exact ⟨hsum_sub1, by omega, by omega, hsec23, hsec4⟩

/-- Helper for `r = 8`, `t ≤ 6`: no 3-free 6-vertex subset `Y` has one vertex `y₀` with `d⁺_Y(y₀) = 1`
    and all other 5 vertices with `d⁺_Y(y) ≥ 2`. -/
lemma not_n6_one_deg1_five_deg2 (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {Y : Finset V} (hYc : Y.card = 6) {y₀ : V} (hy₀ : y₀ ∈ Y)
    (hd0 : (outN D y₀ ∩ Y).card = 1)
    (hdrest : ∀ y ∈ Y, y ≠ y₀ → 2 ≤ (outN D y ∩ Y).card) : False := by
  -- y₀ → y₁ (y₁ ≠ y₀, y₁ ∈ Y) gives |secondIn D Y y₀| ≥ 2, so d⁻_Y(y₀) ≤ 2!
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (outN D y₀ ∩ Y).card)
  obtain ⟨hy₀y₁, hy₁Y⟩ := Finset.mem_inter.mp hy₁
  have hy₀y₁' : D y₀ y₁ := mem_outN.mp hy₀y₁
  have hy₁_ne : y₁ ≠ y₀ := fun h => isQFree_irrefl (by decide) hf y₀ (h ▸ hy₀y₁')
  have hsec_y₀ : 2 ≤ (secondIn D Y y₀).card := by
    have hs := secondIn_card_ge_of_outN D hf hy₁
    have h0 : (outN D y₁ ∩ (outN D y₀ ∩ Y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hy₁w, hw1⟩ := Finset.mem_inter.mp hw
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hd0
      have h1 : y₁ = z := Finset.mem_singleton.mp (hz ▸ hy₁)
      have h2 : w = z := Finset.mem_singleton.mp (hz ▸ hw1)
      have hy₁w' : D y₁ w := mem_outN.mp hy₁w
      rw [h1, h2] at hy₁w'
      exact isQFree_irrefl (by decide) hf z hy₁w'
    have h1 := hdrest y₁ hy₁Y hy₁_ne
    omega
  have hin_y₀ : (inN D y₀ ∩ Y).card ≤ 2 := by
    have h4 := card_four_layers_in_le D hf hy₀
    omega
  -- Partition Y \ {y₀} into A = inN D y₀ ∩ Y (size ≤ 2) and B = (Y.erase y₀) \ A (size ≥ 3).
  set A := inN D y₀ ∩ Y
  set B := Y.erase y₀ \ A
  have hA_sub : A ⊆ Y.erase y₀ := by
    intro y hy
    obtain ⟨hy1, hyY⟩ := Finset.mem_inter.mp hy
    have h' : D y y₀ := mem_inN.mp hy1
    exact Finset.mem_erase.mpr ⟨fun h => isQFree_irrefl (by decide) hf y₀ (h ▸ h'), hyY⟩
  have hB_card : 3 ≤ B.card := by
    rw [Finset.card_sdiff_of_subset hA_sub, Finset.card_erase_of_mem hy₀, hYc]; omega
  -- Every y ∈ A has d⁻_Y(y) ≤ d⁺_Y(y).
  have hA_le : ∀ y ∈ A, (inN D y ∩ Y).card ≤ (outN D y ∩ Y).card := by
    intro y hy
    have hyY : y ∈ Y := (Finset.mem_inter.mp hy).2
    have hyne : y ≠ y₀ := (Finset.mem_erase.mp (hA_sub hy)).1
    have hdy := hdrest y hyY hyne
    have h4 := card_four_layers_in_le D hf hyY
    by_cases h2 : (outN D y ∩ Y).card = 2
    · have hne : (outN D y ∩ Y).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu, hu0⟩ := exists_sink_of_card_le_three D hf hne (by omega)
      have hs := secondIn_card_ge_of_outN D hf hu
      have huY : u ∈ Y := (Finset.mem_inter.mp hu).2
      have hdu : 1 ≤ (outN D u ∩ Y).card := by
        by_cases hu0' : u = y₀
        · rw [hu0']; omega
        · have := hdrest u huY hu0'; omega
      omega
    · omega
  -- Every y ∈ B has d⁻_Y(y) + 1 ≤ d⁺_Y(y)!
  have hB_lt : ∀ y ∈ B, (inN D y ∩ Y).card + 1 ≤ (outN D y ∩ Y).card := by
    intro y hy
    obtain ⟨hye, hynA⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyne, hyY⟩ := Finset.mem_erase.mp hye
    have hdy := hdrest y hyY hyne
    have h4 := card_four_layers_in_le D hf hyY
    by_cases h2 : (outN D y ∩ Y).card = 2
    · have hne : (outN D y ∩ Y).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu, hu0⟩ := exists_sink_of_card_le_three D hf hne (by omega)
      have hs := secondIn_card_ge_of_outN D hf hu
      have huY : u ∈ Y := (Finset.mem_inter.mp hu).2
      have hune : u ≠ y₀ := by
        rintro rfl
        exact hynA (Finset.mem_inter.mpr ⟨mem_inN.mpr (mem_outN.mp (Finset.mem_inter.mp hu).1), hyY⟩)
      have hdu := hdrest u huY hune
      omega
    · omega
  -- Sum over Y = {y₀} ⊔ A ⊔ B: ∑ d⁻_Y ≤ ∑ d⁺_Y + 1 - |B| ≤ ∑ d⁺_Y - 2, contradiction!
  have hpart : ({y₀} ∪ A ∪ B : Finset V) = Y := by
    rw [Finset.union_assoc, Finset.union_sdiff_of_subset hA_sub, Finset.singleton_union,
      Finset.insert_erase hy₀]
  have hd1 : Disjoint ({y₀} : Finset V) A := by
    simp [A, mem_inN, isQFree_irrefl (by decide : 1 ≤ 3) hf y₀]
  have hd2 : Disjoint ({y₀} ∪ A) B := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨hxe, hxnA⟩ := Finset.mem_sdiff.mp h2
    rcases Finset.mem_union.mp h1 with h | h
    · exact (Finset.mem_erase.mp hxe).1 (Finset.mem_singleton.mp h)
    · exact hxnA h
  have hsum_eq : ∑ y ∈ Y, (inN D y ∩ Y).card = ∑ y ∈ Y, (outN D y ∩ Y).card := by
    simpa [arcCount] using (arcCount_eq_sum_inN D Y Y).symm
  have hsum_in_split : ∑ y ∈ Y, (inN D y ∩ Y).card =
      (inN D y₀ ∩ Y).card + ∑ y ∈ A, (inN D y ∩ Y).card + ∑ y ∈ B, (inN D y ∩ Y).card := by
    nth_rw 1 [← hpart]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hsum_out_split : ∑ y ∈ Y, (outN D y ∩ Y).card =
      (outN D y₀ ∩ Y).card + ∑ y ∈ A, (outN D y ∩ Y).card + ∑ y ∈ B, (outN D y ∩ Y).card := by
    nth_rw 1 [← hpart]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hin_y₀' : (inN D y₀ ∩ Y).card ≤ 2 := hin_y₀
  have hsumA := Finset.sum_le_sum hA_le
  have hsumB : ∑ y ∈ B, (inN D y ∩ Y).card + B.card ≤ ∑ y ∈ B, (outN D y ∩ Y).card := by
    calc ∑ y ∈ B, (inN D y ∩ Y).card + B.card
        = ∑ y ∈ B, ((inN D y ∩ Y).card + 1) := by rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ y ∈ B, (outN D y ∩ Y).card := Finset.sum_le_sum hB_lt
  omega

/-- **Literal CH(3) for `r = 8` (`n ≥ 25` whenever `δ⁺ ≥ 8`):**
    Complete, zero-computer-search proof combining `ch3_r7`, `universal_Z0_arc_bound`,
    `arcCount_self_le_sub_four_of_sinkless`, `subset_n8_dmin2_X3_sum`, and `not_n6_one_deg1_five_deg2`. -/
theorem ch3_r8 [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (ho : ∀ v, 8 ≤ (outN D v).card) : 25 ≤ Fintype.card V := by
  classical
  obtain ⟨D', _, hf', ho'⟩ := exists_outReg_sub D hf ho
  by_contra hlt
  have hn24 : Fintype.card V ≤ 24 := by omega
  -- Every vertex has d⁻(u) ≤ 9 (since |N⁺(u)| = 8 ≤ 9 ⇒ ∃ x ∈ N⁺(u) with ≤ 2 internal out-arcs).
  have hin_le9 : ∀ u, (inN D' u).card ≤ 9 := by
    intro u
    have hne : (outN D' u).Nonempty := Finset.card_pos.mp (by rw [ho' u]; decide)
    obtain ⟨x, hx, hinner⟩ := exists_outdeg_le_two_of_card_le_nine D' hf' hne (by rw [ho' u]; decide)
    have hs := secondNeighbors_card_ge_of_outN D' hf' hx
    have h4 := card_four_layers_le D' hf' u
    rw [ho' x] at hs
    rw [ho' u] at h4
    omega
  -- Since D' is not Eulerian, ∃ v with d⁻(v) = 9.
  have hex9 : ∃ v, (inN D' v).card = 9 := by
    by_contra hall
    have hle8 : ∀ u, (inN D' u).card ≤ 8 := fun u => by
      have := hin_le9 u; by_contra h; exact hall ⟨u, by omega⟩
    exact not_all_inN_le_of_outReg D' hf' ho' hle8 hn24
  obtain ⟨v, hv9⟩ := hex9
  set X := outN D' v
  set Z := inN D' v
  set Y := Finset.univ \ ({v} ∪ X ∪ Z)
  set Z₀ := Z.filter (fun z => ∃ y ∈ Y, D' y z)
  have hXc : X.card = 8 := ho' v
  have hZc : Z.card = 9 := hv9
  have hXZ0 : ∀ x ∈ X, ∀ z ∈ Z, ¬ D' x z := fun x hx z hz hxz =>
    isQFree_no_tri le_rfl hf' (mem_outN.mp hx) hxz (mem_inN.mp hz)
  have hX_sub : ∀ x ∈ X, outN D' x ⊆ X ∪ Y := by
    intro x hx w hw
    have hxw : D' x w := mem_outN.mp hw
    have hvx : D' v x := mem_outN.mp hx
    have hwv : w ≠ v := fun h => isQFree_asym (by decide) hf' hvx (h ▸ hxw)
    have hwZ : w ∉ Z := fun hwZ => hXZ0 x hx w hwZ hxw
    by_cases hwX : w ∈ X
    · exact Finset.mem_union_left _ hwX
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwv, hwX, hwZ]⟩)
  have hX_split : ∀ x ∈ X, (outN D' x ∩ X).card + (outN D' x ∩ Y).card = 8 := by
    intro x hx
    have hu : (outN D' x ∩ X) ∪ (outN D' x ∩ Y) = outN D' x := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hw => (Finset.mem_union.mp (hX_sub x hx hw)).elim
        (fun h => Or.inl ⟨hw, h⟩) (fun h => Or.inr ⟨hw, h⟩)⟩
    have hd : Disjoint (outN D' x ∩ X) (outN D' x ∩ Y) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2))
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd, ho' x] at hc; exact hc
  have hY_le6 : Y.card ≤ 6 ∧ Fintype.card V = 18 + Y.card := by
    have hd1 : Disjoint ({v} : Finset V) X := by
      simp [X, mem_outN, isQFree_irrefl (by decide : 1 ≤ 3) hf' v]
    have hd2 : Disjoint ({v} ∪ X) Z := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have huv : D' u v := mem_inN.mp hu2
      rcases Finset.mem_union.mp hu1 with h | h
      · exact isQFree_irrefl (by decide : 1 ≤ 3) hf' v (Finset.mem_singleton.mp h ▸ huv)
      · exact isQFree_asym (by decide : 2 ≤ 3) hf' (mem_outN.mp h) huv
    have h1 : Y.card = Fintype.card V - ({v} ∪ X ∪ Z).card := by
      simpa [Y, Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ ({v} ∪ X ∪ Z))
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton, hXc, hZc] at h1
    have hle18 : 18 ≤ Fintype.card V := by
      have := card_four_layers_le D' hf' v; rw [ho' v, hv9] at this; omega
    omega
  -- If |Y| ≤ 5, every x ∈ X has d⁺_X(x) ≥ 3 on 8 vertices, contradicting ch3_of_le_six (r = 3)!
  have hYc : Y.card = 6 := by
    by_contra hne6
    have hY5 : Y.card ≤ 5 := by omega
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hx2⟩ := exists_outdeg_le_two_of_card_le_nine D' hf' hXne (by omega)
    have hsp := hX_split x hx
    have hleY : (outN D' x ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hn24' : Fintype.card V = 24 := by omega
  have hX_dmin : ∀ x ∈ X, 2 ≤ (outN D' x ∩ X).card := by
    intro x hx
    have hsp := hX_split x hx
    have hleY : (outN D' x ∩ Y).card ≤ 6 := hYc ▸ Finset.card_le_card Finset.inter_subset_right
    omega
  -- Partition X = X₂ ⊔ X₃ via subset_n8_dmin2_X3_sum.
  set X₂ := X.filter (fun x => (outN D' x ∩ X).card = 2)
  set X₃ := X.filter (fun x => 3 ≤ (outN D' x ∩ X).card)
  obtain ⟨hX3_sum, hX3_le4, hX2_ge4, hsec23, hsec4⟩ := subset_n8_dmin2_X3_sum D' hf' hXc hX_dmin
  change (∑ x ∈ X₃, ((outN D' x ∩ X).card - 1)) ≤ 8 at hX3_sum
  change X₃.card ≤ 4 at hX3_le4
  change 4 ≤ X₂.card at hX2_ge4
  have hX_part : X₂ ∪ X₃ = X := by
    ext x; simp only [X₂, X₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; have hox := hX_dmin x hx
      by_cases h2 : (outN D' x ∩ X).card = 2
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hX_disj : Disjoint X₂ X₃ := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hX_cards : X₂.card + X₃.card = 8 := by
    have := congrArg Finset.card hX_part; rw [Finset.card_union_of_disjoint hX_disj, hXc] at this; exact this
  -- Every x ∈ X₂ points to ALL of Y (X₂ ⇒ Y)!
  have hX2Y : ∀ x ∈ X₂, ∀ y ∈ Y, D' x y := by
    intro x hx y hy
    obtain ⟨hxX, hx2⟩ := Finset.mem_filter.mp hx
    have hsp := hX_split x hxX
    have heq : outN D' x ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact mem_outN.mp (Finset.mem_inter.mp (heq ▸ hy)).1
  have hX2ne : X₂.Nonempty := Finset.card_pos.mp (by omega)
  -- Hence e(Y, X₂) = 0 and e(Z₀, X₂) = 0!
  have hYX2_zero : ∀ y ∈ Y, ∀ x ∈ X₂, ¬ D' y x := fun y hy x hx hyx =>
    isQFree_asym (by decide) hf' (hX2Y x hx y hy) hyx
  have hZ0X2_zero : ∀ z ∈ Z₀, ∀ x ∈ X₂, ¬ D' z x := by
    intro z hz x hx hzx
    obtain ⟨_, y, hyY, hyz⟩ := Finset.mem_filter.mp hz
    exact isQFree_no_tri le_rfl hf' (hX2Y x hx y hyY) hyz hzx
  have heZ0X_eq : arcCount D' Z₀ X = arcCount D' Z₀ X₃ := by
    unfold arcCount
    refine Finset.sum_congr rfl fun z hz => ?_
    congr 1; ext x; simp only [Finset.mem_inter, mem_outN]
    constructor
    · rintro ⟨hzx, hxX⟩
      have hxU : x ∈ X₂ ∪ X₃ := hX_part.symm ▸ hxX
      rcases Finset.mem_union.mp hxU with hx2 | hx3
      · exact absurd hzx (hZ0X2_zero z hz x hx2)
      · exact ⟨hzx, hx3⟩
    · rintro ⟨hzx, hx3⟩; exact ⟨hzx, (Finset.mem_filter.mp hx3).1⟩
  -- Out-degree split for every y ∈ Y: outN D' y ⊆ X ∪ Y ∪ Z₀ (disjoint).
  have hY_split : ∀ y ∈ Y,
      (outN D' y ∩ X).card + (outN D' y ∩ Y).card + (outN D' y ∩ Z₀).card = 8 := by
    intro y hy
    have hu : (outN D' y ∩ X) ∪ (outN D' y ∩ Y) ∪ (outN D' y ∩ Z₀) = outN D' y := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter, mem_outN]
      refine ⟨fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h, fun hyw => ?_⟩
      by_cases hwv : w = v
      · exfalso; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ (mem_inN.mpr (hwv ▸ hyw)))
      · by_cases hwX : w ∈ X
        · exact Or.inl (Or.inl ⟨hyw, hwX⟩)
        · by_cases hwZ : w ∈ Z
          · exact Or.inr ⟨hyw, Finset.mem_filter.mpr ⟨hwZ, y, hy, hyw⟩⟩
          · exact Or.inl (Or.inr ⟨hyw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwv, hwX, hwZ]⟩⟩)
    have hd1 : Disjoint (outN D' y ∩ X) (outN D' y ∩ Y) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2))
    have hd2 : Disjoint ((outN D' y ∩ X) ∪ (outN D' y ∩ Y)) (outN D' y ∩ Z₀) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have hwZ : w ∈ Z := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1
      rcases Finset.mem_union.mp h1 with h | h
      · exact isQFree_asym (by decide) hf' (mem_outN.mp (Finset.mem_inter.mp h).2) (mem_inN.mp hwZ)
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.mem_union_right _ hwZ)
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ho' y] at hc; exact hc
  -- **KEY LEMMA (e(Y, X) ≤ 1):**
  -- If D' y w with y ∈ Y, w ∈ X, then w ∈ X₃, w has NO arcs to X₂, forcing |X₃| = 4,
  -- ∀ x ∈ X₃, d⁺_X(x) = 3, w → X₃.erase w, and w is unique, and y is unique!
  have hYX_struct : ∀ y ∈ Y, ∀ w ∈ X, D' y w →
      w ∈ X₃ ∧ X₃.card = 4 ∧ (∀ x ∈ X₃, (outN D' x ∩ X).card = 3) ∧
      (∀ u ∈ X₃, u ≠ w → D' w u) ∧ (∀ x ∈ X₂, ¬ D' w x) := by
    intro y hy w hwX hyw
    have hw3 : w ∈ X₃ := by
      rcases Finset.mem_union.mp (hX_part.symm ▸ hwX) with hw2 | hw3
      · exact absurd hyw (hYX2_zero y hy w hw2)
      · exact hw3
    have hnwX2 : ∀ x ∈ X₂, ¬ D' w x := fun x hx hwx =>
      isQFree_no_tri le_rfl hf' (hX2Y x hx y hy) hyw hwx
    have hsub : outN D' w ∩ X ⊆ X₃.erase w := by
      intro u hu
      obtain ⟨hwu, huX⟩ := Finset.mem_inter.mp hu
      have hwu' : D' w u := mem_outN.mp hwu
      have hne : u ≠ w := fun h => isQFree_irrefl (by decide) hf' w (h ▸ hwu')
      rcases Finset.mem_union.mp (hX_part.symm ▸ huX) with hu2 | hu3
      · exact absurd hwu' (hnwX2 u hu2)
      · exact Finset.mem_erase.mpr ⟨hne, hu3⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_erase_of_mem hw3
    have hw_deg3 : 3 ≤ (outN D' w ∩ X).card := (Finset.mem_filter.mp hw3).2
    have hX3_4 : X₃.card = 4 := by omega
    have hall3 : ∀ x ∈ X₃, (outN D' x ∩ X).card = 3 := by
      intro x hx
      by_contra hne
      have hxge4 : 4 ≤ (outN D' x ∩ X).card := by
        have := (Finset.mem_filter.mp hx).2; omega
      have hstrict : ∑ u ∈ X₃, 2 < ∑ u ∈ X₃, ((outN D' u ∩ X).card - 1) :=
        Finset.sum_lt_sum (fun u hu => by have := (Finset.mem_filter.mp hu).2; omega)
          ⟨x, hx, by omega⟩
      simp [hX3_4] at hstrict; omega
    have heq : outN D' w ∩ X = X₃.erase w :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hall3 w hw3, hc2, hX3_4])
    refine ⟨hw3, hX3_4, hall3, fun u hu hne => ?_, hnwX2⟩
    exact mem_outN.mp (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨hne, hu⟩)).1
  have hYX_unique : ∀ y₁ ∈ Y, ∀ w₁ ∈ X, D' y₁ w₁ → ∀ y₂ ∈ Y, ∀ w₂ ∈ X, D' y₂ w₂ →
      y₁ = y₂ ∧ w₁ = w₂ := by
    intro y₁ hy₁ w₁ hw₁ h1 y₂ hy₂ w₂ hw₂ h2
    obtain ⟨hw₁3, _, hall3, hw₁all, _⟩ := hYX_struct y₁ hy₁ w₁ hw₁ h1
    obtain ⟨hw₂3, _, _, hw₂all, _⟩ := hYX_struct y₂ hy₂ w₂ hw₂ h2
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      exact isQFree_asym (by decide) hf' (hw₁all w₂ hw₂3 (Ne.symm hne)) (hw₂all w₁ hw₁3 hne)
    subst hw_eq
    -- w₁ has (outN D' w₁ ∩ Y).card = 5, so at most 1 vertex in Y can point to w₁!
    have h5 : (outN D' w₁ ∩ Y).card = 5 := by
      have := hX_split w₁ hw₁; have := hall3 w₁ hw₁3; omega
    have hnot1 : y₁ ∉ outN D' w₁ ∩ Y := fun h =>
      isQFree_asym (by decide) hf' (mem_outN.mp (Finset.mem_inter.mp h).1) h1
    have hnot2 : y₂ ∉ outN D' w₁ ∩ Y := fun h =>
      isQFree_asym (by decide) hf' (mem_outN.mp (Finset.mem_inter.mp h).1) h2
    have hs1 : (Y \ (outN D' w₁ ∩ Y)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hYc, h5]
    obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp hs1
    have hm1 : y₁ = y' := Finset.mem_singleton.mp (hy' ▸ Finset.mem_sdiff.mpr ⟨hy₁, hnot1⟩)
    have hm2 : y₂ = y' := Finset.mem_singleton.mp (hy' ▸ Finset.mem_sdiff.mpr ⟨hy₂, hnot2⟩)
    exact ⟨hm1.trans hm2.symm, rfl⟩
  have hYX_le1 : arcCount D' Y X ≤ 1 := by
    by_cases hex : ∃ y ∈ Y, ∃ w ∈ X, D' y w
    · obtain ⟨y₀, hy₀, w₀, hw₀, h0⟩ := hex
      have h1 : ∀ y ∈ Y, (outN D' y ∩ X).card = if y = y₀ then 1 else 0 := by
        intro y hy
        by_cases hyy : y = y₀
        · subst hyy
          have heq : outN D' y ∩ X = {w₀} := by
            ext w; simp only [Finset.mem_inter, mem_outN, Finset.mem_singleton]
            exact ⟨fun ⟨h, hwX⟩ => (hYX_unique y hy w hwX h y hy w₀ hw₀ h0).2, fun h => h ▸ ⟨h0, hw₀⟩⟩
          simp [heq]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hyy), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hyw, hwX⟩ := Finset.mem_inter.mp hw
          exact hyy (hYX_unique y hy w hwX (mem_outN.mp hyw) y₀ hy₀ w₀ hw₀ h0).1
      unfold arcCount
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' Y y₀]; simp [hy₀]
    · push Not at hex
      have h0 : arcCount D' Y X = 0 := by
        unfold arcCount; refine Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact hex y hy w (Finset.mem_inter.mp hw).2 (mem_outN.mp (Finset.mem_inter.mp hw).1)
      omega
  -- Helper: any x ∈ X and any y ∈ outN D' x ∩ Y gives outN D' y ∩ Z₀ ⊆ secondNeighbors D' x ∩ Z!
  have hZ_in_sec : ∀ x ∈ X, ∀ y ∈ outN D' x ∩ Y, outN D' y ∩ Z₀ ⊆ secondNeighbors D' x := by
    intro x hx y hy z hz
    obtain ⟨hyz, hzZ0⟩ := Finset.mem_inter.mp hz
    have hzZ : z ∈ Z := (Finset.mem_filter.mp hzZ0).1
    have hzv : D' z v := mem_inN.mp hzZ
    have hvx : D' v x := mem_outN.mp hx
    have hzx_ne : z ≠ x := fun h => isQFree_asym (by decide) hf' hvx (h ▸ hzv)
    have hnxz : ¬ D' x z := fun hxz => hXZ0 x hx z hzZ hxz
    exact mem_secondNeighbors.mpr ⟨hzx_ne, hnxz, y, mem_outN.mp (Finset.mem_inter.mp hy).1, mem_outN.mp hyz⟩
  -- Helper: for any x ∈ X, if x points to some u ∈ X₂, then Y \ outN D' x ⊆ secondNeighbors D' x!
  have hY_in_sec_of_X2 : ∀ x ∈ X, (∃ u ∈ X₂, D' x u) → Y \ outN D' x ⊆ secondNeighbors D' x := by
    intro x hx ⟨u, hu2, hxu⟩ y hy
    obtain ⟨hyY, hnx⟩ := Finset.mem_sdiff.mp hy
    have hyx : y ≠ x := fun h => (Finset.mem_sdiff.mp hyY).2
      (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hx)))
    exact mem_secondNeighbors.mpr ⟨hyx, fun hxy => hnx (mem_outN.mpr hxy), u, hxu, hX2Y u hu2 y hyY⟩
  -- Three disjoint sets X, Y, Z!
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
  have hXZ_disj : Disjoint X Z := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact isQFree_asym (by decide) hf' (mem_outN.mp h1) (mem_inN.mp h2)
  have hYZ_disj : Disjoint Y Z := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ h2)
  -- For EVERY x ∈ X₂: |secondNeighbors D' x| ≥ 2 + Z₀.card (so d⁻(x) + Z₀.card ≤ 13)!
  have hX2_in : ∀ x ∈ X₂, (inN D' x).card + Z₀.card ≤ 13 := by
    intro x hx
    obtain ⟨hxX, hx2⟩ := Finset.mem_filter.mp hx
    have hS1_sub : secondIn D' X x ⊆ secondNeighbors D' x := secondIn_subset_secondNeighbors D' X x
    have hS2_sub : Z₀ ⊆ secondNeighbors D' x := by
      intro z hz
      obtain ⟨hzZ, y, hyY, hyz⟩ := Finset.mem_filter.mp hz
      exact hZ_in_sec x hxX y (Finset.mem_inter.mpr ⟨mem_outN.mpr (hX2Y x hx y hyY), hyY⟩)
        (Finset.mem_inter.mpr ⟨mem_outN.mpr hyz, hz⟩)
    have hdisj : Disjoint (secondIn D' X x) Z₀ :=
      Disjoint.mono (Finset.filter_subset _ X) (Finset.filter_subset _ Z) hXZ_disj
    have hsec : 2 + Z₀.card ≤ (secondNeighbors D' x).card := by
      have hc := Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
      rw [Finset.card_union_of_disjoint hdisj] at hc
      have hs := hsec23 x hxX (by omega)
      omega
    have h4 := card_four_layers_le D' hf' x
    rw [ho' x, hn24'] at h4
    omega
  -- Helper: for any nonempty S ⊆ Y, find y ∈ S with small d⁺_Y(y)!
  have hY_best : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      ∃ y ∈ S, (outN D' y ∩ Y).card ≤ (if S.card ≤ 3 then 6 - S.card else 7 - S.card) := by
    intro S hSY hSne
    by_cases h3 : S.card ≤ 3
    · obtain ⟨y, hyS, hy0⟩ := exists_sink_of_card_le_three D' hf' hSne h3
      refine ⟨y, hyS, ?_⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd h3 h)]
      have hsub : outN D' y ∩ Y ⊆ Y \ S := by
        intro w hw; obtain ⟨hyw, hwY⟩ := Finset.mem_inter.mp hw
        refine Finset.mem_sdiff.mpr ⟨hwY, fun hwS => ?_⟩
        have : w ∈ outN D' y ∩ S := Finset.mem_inter.mpr ⟨hyw, hwS⟩
        have hpos : 0 < (outN D' y ∩ S).card := Finset.card_pos.mpr ⟨w, this⟩
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hSY, hYc] at hc; exact hc
    · have h6 : S.card ≤ 6 := hYc ▸ Finset.card_le_card hSY
      obtain ⟨y, hyS, hy1⟩ := exists_outdeg_le_one_of_card_le_six D' hf' hSne h6
      refine ⟨y, hyS, ?_⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h h3)]
      have hsub : outN D' y ∩ Y ⊆ (outN D' y ∩ S) ∪ (Y \ S) := by
        intro w hw; obtain ⟨hyw, hwY⟩ := Finset.mem_inter.mp hw
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyw, hwS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwY, hwS⟩)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (outN D' y ∩ S) (Y \ S)
      rw [Finset.card_sdiff_of_subset hSY, hYc] at hc2; omega
  -- For EVERY x ∈ X₃: d⁻(x) ≤ 7; and if e(Y, X) = 0 ∧ d⁺_X(x) = 3 then d⁻(x) ≤ 6!
  have hX3_in : ∀ x ∈ X₃, (inN D' x).card ≤ 7 ∧
      (arcCount D' Y X = 0 → (outN D' x ∩ X).card = 3 → (inN D' x).card ≤ 6) ∧
      ((∀ u ∈ X₂, ¬ D' x u) → (inN D' x).card ≤ 6) := by
    intro x hx
    obtain ⟨hxX, hx3⟩ := Finset.mem_filter.mp hx
    have hsp := hX_split x hxX
    have hd_le7 : (outN D' x ∩ X).card ≤ 7 := by
      have hsub : outN D' x ∩ X ⊆ X.erase x := by
        intro w hw; obtain ⟨hxw, hwX⟩ := Finset.mem_inter.mp hw
        have hxw' : D' x w := mem_outN.mp hxw
        exact Finset.mem_erase.mpr ⟨fun h => isQFree_irrefl (by decide) hf' x (h ▸ hxw'), hwX⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxX, hXc] at this; exact this
    have hYx_ne : (outN D' x ∩ Y).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy, hy_deg⟩ := hY_best (outN D' x ∩ Y) Finset.inter_subset_right hYx_ne
    have hyY : y ∈ Y := (Finset.mem_inter.mp hy).2
    have hy_sp := hY_split y hyY
    have hyX_le1 : (outN D' y ∩ X).card ≤ arcCount D' Y X := by
      unfold arcCount
      exact Finset.single_le_sum (f := fun u => (outN D' u ∩ X).card) (fun _ _ => Nat.zero_le _) hyY
    have hY_miss_card : (Y \ outN D' x).card = (outN D' x ∩ X).card - 2 := by
      have h1 := Finset.card_sdiff_add_card_inter Y (outN D' x)
      rw [Finset.inter_comm] at h1; omega
    have h4x := card_four_layers_le D' hf' x
    rw [ho' x, hn24'] at h4x
    -- Case 1: x has NO arcs into X₂!
    by_cases hnoX2 : ∀ u ∈ X₂, ¬ D' x u
    · -- Then outN D' x ∩ X ⊆ X₃.erase x, so |X₃| = 4, d⁺_X(x) = 3, x → X₃.erase x,
      -- EVERY u ∈ X₃.erase x has d⁺_X(u) = 3, and (outN D' x ∩ Y).card = 5!
      have hsub : outN D' x ∩ X ⊆ X₃.erase x := by
        intro u hu; obtain ⟨hxu, huX⟩ := Finset.mem_inter.mp hu
        have hxu' : D' x u := mem_outN.mp hxu
        rcases Finset.mem_union.mp (hX_part.symm ▸ huX) with hu2 | hu3
        · exact absurd hxu' (hnoX2 u hu2)
        · exact Finset.mem_erase.mpr ⟨fun h => isQFree_irrefl (by decide) hf' x (h ▸ hxu'), hu3⟩
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_erase_of_mem hx
      have hX3_4 : X₃.card = 4 := by omega
      have hall3 : ∀ u ∈ X₃, (outN D' u ∩ X).card = 3 := by
        intro u hu; by_contra hne
        have hstrict : ∑ w ∈ X₃, 2 < ∑ w ∈ X₃, ((outN D' w ∩ X).card - 1) :=
          Finset.sum_lt_sum (fun w hw => by have := (Finset.mem_filter.mp hw).2; omega)
            ⟨u, hu, by have := (Finset.mem_filter.mp hu).2; omega⟩
        simp [hX3_4] at hstrict; omega
      have hdx3 : (outN D' x ∩ X).card = 3 := hall3 x hx
      -- Sink of outN D' x ∩ X (size 3) is in X₃, so has d⁺_X = 3, giving |secondIn D' X x| ≥ 3!
      have hsec3 : 3 ≤ (secondIn D' X x).card := by
        obtain ⟨u, hu, hu0⟩ := exists_sink_of_card_le_three D' hf'
          (Finset.card_pos.mp (by rw [hdx3]; decide)) (by rw [hdx3])
        have hu3 : u ∈ X₃ := Finset.mem_of_mem_erase (hsub hu)
        have hs := secondIn_card_ge_of_outN D' hf' hu
        rw [hall3 u hu3] at hs; omega
      -- And y ∈ outN D' x ∩ Y cannot point to x (asym!), nor to any w ≠ x in X₃ (since any w ∈ X₃
      -- receiving from Y has no arcs to X₂, hence w → X₃.erase w, contradicting x → w)!
      have hyX0 : (outN D' y ∩ X).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; obtain ⟨hyw, hwX⟩ := Finset.mem_inter.mp hw
        have hyw' : D' y w := mem_outN.mp hyw
        obtain ⟨hw3, _, _, hwall, _⟩ := hYX_struct y hyY w hwX hyw'
        by_cases hwx : w = x
        · exact isQFree_asym (by decide) hf' (mem_outN.mp (Finset.mem_inter.mp hy).1) (hwx ▸ hyw')
        · have heq : outN D' x ∩ X = X₃.erase x :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hdx3, hc2, hX3_4])
          have hxw : D' x w := mem_outN.mp (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨hwx, hw3⟩)).1
          exact isQFree_asym (by decide) hf' hxw (hwall x hx (Ne.symm hwx))
      -- Thus (outN D' y ∩ Z₀).card ≥ 8 - 2 = 6, so |secondNeighbors D' x| ≥ 3 + 6 = 9 ⇒ d⁻(x) ≤ 6!
      have hdisj : Disjoint (secondIn D' X x) (outN D' y ∩ Z₀) :=
        Disjoint.mono (Finset.filter_subset _ X)
          (Finset.inter_subset_right.trans (Finset.filter_subset _ Z)) hXZ_disj
      have hc := Finset.card_le_card (Finset.union_subset
        (secondIn_subset_secondNeighbors D' X x) (hZ_in_sec x hxX y hy))
      rw [Finset.card_union_of_disjoint hdisj] at hc
      have h5 : (outN D' x ∩ Y).card = 5 := by omega
      rw [h5] at hy_deg; simp at hy_deg
      omega
    · -- Case 2: ∃ u ∈ X₂, D' x u! Then Y \ outN D' x ⊆ secondNeighbors D' x!
      push Not at hnoX2
      have hsub1 := secondIn_subset_secondNeighbors D' X x
      have hsub2 := hY_in_sec_of_X2 x hxX hnoX2
      have hsub3 := hZ_in_sec x hxX y hy
      have hd12 : Disjoint (secondIn D' X x) (Y \ outN D' x) :=
        Disjoint.mono (Finset.filter_subset _ X) Finset.sdiff_subset hXY_disj
      have hd12_3 : Disjoint (secondIn D' X x ∪ (Y \ outN D' x)) (outN D' y ∩ Z₀) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono (Finset.filter_subset _ X)
            (Finset.inter_subset_right.trans (Finset.filter_subset _ Z)) hXZ_disj,
          Disjoint.mono Finset.sdiff_subset
            (Finset.inter_subset_right.trans (Finset.filter_subset _ Z)) hYZ_disj⟩
      have hsec_sum : (secondIn D' X x).card + (Y \ outN D' x).card + (outN D' y ∩ Z₀).card ≤
          (secondNeighbors D' x).card := by
        have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3)
        rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12] at hc
        exact hc
      have hno : ¬ (∀ u ∈ X₂, ¬ D' x u) := fun h => by
        obtain ⟨u, hu2, hxu⟩ := hnoX2; exact h u hu2 hxu
      refine ⟨?_, ?_, fun h => absurd h hno⟩
      · -- Show (inN D' x).card ≤ 7 for every d⁺_X(x) ∈ {3, 4, 5, 6, 7}:
        by_cases hd3 : (outN D' x ∩ X).card = 3
        · have hs := hsec23 x hxX (by omega)
          have h5 : (outN D' x ∩ Y).card = 5 := by omega
          rw [h5] at hy_deg; simp at hy_deg; omega
        · by_cases hd4 : (outN D' x ∩ X).card = 4
          · have hs := hsec4 x hxX hd4
            have h4y : (outN D' x ∩ Y).card = 4 := by omega
            -- If d⁺_X(x) = 4, then e(Y, X) = 0!
            have he0 : arcCount D' Y X = 0 := by
              by_contra hne
              have hpos : 0 < arcCount D' Y X := Nat.pos_of_ne_zero hne
              have hex : ∃ y' ∈ Y, ∃ w' ∈ X, D' y' w' := by
                by_contra hall; push Not at hall
                have : arcCount D' Y X = 0 := by
                  unfold arcCount; refine Finset.sum_eq_zero fun y' hy' => ?_
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro w' hw'; exact hall y' hy' w' (Finset.mem_inter.mp hw').2 (mem_outN.mp (Finset.mem_inter.mp hw').1)
                omega
              obtain ⟨y', hy', w', hw', h'⟩ := hex
              have := (hYX_struct y' hy' w' hw' h').2.2.1 x hx; omega
            rw [h4y] at hy_deg; simp at hy_deg; omega
          · -- d⁺_X(x) ∈ {5, 6, 7}, so (outN D' x ∩ Y).card ≤ 3 and e(Y, X) = 0!
            have he0 : arcCount D' Y X = 0 := by
              by_contra hne
              have hex : ∃ y' ∈ Y, ∃ w' ∈ X, D' y' w' := by
                by_contra hall; push Not at hall
                have : arcCount D' Y X = 0 := by
                  unfold arcCount; refine Finset.sum_eq_zero fun y' hy' => ?_
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro w' hw'; exact hall y' hy' w' (Finset.mem_inter.mp hw').2 (mem_outN.mp (Finset.mem_inter.mp hw').1)
                omega
              obtain ⟨y', hy', w', hw', h'⟩ := hex
              have := (hYX_struct y' hy' w' hw' h').2.2.1 x hx; omega
            have hle3 : (outN D' x ∩ Y).card ≤ 3 := by omega
            rw [ite_eq_left_iff.mpr (fun h => absurd hle3 h)] at hy_deg; omega
      · intro he0 hd3
        have hs := hsec23 x hxX (by omega)
        have h5 : (outN D' x ∩ Y).card = 5 := by omega
        rw [h5] at hy_deg; simp at hy_deg; omega
  -- Total in-degree sum inside X must be ≥ 8 * 24 - 9 * 16 = 48!
  have hsumX_ge48 : 48 ≤ ∑ x ∈ X, (inN D' x).card := by
    have hcomp_c : (univ \ X).card = 16 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hn24', hXc]
    have hsum_all : ∑ u : V, (inN D' u).card = 192 := by
      rw [← sum_outN_eq_sum_inN D']; simp [ho', hn24']
    have hsum_split : ∑ u ∈ X, (inN D' u).card + ∑ u ∈ univ \ X, (inN D' u).card = 192 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
      exact hsum_all
    have hsum_comp : ∑ u ∈ univ \ X, (inN D' u).card ≤ 144 := by
      calc ∑ u ∈ univ \ X, (inN D' u).card ≤ ∑ _u ∈ univ \ X, 9 := Finset.sum_le_sum fun u _ => hin_le9 u
        _ = 144 := by simp [hcomp_c]
    omega
  have hZ0_le9 : Z₀.card ≤ 9 := hZc ▸ Finset.card_le_card (Finset.filter_subset _ Z)
  -- Now eliminate all four cases of t = Z₀.card: t ≤ 6, t = 9, t = 8, t = 7!
  by_cases ht6 : Z₀.card ≤ 6
  · -- Case t ≤ 6: every y ∈ Y has d⁺_Z₀(y) ≤ 6, so d⁺_X(y) + d⁺_Y(y) ≥ 2.
    have hy_ge2 : ∀ y ∈ Y, 2 ≤ (outN D' y ∩ X).card + (outN D' y ∩ Y).card := by
      intro y hy
      have hsp := hY_split y hy
      have hle : (outN D' y ∩ Z₀).card ≤ Z₀.card := Finset.card_le_card Finset.inter_subset_right
      omega
    by_cases he0 : arcCount D' Y X = 0
    · -- All 6 vertices of Y have d⁺_Y ≥ 2 on 6 vertices, contradicting exists_outdeg_le_one_of_card_le_six!
      obtain ⟨y, hy, hy1⟩ := exists_outdeg_le_one_of_card_le_six D' hf'
        (Finset.card_pos.mp (by rw [hYc]; decide)) (by rw [hYc])
      have hyx0 : (outN D' y ∩ X).card = 0 := by
        have hle : (outN D' y ∩ X).card ≤ arcCount D' Y X := by
          unfold arcCount; exact Finset.single_le_sum (f := fun u => (outN D' u ∩ X).card) (fun _ _ => Nat.zero_le _) hy
        omega
      have := hy_ge2 y hy; omega
    · -- e(Y, X) = 1: unique y₀ ∈ Y has d⁺_X(y₀) = 1, all other y ∈ Y have d⁺_X(y) = 0 (hence d⁺_Y ≥ 2)!
      have hex : ∃ y ∈ Y, ∃ w ∈ X, D' y w := by
        by_contra hall; push Not at hall
        apply he0; unfold arcCount; refine Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact hall y hy w (Finset.mem_inter.mp hw).2 (mem_outN.mp (Finset.mem_inter.mp hw).1)
      obtain ⟨y₀, hy₀, w₀, hw₀, h0⟩ := hex
      have hrest : ∀ y ∈ Y, y ≠ y₀ → 2 ≤ (outN D' y ∩ Y).card := by
        intro y hy hne
        have hyx0 : (outN D' y ∩ X).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          exact hne (hYX_unique y hy w (Finset.mem_inter.mp hw).2 (mem_outN.mp (Finset.mem_inter.mp hw).1) y₀ hy₀ w₀ hw₀ h0).1
        have := hy_ge2 y hy; omega
      have hy0_x1 : (outN D' y₀ ∩ X).card = 1 := by
        have hle : (outN D' y₀ ∩ X).card ≤ arcCount D' Y X := by
          unfold arcCount; exact Finset.single_le_sum (f := fun u => (outN D' u ∩ X).card) (fun _ _ => Nat.zero_le _) hy₀
        have hge : 1 ≤ (outN D' y₀ ∩ X).card := Finset.card_pos.mpr ⟨w₀, Finset.mem_inter.mpr ⟨mem_outN.mpr h0, hw₀⟩⟩
        omega
      have hy0_y1 : (outN D' y₀ ∩ Y).card = 1 := by
        have hge1 : 1 ≤ (outN D' y₀ ∩ Y).card := by have := hy_ge2 y₀ hy₀; omega
        by_contra hne1
        obtain ⟨y, hy, hy1⟩ := exists_outdeg_le_one_of_card_le_six D' hf'
          (Finset.card_pos.mp (by rw [hYc]; decide)) (by rw [hYc])
        by_cases hyy : y = y₀
        · subst hyy; omega
        · have := hrest y hy hyy; omega
      exact not_n6_one_deg1_five_deg2 D' hf' hYc hy₀ hy0_y1 hrest
  · by_cases ht9 : Z₀.card = 9
    · -- Case t = 9: ∑_{x ∈ X} d⁻(x) ≤ 4 |X₂| + 7 |X₃| = 32 + 3 |X₃| ≤ 44 < 48!
      have hsum_le : ∑ x ∈ X, (inN D' x).card ≤ 4 * X₂.card + 7 * X₃.card := by
        rw [← hX_part, Finset.sum_union hX_disj]
        have h1 : ∑ x ∈ X₂, (inN D' x).card ≤ 4 * X₂.card := by
          calc ∑ x ∈ X₂, (inN D' x).card ≤ ∑ _x ∈ X₂, 4 :=
                Finset.sum_le_sum fun x hx => by have := hX2_in x hx; omega
            _ = 4 * X₂.card := by simp [mul_comm]
        have h2 : ∑ x ∈ X₃, (inN D' x).card ≤ 7 * X₃.card := by
          calc ∑ x ∈ X₃, (inN D' x).card ≤ ∑ _x ∈ X₃, 7 :=
                Finset.sum_le_sum fun x hx => (hX3_in x hx).1
            _ = 7 * X₃.card := by simp [mul_comm]
        omega
      omega
    · by_cases ht8 : Z₀.card = 8
      · -- Case t = 8: ∑_{x ∈ X} d⁻(x) ≤ 5 |X₂| + 7 |X₃| ≤ 48, and if |X₃| = 4 at least one x ∈ X₃ has d⁻ ≤ 6!
        have hsum_X2 : ∑ x ∈ X₂, (inN D' x).card ≤ 5 * X₂.card := by
          calc ∑ x ∈ X₂, (inN D' x).card ≤ ∑ _x ∈ X₂, 5 :=
                Finset.sum_le_sum fun x hx => by have := hX2_in x hx; omega
            _ = 5 * X₂.card := by simp [mul_comm]
        by_cases h4 : X₃.card = 4
        · -- Show ∃ x₀ ∈ X₃ with d⁻(x₀) ≤ 6!
          have hex6 : ∃ x₀ ∈ X₃, (inN D' x₀).card ≤ 6 := by
            by_cases he0 : arcCount D' Y X = 0
            · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < X₃.card)
              have hd3 : (outN D' x₀ ∩ X).card = 3 := by
                by_contra hne
                have hstrict : ∑ w ∈ X₃, 2 < ∑ w ∈ X₃, ((outN D' w ∩ X).card - 1) :=
                  Finset.sum_lt_sum (fun w hw => by have := (Finset.mem_filter.mp hw).2; omega)
                    ⟨x₀, hx₀, by have := (Finset.mem_filter.mp hx₀).2; omega⟩
                simp [h4] at hstrict; omega
              exact ⟨x₀, hx₀, (hX3_in x₀ hx₀).2.1 he0 hd3⟩
            · have hex : ∃ y ∈ Y, ∃ w ∈ X, D' y w := by
                by_contra hall; push Not at hall
                apply he0; unfold arcCount; refine Finset.sum_eq_zero fun y hy => ?_
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro w hw; exact hall y hy w (Finset.mem_inter.mp hw).2 (mem_outN.mp (Finset.mem_inter.mp hw).1)
              obtain ⟨y₀, hy₀, w₀, hw₀, h0⟩ := hex
              obtain ⟨hw₀3, _, _, _, hnwX2⟩ := hYX_struct y₀ hy₀ w₀ hw₀ h0
              exact ⟨w₀, hw₀3, (hX3_in w₀ hw₀3).2.2 hnwX2⟩
          obtain ⟨x₀, hx₀, hx₀6⟩ := hex6
          have hsum_X3 : ∑ x ∈ X₃, (inN D' x).card < 7 * X₃.card := by
            have hs : ∑ x ∈ X₃, (inN D' x).card < ∑ _x ∈ X₃, 7 :=
              Finset.sum_lt_sum (fun x hx => (hX3_in x hx).1) ⟨x₀, hx₀, by omega⟩
            simpa [mul_comm] using hs
          rw [← hX_part, Finset.sum_union hX_disj] at hsumX_ge48
          omega
        · have hsum_X3 : ∑ x ∈ X₃, (inN D' x).card ≤ 7 * X₃.card := by
            calc ∑ x ∈ X₃, (inN D' x).card ≤ ∑ _x ∈ X₃, 7 := Finset.sum_le_sum fun x hx => (hX3_in x hx).1
              _ = 7 * X₃.card := by simp [mul_comm]
          rw [← hX_part, Finset.sum_union hX_disj] at hsumX_ge48
          omega
      · -- **FINAL CASE: `t = Z₀.card = 7`!**
        have ht7 : Z₀.card = 7 := by omega
        -- Universal Z₀-layer arc bound gives `20 ≤ e(Z₀, X₃) + e(Y, X) + e(Y, Y)`!
        have hZ0_bound := universal_Z0_arc_bound D' hf' ho' hn24' v
        dsimp only at hZ0_bound
        change Z₀.card * Z₀.card + 2 * 8 * Y.card ≤
          2 * (arcCount D' Y X + arcCount D' Z₀ X + arcCount D' Y Y) + Z₀.card * (2 * 8 - 1) at hZ0_bound
        rw [ht7, hYc, heZ0X_eq] at hZ0_bound
        have h20 : 20 ≤ arcCount D' Z₀ X₃ + arcCount D' Y X + arcCount D' Y Y := by omega
        -- For every x ∈ X₃ and every y ∈ outN D' x ∩ Y: outN D' y ∩ Z₀ is disjoint from inN D' x ∩ Z₀!
        have hxZ0_le : ∀ x ∈ X₃, ∀ y ∈ outN D' x ∩ Y,
            (inN D' x ∩ Z₀).card + (outN D' y ∩ Z₀).card ≤ 7 := by
          intro x hx y hy
          have hd : Disjoint (inN D' x ∩ Z₀) (outN D' y ∩ Z₀) := by
            rw [Finset.disjoint_left]; intro z h1 h2
            exact isQFree_no_tri le_rfl hf' (mem_outN.mp (Finset.mem_inter.mp hy).1)
              (mem_outN.mp (Finset.mem_inter.mp h2).1) (mem_inN.mp (Finset.mem_inter.mp h1).1)
          have hsub : (inN D' x ∩ Z₀) ∪ (outN D' y ∩ Z₀) ⊆ Z₀ :=
            Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, ht7] at hc; exact hc
        by_cases he0 : arcCount D' Y X = 0
        · -- Subcase e(Y, X) = 0: D'[Y] is sinkless ⇒ e(Y, Y) ≤ 13 ⇒ 7 ≤ e(Z₀, X₃)!
          have hY_sinkless : ∀ y ∈ Y, 1 ≤ (outN D' y ∩ Y).card := by
            intro y hy
            have hsp := hY_split y hy
            have hyx0 : (outN D' y ∩ X).card = 0 := by
              have hle : (outN D' y ∩ X).card ≤ arcCount D' Y X := by
                unfold arcCount; exact Finset.single_le_sum (f := fun u => (outN D' u ∩ X).card) (fun _ _ => Nat.zero_le _) hy
              omega
            have hle7 : (outN D' y ∩ Z₀).card ≤ 7 := ht7 ▸ Finset.card_le_card Finset.inter_subset_right
            omega
          have hYY13 : arcCount D' Y Y ≤ 13 := by
            have h := arcCount_self_le_sub_four_of_sinkless D' hf' Y (Finset.card_pos.mp (by omega)) hY_sinkless
            rw [hYc] at h; omega
          -- Meanwhile, 3 * (inN D' x ∩ Z₀).card ≤ 2 * ((outN D' x ∩ X).card - 1) for every x ∈ X₃!
          have h32 : ∀ x ∈ X₃, 3 * (inN D' x ∩ Z₀).card ≤ 2 * ((outN D' x ∩ X).card - 1) := by
            intro x hx
            obtain ⟨hxX, hx3⟩ := Finset.mem_filter.mp hx
            have hsp := hX_split x hxX
            have hd_le7 : (outN D' x ∩ X).card ≤ 7 := by
              have hsub : outN D' x ∩ X ⊆ X.erase x := by
                intro w hw; obtain ⟨hxw, hwX⟩ := Finset.mem_inter.mp hw
                have hxw' : D' x w := mem_outN.mp hxw
                exact Finset.mem_erase.mpr ⟨fun h => isQFree_irrefl (by decide) hf' x (h ▸ hxw'), hwX⟩
              have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hxX, hXc] at this; exact this
            obtain ⟨y, hy, hy_deg⟩ := hY_best (outN D' x ∩ Y) Finset.inter_subset_right
              (Finset.card_pos.mp (by omega))
            have hyY : y ∈ Y := (Finset.mem_inter.mp hy).2
            have hy_sp := hY_split y hyY
            have hyx0 : (outN D' y ∩ X).card = 0 := by
              have hle : (outN D' y ∩ X).card ≤ arcCount D' Y X := by
                unfold arcCount; exact Finset.single_le_sum (f := fun u => (outN D' u ∩ X).card) (fun _ _ => Nat.zero_le _) hyY
              omega
            have hxz := hxZ0_le x hx y hy
            by_cases h3y : (outN D' x ∩ Y).card ≤ 3
            · rw [ite_eq_left_iff.mpr (fun h => absurd h3y h)] at hy_deg; omega
            · rw [ite_eq_right_iff.mpr (fun h => absurd h h3y)] at hy_deg; omega
          have hsum_32 : 3 * arcCount D' Z₀ X₃ ≤ 2 * ∑ x ∈ X₃, ((outN D' x ∩ X).card - 1) := by
            rw [arcCount_eq_sum_inN, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_le_sum h32
          omega
        · -- Subcase e(Y, X) = 1: unique y₀ ∈ Y, w₀ ∈ X₃, |X₃| = 4, ∀ x ∈ X₃, d⁺_X(x) = 3!
          have he1 : arcCount D' Y X = 1 := by omega
          have hex : ∃ y ∈ Y, ∃ w ∈ X, D' y w := by
            by_contra hall; push Not at hall
            apply he0; unfold arcCount; refine Finset.sum_eq_zero fun y hy => ?_
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; exact hall y hy w (Finset.mem_inter.mp hw).2 (mem_outN.mp (Finset.mem_inter.mp hw).1)
          obtain ⟨y₀, hy₀, w₀, hw₀, h0⟩ := hex
          obtain ⟨hw₀3, hX3_4, hall3, _, _⟩ := hYX_struct y₀ hy₀ w₀ hw₀ h0
          have hyX_eq : ∀ y ∈ Y, (outN D' y ∩ X).card = if y = y₀ then 1 else 0 := by
            intro y hy
            by_cases hyy : y = y₀
            · subst hyy
              have hle : (outN D' y ∩ X).card ≤ arcCount D' Y X := by
                unfold arcCount; exact Finset.single_le_sum (f := fun u => (outN D' u ∩ X).card) (fun _ _ => Nat.zero_le _) hy
              have hge : 1 ≤ (outN D' y ∩ X).card := Finset.card_pos.mpr ⟨w₀, Finset.mem_inter.mpr ⟨mem_outN.mpr h0, hw₀⟩⟩
              simp; omega
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hyy), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro w hw
              exact hyy (hYX_unique y hy w (Finset.mem_inter.mp hw).2 (mem_outN.mp (Finset.mem_inter.mp hw).1) y₀ hy₀ w₀ hw₀ h0).1
          by_cases hy0_sink : (outN D' y₀ ∩ Y).card = 0
          · -- Subcase (a): y₀ is a sink of D'[Y]! Then d⁺_{Z₀}(y₀) = 7!
            have hy0_Z7 : (outN D' y₀ ∩ Z₀).card = 7 := by
              have := hY_split y₀ hy₀; have := hyX_eq y₀ hy₀; simp at this; omega
            -- For every x ∈ X₃: if x → y₀ then (inN D' x ∩ Z₀).card = 0; else (inN D' x ∩ Z₀).card ≤ 1!
            have hx_le1 : ∀ x ∈ X₃, (inN D' x ∩ Z₀).card ≤ 1 ∧ (D' x y₀ → (inN D' x ∩ Z₀).card = 0) := by
              intro x hx
              have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
              have h5 : (outN D' x ∩ Y).card = 5 := by
                have := hX_split x hxX; have := hall3 x hx; omega
              refine ⟨?_, fun hxy0 => ?_⟩
              · by_cases hxy0 : D' x y₀
                · have := hxZ0_le x hx y₀ (Finset.mem_inter.mpr ⟨mem_outN.mpr hxy0, hy₀⟩); omega
                · -- x points to ALL 5 of Y.erase y₀!
                  have heq : outN D' x ∩ Y = Y.erase y₀ := by
                    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_erase_of_mem hy₀, hYc, h5])
                    intro y hy; obtain ⟨hxy, hyY⟩ := Finset.mem_inter.mp hy
                    exact Finset.mem_erase.mpr ⟨fun h => hxy0 (h ▸ mem_outN.mp hxy), hyY⟩
                  obtain ⟨y, hy, hy1⟩ := exists_outdeg_le_one_of_card_le_six D' hf'
                    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy₀, hYc]; decide))
                    (by rw [Finset.card_erase_of_mem hy₀, hYc]; decide)
                  obtain ⟨hyne, hyY⟩ := Finset.mem_erase.mp hy
                  have hy_inY : (outN D' y ∩ Y).card ≤ 2 := by
                    have hsub : outN D' y ∩ Y ⊆ (outN D' y ∩ Y.erase y₀) ∪ {y₀} := by
                      intro w hw; obtain ⟨hyw, hwY⟩ := Finset.mem_inter.mp hw
                      by_cases hwy : w = y₀
                      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwy)
                      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyw, Finset.mem_erase.mpr ⟨hwy, hwY⟩⟩)
                    have hc1 := Finset.card_le_card hsub
                    have hc2 := Finset.card_union_le (outN D' y ∩ Y.erase y₀) {y₀}
                    rw [Finset.card_singleton] at hc2; omega
                  have hy_sp := hY_split y hyY
                  have hyx0 := hyX_eq y hyY; rw [ite_eq_right_iff.mpr (fun h => absurd h hyne)] at hyx0
                  have hxz := hxZ0_le x hx y (heq.symm ▸ hy)
                  omega
              · have := hxZ0_le x hx y₀ (Finset.mem_inter.mpr ⟨mem_outN.mpr hxy0, hy₀⟩); omega
            have hZ0X3_le4 : arcCount D' Z₀ X₃ ≤ 4 := by
              rw [arcCount_eq_sum_inN]
              calc ∑ x ∈ X₃, (inN D' x ∩ Z₀).card ≤ ∑ _x ∈ X₃, 1 := Finset.sum_le_sum fun x hx => (hx_le1 x hx).1
                _ = 4 := by simp [hX3_4]
            have hYY15 : arcCount D' Y Y ≤ 15 := by
              have := arcCount_self_le D' hf' Y; rw [hYc] at this; omega
            -- Forces EXACT equality: e(Y, Y) = 15 AND e(Z₀, X₃) = 4!
            have hYY_eq15 : arcCount D' Y Y = 15 := by omega
            have hZ0X3_eq4 : arcCount D' Z₀ X₃ = 4 := by omega
            -- Since e(Y, Y) = 15 (a 3-free tournament on Y), Y.erase y₀ (size 5) is also a 3-free tournament!
            -- So Y.erase y₀ has a sink y₁ (d⁺_{Y.erase y₀}(y₁) = 0, hence d⁺_Y(y₁) ≤ 1 ⇒ d⁺_{Z₀}(y₁) = 7)!
            have hY_tourn : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → D' a b ∨ D' b a := by
              by_contra hnot
              push Not at hnot
              obtain ⟨a, haY, b, hbY, hab, hnab, hnba⟩ := hnot
              -- Missing one undirected pair drops 2 * arcCount D' Y Y ≤ 30 - 2 = 28, contradicting 2 * 15 = 30!
              have hrev := arcCount_eq_sum_inN D' Y Y
              have h2 : 2 * arcCount D' Y Y = ∑ u ∈ Y, ((outN D' u ∩ Y).card + (inN D' u ∩ Y).card) := by
                rw [Finset.sum_add_distrib, ← hrev]; unfold arcCount; omega
              have hle_each : ∀ u ∈ Y, (outN D' u ∩ Y).card + (inN D' u ∩ Y).card ≤ 5 := by
                intro u hu
                have hd : Disjoint (outN D' u ∩ Y) (inN D' u ∩ Y) := by
                  rw [Finset.disjoint_left]; intro w h1 h2
                  exact isQFree_asym (by decide) hf' (mem_outN.mp (Finset.mem_inter.mp h1).1)
                    (mem_inN.mp (Finset.mem_inter.mp h2).1)
                have hsub : (outN D' u ∩ Y) ∪ (inN D' u ∩ Y) ⊆ Y.erase u := by
                  intro w hw; rcases Finset.mem_union.mp hw with h | h
                  · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
                    have h1' : D' u w := mem_outN.mp h1
                    exact Finset.mem_erase.mpr ⟨fun he => isQFree_irrefl (by decide) hf' u (he ▸ h1'), h2⟩
                  · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
                    have h1' : D' w u := mem_inN.mp h1
                    exact Finset.mem_erase.mpr ⟨fun he => isQFree_irrefl (by decide) hf' u (he ▸ h1'), h2⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hu, hYc] at hc; exact hc
              have ha_lt : (outN D' a ∩ Y).card + (inN D' a ∩ Y).card ≤ 4 := by
                have hd : Disjoint (outN D' a ∩ Y) (inN D' a ∩ Y) := by
                  rw [Finset.disjoint_left]; intro w h1 h2
                  exact isQFree_asym (by decide) hf' (mem_outN.mp (Finset.mem_inter.mp h1).1)
                    (mem_inN.mp (Finset.mem_inter.mp h2).1)
                have hsub : (outN D' a ∩ Y) ∪ (inN D' a ∩ Y) ⊆ (Y.erase a).erase b := by
                  intro w hw; rcases Finset.mem_union.mp hw with h | h
                  · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
                    have h1' : D' a w := mem_outN.mp h1
                    refine Finset.mem_erase.mpr ⟨fun hb => hnab (hb ▸ h1'),
                      Finset.mem_erase.mpr ⟨fun he => isQFree_irrefl (by decide) hf' a (he ▸ h1'), h2⟩⟩
                  · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
                    have h1' : D' w a := mem_inN.mp h1
                    refine Finset.mem_erase.mpr ⟨fun hb => hnba (hb ▸ h1'),
                      Finset.mem_erase.mpr ⟨fun he => isQFree_irrefl (by decide) hf' a (he ▸ h1'), h2⟩⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_union_of_disjoint hd,
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbY⟩),
                  Finset.card_erase_of_mem haY, hYc] at hc; exact hc
              have hstrict : ∑ u ∈ Y, ((outN D' u ∩ Y).card + (inN D' u ∩ Y).card) < ∑ _u ∈ Y, 5 :=
                Finset.sum_lt_sum hle_each ⟨a, haY, by omega⟩
              simp [hYc] at hstrict; omega
            -- Every 3-free tournament on Y.erase y₀ (nonempty!) has a sink y₁:
            obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := Finset.exists_min_image (Y.erase y₀)
              (fun y => (outN D' y ∩ Y.erase y₀).card)
              (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy₀, hYc]; decide))
            have hy₁_deg0 : (outN D' y₁ ∩ Y.erase y₀).card = 0 := by
              by_contra hpos
              obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
              obtain ⟨hy₁u, huE⟩ := Finset.mem_inter.mp hu
              have hy₁u' : D' y₁ u := mem_outN.mp hy₁u
              have hsub : outN D' u ∩ Y.erase y₀ ⊆ (outN D' y₁ ∩ Y.erase y₀).erase u := by
                intro w hw; obtain ⟨huw, hwE⟩ := Finset.mem_inter.mp hw
                have huw' : D' u w := mem_outN.mp huw
                have hwu : w ≠ u := fun h => isQFree_irrefl (by decide) hf' u (h ▸ huw')
                have hwy₁ : w ≠ y₁ := fun h => isQFree_asym (by decide) hf' hy₁u' (h ▸ huw')
                have hnwy₁ : ¬ D' w y₁ := isQFree_no_tri le_rfl hf' hy₁u' huw'
                have hy₁w : D' y₁ w := (hY_tourn y₁ (Finset.mem_of_mem_erase hy₁_mem) w
                  (Finset.mem_of_mem_erase hwE) hwy₁.symm).resolve_right hnwy₁
                exact Finset.mem_erase.mpr ⟨hwu, Finset.mem_inter.mpr ⟨mem_outN.mpr hy₁w, hwE⟩⟩
              have hc1 := Finset.card_le_card hsub
              have hc2 := Finset.card_erase_of_mem hu
              have hmin := hy₁_min u huE
              omega
            obtain ⟨hy₁ne, hy₁Y⟩ := Finset.mem_erase.mp hy₁_mem
            have hy₁_inY : (outN D' y₁ ∩ Y).card ≤ 1 := by
              have hsub : outN D' y₁ ∩ Y ⊆ (outN D' y₁ ∩ Y.erase y₀) ∪ {y₀} := by
                intro w hw; obtain ⟨h1, hwY⟩ := Finset.mem_inter.mp hw
                by_cases hwy : w = y₀
                · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwy)
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, Finset.mem_erase.mpr ⟨hwy, hwY⟩⟩)
              have hc1 := Finset.card_le_card hsub
              have hc2 := Finset.card_union_le (outN D' y₁ ∩ Y.erase y₀) {y₀}
              rw [hy₁_deg0, Finset.card_singleton] at hc2; omega
            have hy₁_Z7 : (outN D' y₁ ∩ Z₀).card = 7 := by
              have hsp := hY_split y₁ hy₁Y
              have hyx0 := hyX_eq y₁ hy₁Y; rw [ite_eq_right_iff.mpr (fun h => absurd h hy₁ne)] at hyx0
              have hle7 : (outN D' y₁ ∩ Z₀).card ≤ 7 := ht7 ▸ Finset.card_le_card Finset.inter_subset_right
              omega
            -- Since arcCount D' Z₀ X₃ = 4 and each x ∈ X₃ has ≤ 1, EVERY x ∈ X₃ has (inN D' x ∩ Z₀).card = 1,
            -- so NO x ∈ X₃ points to y₀, hence EVERY x ∈ X₃ points to ALL of Y.erase y₀, including y₁!
            obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < X₃.card)
            have hx0_1 : (inN D' x₀ ∩ Z₀).card = 1 := by
              by_contra hne1
              have hlt1 : (inN D' x₀ ∩ Z₀).card < 1 := lt_of_le_of_ne (hx_le1 x₀ hx₀).1 hne1
              have hstrict : ∑ x ∈ X₃, (inN D' x ∩ Z₀).card < ∑ _x ∈ X₃, 1 :=
                Finset.sum_lt_sum (fun x hx => (hx_le1 x hx).1) ⟨x₀, hx₀, hlt1⟩
              rw [← arcCount_eq_sum_inN] at hstrict; simp [hX3_4] at hstrict; omega
            have hnx0y0 : ¬ D' x₀ y₀ := fun h => by have := (hx_le1 x₀ hx₀).2 h; omega
            have h5 : (outN D' x₀ ∩ Y).card = 5 := by
              have := hX_split x₀ (Finset.mem_filter.mp hx₀).1; have := hall3 x₀ hx₀; omega
            have heq : outN D' x₀ ∩ Y = Y.erase y₀ := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_erase_of_mem hy₀, hYc, h5])
              intro y hy; obtain ⟨hxy, hyY⟩ := Finset.mem_inter.mp hy
              exact Finset.mem_erase.mpr ⟨fun h => hnx0y0 (h ▸ mem_outN.mp hxy), hyY⟩
            have hx0y1 : y₁ ∈ outN D' x₀ ∩ Y := heq.symm ▸ hy₁_mem
            have hcontr := hxZ0_le x₀ hx₀ y₁ hx0y1
            omega
          · -- Subcase (b): 1 ≤ (outN D' y₀ ∩ Y).card, so D'[Y] is sinkless ⇒ e(Y, Y) ≤ 13 ⇒ 6 ≤ e(Z₀, X₃)!
            have hY_sinkless : ∀ y ∈ Y, 1 ≤ (outN D' y ∩ Y).card := by
              intro y hy
              by_cases hyy : y = y₀
              · rw [hyy]; omega
              · have hsp := hY_split y hy
                have hyx0 := hyX_eq y hy; rw [ite_eq_right_iff.mpr (fun h => absurd h hyy)] at hyx0
                have hle7 : (outN D' y ∩ Z₀).card ≤ 7 := ht7 ▸ Finset.card_le_card Finset.inter_subset_right
                omega
            have hYY13 : arcCount D' Y Y ≤ 13 := by
              have h := arcCount_self_le_sub_four_of_sinkless D' hf' Y (Finset.card_pos.mp (by omega)) hY_sinkless
              rw [hYc] at h; omega
            -- Show every x ∈ X₃ has (inN D' x ∩ Z₀).card ≤ 1!
            have hx_le1 : ∀ x ∈ X₃, (inN D' x ∩ Z₀).card ≤ 1 := by
              intro x hx
              by_contra hge2
              have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
              have h5 : (outN D' x ∩ Y).card = 5 := by
                have := hX_split x hxX; have := hall3 x hx; omega
              -- Every y ∈ outN D' x ∩ Y must have (outN D' y ∩ Z₀).card ≤ 5, hence 3 ≤ d⁺_Y(y) + d⁺_X(y)!
              have h3each : ∀ y ∈ outN D' x ∩ Y, 3 ≤ (outN D' y ∩ Y).card + (outN D' y ∩ X).card := by
                intro y hy
                have hxz := hxZ0_le x hx y hy
                have hsp := hY_split y (Finset.mem_inter.mp hy).2
                omega
              -- Plus the 6th vertex y_miss ∈ Y \ (outN D' x ∩ Y) has ≥ 1 in Y!
              have hmiss : (Y \ (outN D' x ∩ Y)).card = 1 := by
                rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hYc, h5]
              obtain ⟨ym, hym⟩ := Finset.card_eq_one.mp hmiss
              have hym_mem : ym ∈ Y \ (outN D' x ∩ Y) := hym ▸ Finset.mem_singleton_self ym
              have hymY : ym ∈ Y := (Finset.mem_sdiff.mp hym_mem).1
              have hpartY : (outN D' x ∩ Y) ∪ {ym} = Y := by
                rw [← hym, Finset.union_sdiff_of_subset Finset.inter_subset_right]
              have hdisjY : Disjoint (outN D' x ∩ Y) {ym} := by
                rw [Finset.disjoint_singleton_right]
                exact (Finset.mem_sdiff.mp hym_mem).2
              have hsum_ge16 : 16 ≤ arcCount D' Y Y + arcCount D' Y X := by
                have hsplit_sum : arcCount D' Y Y + arcCount D' Y X =
                    (∑ y ∈ outN D' x ∩ Y, ((outN D' y ∩ Y).card + (outN D' y ∩ X).card)) +
                    ((outN D' ym ∩ Y).card + (outN D' ym ∩ X).card) := by
                  unfold arcCount
                  rw [← Finset.sum_add_distrib]
                  nth_rw 1 [← hpartY]
                  rw [Finset.sum_union hdisjY, Finset.sum_singleton]
                have h15 : 15 ≤ ∑ y ∈ outN D' x ∩ Y, ((outN D' y ∩ Y).card + (outN D' y ∩ X).card) := by
                  calc 15 = ∑ _y ∈ outN D' x ∩ Y, 3 := by simp [h5]
                    _ ≤ ∑ y ∈ outN D' x ∩ Y, ((outN D' y ∩ Y).card + (outN D' y ∩ X).card) :=
                      Finset.sum_le_sum h3each
                have h1m : 1 ≤ (outN D' ym ∩ Y).card := hY_sinkless ym hymY
                omega
              omega
            have hZ0X3_le4 : arcCount D' Z₀ X₃ ≤ 4 := by
              rw [arcCount_eq_sum_inN]
              calc ∑ x ∈ X₃, (inN D' x ∩ Z₀).card ≤ ∑ _x ∈ X₃, 1 := Finset.sum_le_sum hx_le1
                _ = 4 := by simp [hX3_4]
            omega

/-- **Master Theorem: Unconditional Literal CH(3) for ALL `1 ≤ r ≤ 8` (`n ≥ 3r + 1`):**
    Zero computer search, zero `sorry`, standard axioms only. -/
theorem ch3_of_le_eight [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    {r : ℕ} (hr1 : 1 ≤ r) (hr8 : r ≤ 8) (ho : ∀ v, r ≤ (outN D v).card) :
    3 * r + 1 ≤ Fintype.card V := by
  by_cases h6 : r ≤ 6
  · exact ch3_of_le_six D hf hr1 h6 ho
  · by_cases h7 : r = 7
    · subst h7; exact ch3_r7 D hf ho
    · have h8 : r = 8 := by omega
      subst h8; exact ch3_r8 D hf ho

end Core

end CH3SmallR

/-- **Every least literal `CH(3)` counterexample has `r ≥ 9` and `n ≥ 25`**
    (every `1 ≤ r ≤ 8` and every `n ≤ 24` is closed unconditionally by `CH3SmallR.ch3_of_le_eight`). -/
theorem LeastLiteralCHCounterexample.r_ge_nine_q3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n) :
    9 ≤ r ∧ 25 ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, O.hn⟩⟩
  have hr9 : 9 ≤ r := by
    by_contra hlt
    have hr8 : r ≤ 8 := by omega
    have hbig := CH3SmallR.ch3_of_le_eight O.adj O.hfree O.hr hr8 O.hdeg
    rw [Fintype.card_fin] at hbig
    have := O.hnq
    omega
  have hn25 : 25 ≤ n := by
    have ho8 : ∀ v : Fin n, 8 ≤ (outN O.adj v).card := fun v =>
      (by omega : 8 ≤ r).trans (O.hdeg v)
    have hbig := CH3SmallR.ch3_of_le_eight O.adj O.hfree (by decide : 1 ≤ 8) le_rfl ho8
    rw [Fintype.card_fin] at hbig
    omega
  exact ⟨hr9, hn25⟩


end

end LeanCH.DirectCapstone
