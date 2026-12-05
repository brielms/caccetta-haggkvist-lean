import checkpoints.shen_extension.ReturnPruning
import checkpoints.shen_extension.BoundaryParentQuota

namespace LeanCH.BR.ReturnPruning
open Finset BRq2 BRq3 BR45 BRsGen FragmentScoreEquality

/-- Retain only neutral vertices reached by an original head. -/
def middles (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) :=
  (turnInterior D U x).filter (fun j => ((inN D U j) ∩ outN D U x).Nonempty)

theorem costly_return {D U t x A} (none : ¬ ParentExit D U t x)
    (c : OneShortCarrier D U 3 t x) (ap : A ⊆ inN D U x) (large : 3 ≤ A.card) :
    ∃ h ∈ outN D U x, ∃ j ∈ middles D U x, ∃ p ∈ A,
      D h j = true ∧ D j p = true ∧ (outN D U j).card < t+(outN D A j).card := by
  have bound : A.card ≤ 3*(affected D U A t x).card+2 :=
    Nat.le_of_not_gt (fun overrun => none ⟨A,ap,overrun⟩)
  obtain ⟨h,ha⟩ := card_pos.mp (show 0 < (affected D U A t x).card by omega)
  obtain ⟨hh,unpaidH⟩ := mem_filter.mp ha
  have ne : h ≠ x := fun eq => loopfree c.free (by decide) c.marked (eq ▸ (mem_outN.mp hh).2)
  have := c.other h (outN_subset hh) ne
  obtain ⟨j,jh⟩ := card_pos.mp (show 0 < (unpaid D U A t h).card by omega)
  obtain ⟨jn,p,pa,hj,jp⟩ := unpaid_route c ap hh jh
  refine ⟨h,hh,j,mem_filter.mpr ⟨jn,h,mem_inter.mpr ⟨mem_inN.mpr ⟨outN_subset hh,hj⟩,hh⟩⟩,
    p,pa,hj,jp,(mem_filter.mp jh).2⟩

/-- Number of k-subsets on p labels that can overdraw a row of slack s
having d outgoing neighbors among those labels. -/
def capacity (p d s k : ℕ) :=
  ∑ l ∈ (range (k+1)).filter (fun l => s < l), d.choose l * (p-d).choose (k-l)

private theorem covers_card {P N : Finset ℕ} (np : N ⊆ P) (s k : ℕ) :
    ((P.powersetCard k).filter (fun A => s < (A ∩ N).card)).card ≤ capacity P.card N.card s k := by
  classical
  let counts := (range (k+1)).filter (fun l => s < l)
  let choices (l : ℕ) := (N.powersetCard l) ×ˢ ((P \ N).powersetCard (k-l))
  let merge (b : Finset ℕ × Finset ℕ) := b.1 ∪ b.2
  have sub : (P.powersetCard k).filter (fun A => s < (A ∩ N).card) ⊆
      counts.biUnion (fun l => (choices l).image merge) := by
    intro A am
    obtain ⟨ak,overrun⟩ := mem_filter.mp am
    obtain ⟨ap,ac⟩ := mem_powersetCard.mp ak
    let l := (A ∩ N).card
    have lim := card_le_card (inter_subset_left : A ∩ N ⊆ A)
    have count := card_sdiff_add_card_inter A N
    refine mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_range.mpr (by dsimp [l]; omega),overrun⟩,
      mem_image.mpr ⟨(A ∩ N,A \ N),mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩,
        mem_powersetCard.mpr ⟨?_,by dsimp [l]; omega⟩⟩,?_⟩⟩
    · intro z zm
      exact mem_sdiff.mpr ⟨ap (mem_sdiff.mp zm).1,(mem_sdiff.mp zm).2⟩
    · ext z
      simp [merge]
      tauto
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ l ∈ counts, ((choices l).image merge).card := card_biUnion_le
    _ ≤ ∑ l ∈ counts, (choices l).card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp [choices,counts,capacity,card_sdiff_of_subset np]

/-- A simultaneous count over every k-subset of the same parent bank.
Each candidate is charged to a neutral vertex on an actual two-step return. -/
theorem counting {D U t x P} (none : ¬ ParentExit D U t x) (c : OneShortCarrier D U 3 t x)
    (pp : P ⊆ inN D U x) {k : ℕ} (three : 3 ≤ k) :
    P.card.choose k ≤ ∑ j ∈ middles D U x,
      capacity P.card (outN D P j).card ((outN D U j).card-t) k := by
  classical
  let sets (j : ℕ) := (P.powersetCard k).filter (fun A =>
    (outN D U j).card-t < (A ∩ outN D P j).card)
  have cover : P.powersetCard k ⊆ (middles D U x).biUnion sets := by
    intro A ak
    obtain ⟨ap,ac⟩ := mem_powersetCard.mp ak
    obtain ⟨h,_,j,jm,p,_,_,_,cost⟩ := costly_return none c (ap.trans pp) (ac ▸ three)
    have row : outN D A j = A ∩ outN D P j := by
      ext a
      simp only [mem_outN,mem_inter]
      tauto_set
    have ne : j ≠ x := fun eq => (mem_sdiff.mp (mem_filter.mp jm).1).2 (eq ▸ mem_insert_self _ _)
    have := c.other j (mem_sdiff.mp (mem_filter.mp jm).1).1 ne
    rw [row] at cost
    exact mem_biUnion.mpr ⟨j,jm,mem_filter.mpr ⟨ak,by omega⟩⟩
  calc
    P.card.choose k = (P.powersetCard k).card := (card_powersetCard ..).symm
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ j ∈ middles D U x, (sets j).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun j _ => covers_card outN_subset _ _

/-- A sparse return family is an explicit supplier for the registered
parent exit, even when no particular parent subset was picked in advance. -/
theorem exit_of_count {D U t x P} (c : OneShortCarrier D U 3 t x)
    (pp : P ⊆ inN D U x) {k : ℕ} (three : 3 ≤ k)
    (few : (∑ j ∈ middles D U x, capacity P.card (outN D P j).card ((outN D U j).card - t) k) <
      P.card.choose k) : ParentExit D U t x := by
  by_contra none
  exact (Nat.not_lt_of_ge (counting none c pp three)) few

/-- A triple can overdraw a row of slack one and width two only by
including both of its neighbors. A row with slack at least three is free. -/
private theorem triple_capacity {p d s : ℕ} (noSingle : s = 0 → d = 0)
    (noWide : s ≤ 2 → d ≤ 2) :
    capacity p d s 3 ≤ if s=1 ∧ d=2 then p-2 else 0 := by
  by_cases large : 3 ≤ s
  · have empty : (range (3+1)).filter (fun i => s < i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i h
      obtain ⟨r,l⟩ := mem_filter.mp h
      have := mem_range.mp r
      omega
    simp [capacity,empty]
  have sd : s ≤ 2 := by omega
  have dd := noWide sd
  interval_cases s <;> interval_cases d <;>
    norm_num [capacity,sum_filter,sum_range_succ,Nat.choose] at *

def pairRows (D : CH.Digraph) (U P : Finset ℕ) (t x : ℕ) :=
  (middles D U x).filter (fun j =>
    (outN D U j).card = t+1 ∧ (outN D P j).card = 2)

/-- When no tight return reaches P and no row with at most two spare arcs
has three parents in P, only the named one-spare two-parent rows count. -/
theorem sparse_triples {D U t x P} (none : ¬ ParentExit D U t x)
    (c : OneShortCarrier D U 3 t x) (pp : P ⊆ inN D U x)
    (loose : ∀ j ∈ middles D U x, (outN D U j).card = t → (outN D P j).card = 0)
    (thin : ∀ j ∈ middles D U x, (outN D U j).card ≤ t + 2 → (outN D P j).card ≤ 2) :
    P.card.choose 3 ≤ (pairRows D U P t x).card*(P.card-2) := by
  apply (counting none c pp (by decide : 3 ≤ 3)).trans
  calc
    _ ≤ ∑ j ∈ middles D U x, (if (outN D U j).card=t+1 ∧ (outN D P j).card=2 then P.card-2 else 0) := by
      apply sum_le_sum
      intro j jm
      have ne : j ≠ x := fun eq => (mem_sdiff.mp (mem_filter.mp jm).1).2 (eq ▸ mem_insert_self _ _)
      have floor := c.other j (mem_sdiff.mp (mem_filter.mp jm).1).1 ne
      have bound := triple_capacity (p := P.card) (d := (outN D P j).card)
        (s := (outN D U j).card-t) (fun eq => loose j jm (by omega)) (fun le => thin j jm (by omega))
      simpa only [show (outN D U j).card-t=1 ↔ (outN D U j).card=t+1 by omega] using bound
    _ = _ := by
      rw [← sum_filter]
      simp [pairRows]

theorem middle_limit {D U t x} (c : OneShortCarrier D U 3 t x)
    (flat : FlatErasure D U 3 t x) (size : U.card ≤ 3 * t)
    (short : (outN D U x).card + 1 = t) : (middles D U x).card ≤ t+1 := by
  have eq : turnInterior D U x = BoundaryTightParentReach.neutral D U x := by
    ext i
    simp [turnInterior,BoundaryTightParentReach.neutral]
    tauto
  have card := BoundaryTightParentReach.partition_card c.free (by decide) c.marked
  rw [flat.balanced _ c.marked,← eq] at card
  have small := card_le_card (filter_subset _ _ : middles D U x ⊆ turnInterior D U x)
  change (middles D U x).card ≤ (turnInterior D U x).card at small
  omega

/-- A whole graph family closes if the triple demand exceeds even the
total neutral budget and neither type of costly return is present. -/
theorem tight_or_wide {D U t x P} (none : ¬ ParentExit D U t x)
    (c : OneShortCarrier D U 3 t x) (flat : FlatErasure D U 3 t x)
    (size : U.card ≤ 3 * t) (short : (outN D U x).card + 1 = t)
    (pp : P ⊆ inN D U x) (pressure : (t + 1) * (P.card - 2) < P.card.choose 3) :
    (∃ j ∈ middles D U x, (outN D U j).card=t ∧ 0<(outN D P j).card) ∨
      ∃ j ∈ middles D U x, (outN D U j).card ≤ t+2 ∧ 3 ≤ (outN D P j).card := by
  by_contra! absent
  have enough := sparse_triples none c pp (fun j jm eq => by
    have := absent.1 j jm eq
    omega) (fun j jm le => by have := absent.2 j jm le; omega)
  have cap := (card_le_card (filter_subset _ _ : pairRows D U P t x ⊆ middles D U x)).trans
    (middle_limit c flat size short)
  exact (Nat.not_lt_of_ge (enough.trans (Nat.mul_le_mul_right _ cap))) pressure

/-- Numerical simplification of the symbolic pressure bound when the whole
parent bank has p labels, and the neutral budget is at most p+2. -/
theorem full_pressure {p : ℕ} (large : 9 ≤ p) : (p+2)*(p-2) < p.choose 3 := by
  have h3 := Nat.choose_succ_right_eq p 2
  have h2 := Nat.choose_succ_right_eq p 1
  simp only [Nat.choose_one_right] at h2
  have six : 6*p.choose 3 = p*(p-1)*(p-2) := by
    nlinarith [congrArg (fun n => n*(p-2)) h2]
  have gap : 6*(p+2)<p*(p-1) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le large
    rw [hd]
    have red : 9+d-1=8+d := by omega
    rw [red]
    nlinarith
  have strict := Nat.mul_lt_mul_of_pos_right gap (by omega : 0 < p-2)
  nlinarith

theorem full_bank_alternative {D U t x} (none : ¬ ParentExit D U t x) (c : OneShortCarrier D U 3 t x)
    (flat : FlatErasure D U 3 t x) (size : U.card ≤ 3 * t) (short : (outN D U x).card + 1 = t)
    (large : 10 ≤ t) :
    (∃ j ∈ middles D U x, (outN D U j).card=t ∧ 0<(outN D (inN D U x) j).card) ∨
      ∃ j ∈ middles D U x, (outN D U j).card ≤ t+2 ∧ 3 ≤ (outN D (inN D U x) j).card := by
  apply tight_or_wide none c flat size short Subset.rfl
  have eq := flat.balanced x c.marked
  have n : t+1=(inN D U x).card+2 := by omega
  rw [n]
  exact full_pressure (by omega)

def CountExit (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop :=
  ∃ P ⊆ inN D U x, ∃ k, 3 ≤ k ∧
    (∑ j ∈ middles D U x, capacity P.card (outN D P j).card ((outN D U j).card-t) k) < P.card.choose k

structure CountLaws (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop where
  outward : ¬ CountExit D U t x
  inward : ¬ CountExit (fun i j => D j i) U t x

@[aesop safe forward (immediate := [flat, carrier, both]) (rule_sets := [CHGraphFamilies])]
theorem count_on_bank {D U q t x} (flat : FlatErasure D U q t x)
    (carrier : OneShortCarrier D U q t x) (both : Both D U t x) : CountLaws D U t x := by
  have cut := flat.cutoff_eq
  subst q
  let E : CH.Digraph := fun i j => D j i
  have rev : OneShortCarrier E U 3 t x := ⟨carrier.free.reverse,carrier.marked,fun i hi ne =>
    (carrier.other i hi ne).trans_eq (flat.balanced i hi).symm,carrier.remaining⟩
  have flip : Both E U t x := ⟨both.backward,both.forward,fun A sub =>
    ⟨(both.loss A sub).2,(both.loss A sub).1⟩⟩
  constructor
  · rintro ⟨P,pp,k,three,few⟩
    exact excludes_parents flat carrier both (exit_of_count carrier pp three few)
  · rintro ⟨P,pp,k,three,few⟩
    obtain ⟨A,ap,overrun⟩ := exit_of_count rev pp three few
    exact (Nat.not_lt_of_ge (parent_bound flip rev ap)) overrun

attribute [aesop safe forward (immediate := [self]) (rule_sets := [CHGraphFamilies])] CountLaws.outward

#print axioms costly_return
#print axioms counting
#print axioms sparse_triples
#print axioms tight_or_wide
#print axioms full_bank_alternative
#print axioms count_on_bank
#print axioms exit_of_count
end LeanCH.BR.ReturnPruning
