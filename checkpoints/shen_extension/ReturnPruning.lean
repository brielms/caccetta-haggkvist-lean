import checkpoints.shen_extension.CrossedReturnRepair
import checkpoints.shen_extension.SeparatedReturnBank

namespace LeanCH.BR.ReturnPruning
open Finset BRq2 BRq3 BR45 BRsGen FragmentScoreEquality BypassRepair

/-- Retain each row that meets its quota on the indicated set. -/
def peel (D : CH.Digraph) (W : Finset ℕ) (t : ℕ) :=
  W.filter (fun h => t ≤ (outN D W h).card)

theorem peel_sub {D W t} : peel D W t ⊆ W := filter_subset _ _

theorem peel_mono {D A B t} (sub : A ⊆ B) : peel D A t ⊆ peel D B t := by
  intro h hm
  obtain ⟨ha,deg⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨sub ha,deg.trans (card_le_card ?_)⟩
  exact fun i hi => mem_outN.mpr ⟨sub (outN_subset hi),(mem_outN.mp hi).2⟩

/-- All heads surviving two rounds can serve together. Cut their arcs into
short rows before applying the separated return-bank construction. -/
theorem replace {D W t m} (free : QFree D W 3)
    (cap : ∀ i ∈ W, t ≤ (outN D W i).card + m)
    (room : 3 * (t - (peel D (peel D W t) t).card) < m) :
    ∃ E V, V.Nonempty ∧ V.card = W.card + m ∧ QFree E V 3 ∧
      ∀ i ∈ V, t ≤ (outN E V i).card := by
  classical
  let C := peel D W t
  let H := peel D C t
  let S := W \ C
  let E : CH.Digraph := fun i j => D i j && decide (i ∉ H ∨ j ∉ S)
  have cw : C ⊆ W := peel_sub
  have hc : H ⊆ C := peel_sub
  have safe : QFree E W 3 := qfree_sub (fun _ _ e => (Bool.and_eq_true_iff.mp e).1) free
  refine Closure.SeparatedReturnBank.funded (I := S) (H := H) (m := m) safe (by decide) (hc.trans cw) ?_ room ?_
  · intro h hh i hi k hk path
    have si := (mem_sdiff.mp hi).2
    have len : k = 0 ∨ k = 1 := by omega
    rcases len with rfl | rfl
    · cases path
      exact si (hc hh)
    · cases path with | step _ e rest =>
        cases rest
        simp [E,hh,hi] at e
  · intro i iw
    by_cases ih : i ∈ H
    · have sub : outN D C i ⊆ outN E W i := by
        intro j hj
        have jc := outN_subset hj
        have off : j ∉ S := fun js => (mem_sdiff.mp js).2 jc
        exact mem_outN.mpr ⟨cw jc,by simp [E,(mem_outN.mp hj).2,off]⟩
      exact ((mem_filter.mp ih).2.trans (card_le_card sub)).trans (Nat.le_add_right ..)
    · have same : outN E W i = outN D W i := by ext j; simp [mem_outN,E,ih]
      rw [same]
      by_cases ic : i ∈ C
      · exact (mem_filter.mp ic).2.trans (Nat.le_add_right ..)
      · simpa [S,iw,ic] using cap i iw

/-- Every retained subset avoiding the exceptional vertex pays for three
places per twice-surviving head. The test keeps the target degree fixed. -/
theorem third_bound {D U t x W} (carrier : OneShortCarrier D U 3 t x)
    (size : U.card ≤ 3 * t) (lower : NoHost 3 t) (sub : W ⊆ U.erase x) :
    3*(peel D (peel D W t) t).card ≤ W.card := by
  have wu := sub.trans (erase_subset x U)
  have fresh : x ∉ W := fun hx => (mem_erase.mp (sub hx)).1 rfl
  have small := card_le_card sub
  have count := card_erase_add_one carrier.marked
  let m := 3*t-W.card
  have cap (i) (iw : i ∈ W) : t ≤ (outN D W i).card + m := by
    have deg := carrier.other i (wu iw) (fun eq => fresh (eq ▸ iw))
    have split := card_outN_union (D := D) (show Disjoint W (U \ W) from disjoint_sdiff) i
    rw [union_sdiff_of_subset wu] at split
    have lim := card_le_card (outN_subset : outN D (U \ W) i ⊆ U \ W)
    rw [card_sdiff_of_subset wu] at lim
    dsimp [m]
    omega
  by_contra! big
  obtain ⟨E,V,live,order,safe,deg⟩ := replace (carrier.free.mono_set wu) cap (by dsimp [m]; omega)
  exact lower E V live (by dsimp [m] at order; omega) safe deg

private theorem heads_survive {D U t x} (c : OneShortCarrier D U 3 t x) :
    outN D U x ⊆ peel D (peel D (U.erase x) t) t := by
  have survives {h} (hh : h ∈ outN D U x) : h ∈ peel D (U.erase x) t := by
    obtain ⟨hu,xh⟩ := mem_outN.mp hh
    have ne : h ≠ x := fun eq => loopfree c.free (by decide) c.marked (eq ▸ xh)
    have off : x ∉ outN D U h := fun e => digonfree c.free (by decide) c.marked hu xh (mem_outN.mp e).2
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hu⟩,by
      rw [outN_erase,erase_eq_of_notMem off]; exact c.other h hu ne⟩
  intro h hh
  refine mem_filter.mpr ⟨survives hh,?_⟩
  have sub : outN D U h ⊆ outN D (peel D (U.erase x) t) h := by
    intro j hj
    obtain ⟨ju,hj'⟩ := mem_outN.mp hj
    have hu := outN_subset hh
    have xh := (mem_outN.mp hh).2
    have ne : j ≠ x := fun eq => digonfree c.free (by decide) c.marked hu xh (eq ▸ hj')
    have off : x ∉ outN D U j := fun e => c.free x 3 (by decide) le_rfl
      (.step hu xh (.step ju hj' (.step c.marked (mem_outN.mp e).2 (.refl _))))
    exact mem_outN.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,ju⟩,by
      rw [outN_erase,erase_eq_of_notMem off]; exact c.other j ju ne⟩,hj'⟩
  exact (c.other h (outN_subset hh) (mem_erase.mp (peel_sub (survives hh))).1).trans (card_le_card sub)

structure Law (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop where
  bound : ∀ W ⊆ U.erase x, 3*(peel D (peel D W t) t).card ≤ W.card
  exact_heads : peel D (peel D (U.erase x) t) t = outN D U x

theorem law {D U t x} (c : OneShortCarrier D U 3 t x) (size : U.card ≤ 3 * t)
    (short : (outN D U x).card + 1 = t) (lower : NoHost 3 t) : Law D U t x := by
  have bound := fun W (sub : W ⊆ U.erase x) => third_bound c size lower sub
  refine ⟨bound,(eq_of_subset_of_card_le (heads_survive c) ?_).symm⟩
  have := bound _ Subset.rfl
  have := card_erase_add_one c.marked
  omega

/-- Test any additional deletion against the original head labels. -/
theorem lost_heads {D U t x} (rule : Law D U t x) (size : U.card ≤ 3 * t)
    (short : (outN D U x).card + 1 = t) (xm : x ∈ U) {A} (sub : A ⊆ U.erase x) :
    A.card ≤ 3*((outN D U x) \ peel D (peel D ((U.erase x) \ A) t) t).card + 2 := by
  have wsub : (U.erase x) \ A ⊆ U.erase x := sdiff_subset
  have inc := peel_mono (t := t) (D := D) (peel_mono (D := D) (t := t) wsub)
  rw [rule.exact_heads] at inc
  have b := rule.bound _ wsub
  rw [card_sdiff_of_subset sub] at b
  rw [card_sdiff_of_subset inc]
  have := card_erase_add_one xm
  have := card_le_card inc
  have := card_le_card sub
  omega

/-- Actual missed original heads, including those whose successors lose their
own quota on the chosen surviving set. -/
def missing (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) (A : Finset ℕ) :=
  outN D U x \ peel D (peel D ((U.erase x) \ A) t) t

structure Both (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop where
  forward : Law D U t x
  backward : Law (fun i j => D j i) U t x
  loss : ∀ A ⊆ U.erase x, A.card ≤ 3*(missing D U t x A).card+2 ∧
    A.card ≤ 3*(missing (fun i j => D j i) U t x A).card+2

@[aesop safe forward (immediate := [cell, flat, carrier, lower]) (rule_sets := [CHGraphFamilies])]
theorem on_bank {q r} {X : ShenMinimumOrder.Source q r} {m : BypassBankReplay.Cell}
    (cell : BypassBankReplay.Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r - 1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r - 1) m.x) (lower : NoHost q (r - 1)) :
    Both X.D (X.V \ m.bank) (r-1) m.x := by
  have cut := flat.cutoff_eq
  subst q
  let E : CH.Digraph := fun i j => X.D j i
  have room := room_of_bank cell rfl
  have rev : OneShortCarrier E _ 3 _ _ :=
    ⟨carrier.free.reverse,carrier.marked,fun i hi ne =>
      (carrier.other i hi ne).trans_eq (flat.balanced i hi).symm,carrier.remaining⟩
  have deg : (outN E (X.V \ m.bank) m.x).card+1=r-1 := by
    change (inN X.D (X.V \ m.bank) m.x).card+1=r-1
    rw [flat.balanced _ cell.xu]
    exact cell.deficit
  have f := law carrier room cell.deficit lower
  have b := law rev room deg lower
  exact ⟨f,b,fun A sub => ⟨lost_heads f room cell.deficit cell.xu sub,
    lost_heads b room deg cell.xu sub⟩⟩

/-- A family that can be closed by one chosen additional erasure. -/
def Repairable (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop :=
  ∃ A ⊆ U.erase x, 3*(missing D U t x A).card+2 < A.card ∨
    3*(missing (fun i j => D j i) U t x A).card+2 < A.card

@[aesop safe forward (immediate := [both]) (rule_sets := [CHGraphFamilies])]
theorem excludes {D U t x} (both : Both D U t x) : ¬ Repairable D U t x := by
  rintro ⟨A,sub,a|b⟩
  · exact (Nat.not_lt_of_ge (both.loss A sub).1) a
  · exact (Nat.not_lt_of_ge (both.loss A sub).2) b

/-- Intermediates whose outgoing arcs into A exceed their original slack. -/
def unpaid (D : CH.Digraph) (U A : Finset ℕ) (t h : ℕ) :=
  (outN D U h).filter (fun j => (outN D U j).card < t+(outN D A j).card)

/-- Heads with too many unpaid intermediate vertices to retain quota. -/
def affected (D : CH.Digraph) (U A : Finset ℕ) (t x : ℕ) :=
  (outN D U x).filter (fun h => (outN D U h).card < t+(unpaid D U A t h).card)

private theorem parent_sub {D U x} (free : QFree D U 3) (xm : x ∈ U) :
    inN D U x ⊆ U.erase x := by
  intro p pm
  obtain ⟨pu,px⟩ := mem_inN.mp pm
  exact mem_erase.mpr ⟨fun eq => loopfree free (by decide) xm (eq ▸ px),pu⟩

/-- With only parents erased, the two pruning tests can be read entirely
on original arcs. In particular a slack intermediate counts only if its
actual arcs into the chosen parent set exceed its spare degree. -/
theorem parent_losses {D U t x A} (c : OneShortCarrier D U 3 t x) (ap : A ⊆ inN D U x) :
    missing D U t x A = affected D U A t x := by
  let W := (U.erase x) \ A
  have au := ap.trans (parent_sub c.free c.marked)
  have split (j) (off : x ∉ outN D U j) :
      (outN D U j).card = (outN D A j).card + (outN D W j).card := by
    have k := card_outN_union (D := D) (show Disjoint A W from disjoint_sdiff) j
    rw [union_sdiff_of_subset au,outN_erase,erase_eq_of_notMem off] at k
    exact k
  ext h
  by_cases hh : h ∈ outN D U x
  · obtain ⟨hu,xh⟩ := mem_outN.mp hh
    have hn : h ≠ x := fun eq => loopfree c.free (by decide) c.marked (eq ▸ xh)
    have hnp : h ∉ inN D U x := fun hp => digonfree c.free (by decide) c.marked hu xh (mem_inN.mp hp).2
    have hw : h ∈ W := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn,hu⟩,fun ha => hnp (ap ha)⟩
    have child {j} (jh : j ∈ outN D U h) : j ∈ W ∧ x ∉ outN D U j := by
      obtain ⟨ju,hj⟩ := mem_outN.mp jh
      have no : D j x ≠ true := fun jx => c.free x 3 (by decide) le_rfl
        (.step hu xh (.step ju hj (.step c.marked jx (.refl _))))
      have ne : j ≠ x := fun eq => digonfree c.free (by decide) c.marked hu xh (eq ▸ hj)
      exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,ju⟩,fun ja => no (mem_inN.mp (ap ja)).2⟩,
        fun hit => no (mem_outN.mp hit).2⟩
    have hC : h ∈ peel D W t := mem_filter.mpr ⟨hw,(c.other h hu hn).trans (card_le_card
      (fun j hj => mem_outN.mpr ⟨(child hj).1,(mem_outN.mp hj).2⟩))⟩
    have same : outN D (peel D W t) h = outN D U h \ unpaid D U A t h := by
      ext j
      by_cases jh : j ∈ outN D U h
      · obtain ⟨jw,off⟩ := child jh
        have bill := split j off
        simp [mem_outN,peel,unpaid,mem_sdiff,jh,jw,(mem_outN.mp jh).2]
        omega
      · have off : j ∉ outN D (peel D W t) h := fun e => jh (mem_outN.mpr
          ⟨mem_of_mem_erase (mem_sdiff.mp (peel_sub (outN_subset e))).1,(mem_outN.mp e).2⟩)
        simp [off,jh]
    have pay := card_sdiff_add_card_eq_card (filter_subset _ (outN D U h) :
      unpaid D U A t h ⊆ outN D U h)
    change (outN D U h \ unpaid D U A t h).card+(unpaid D U A t h).card=(outN D U h).card at pay
    simp only [missing,mem_sdiff,affected,mem_filter,hh,true_and]
    change (¬ h ∈ peel D (peel D W t) t) ↔ _
    rw [peel,mem_filter]
    simp only [hC,true_and, same]
    omega
  · simp [missing,affected,hh]

theorem unpaid_route {D U t x A h j} (c : OneShortCarrier D U 3 t x) (ap : A ⊆ inN D U x)
    (hh : h ∈ outN D U x) (hit : j ∈ unpaid D U A t h) :
    j ∈ turnInterior D U x ∧ ∃ p ∈ A, D h j = true ∧ D j p = true := by
  obtain ⟨jh,low⟩ := mem_filter.mp hit
  obtain ⟨ju,hj⟩ := mem_outN.mp jh
  have ne : j ≠ x := fun eq => digonfree c.free (by decide) c.marked (outN_subset hh) (mem_outN.mp hh).2 (eq ▸ hj)
  have := c.other j ju ne
  obtain ⟨p,pm⟩ := card_pos.mp (show 0 < (outN D A j).card by omega)
  obtain ⟨pa,jp⟩ := mem_outN.mp pm
  exact ⟨interior_neutral c.free c.marked hh (ap pa) ju (.step ju hj (.refl _))
    (.step (mem_inN.mp (ap pa)).1 jp (.refl _)) (by decide) (by decide) (by decide),p,pa,hj,jp⟩

theorem parent_bound {D U t x} (rule : Both D U t x) (c : OneShortCarrier D U 3 t x)
    {A} (ap : A ⊆ inN D U x) : A.card ≤ 3*(affected D U A t x).card+2 := by
  rw [← parent_losses c ap]
  exact (rule.loss A (ap.trans (parent_sub c.free c.marked))).1

/-- Apply the erasure to all neighbors of the indicated row except the old
heads and x. All missing heads in this test are still present physically. -/
def exteriorHeads (D : CH.Digraph) (U : Finset ℕ) (x w : ℕ) :=
  outN D U w \ insert x (outN D U x)

theorem row_neighbors {D U t x} (f : Law D U t x) (size : U.card ≤ 3 * t)
    (short : (outN D U x).card + 1 = t) (c : OneShortCarrier D U 3 t x) {w} (wm : w ∈ U) (ne : w ≠ x) :
    t ≤ (outN D U w ∩ outN D U x).card + (if D w x = true then 1 else 0) +
      3*(missing D U t x (exteriorHeads D U x w)).card + 2 := by
  let N := outN D U w
  let H := outN D U x
  let A := exteriorHeads D U x w
  have sub : A ⊆ U.erase x := fun i hi => mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp hi).2 (eq ▸ mem_insert_self _ _),outN_subset (mem_sdiff.mp hi).1⟩
  have bound := lost_heads f size short c.marked sub
  change A.card ≤ 3*(missing D U t x A).card+2 at bound
  have inside : N ∩ insert x H = (if D w x = true then insert x (N ∩ H) else N ∩ H) := by
    ext i
    by_cases e : D w x = true <;> by_cases ix : i=x <;> simp_all [N,mem_outN,c.marked]
  have off : x ∉ N ∩ H := fun hi => loopfree c.free (by decide) c.marked (mem_outN.mp (mem_inter.mp hi).2).2
  have total := card_sdiff_add_card_inter N (insert x H)
  have deg := c.other w wm ne
  change A.card + (N ∩ insert x H).card = N.card at total
  change t ≤ N.card at deg
  change t ≤ (N ∩ H).card + _ + 3*(missing D U t x A).card + 2
  rw [inside] at total
  split_ifs at total ⊢ with e <;> simp_all [card_insert_of_notMem off] <;> omega

/-- A parent set of any size violating the original-arc test. -/
def ParentExit (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop :=
  ∃ A ⊆ inN D U x, 3*(affected D U A t x).card+2 < A.card

@[aesop safe forward (immediate := [flat, carrier, both]) (rule_sets := [CHGraphFamilies])]
theorem excludes_parents {D U q t x} (flat : FlatErasure D U q t x)
    (carrier : OneShortCarrier D U q t x) (both : Both D U t x) :
    ¬ ParentExit D U t x := by
  have cut := flat.cutoff_eq
  subst q
  rintro ⟨A,ap,exceeds⟩
  exact (Nat.not_lt_of_ge (parent_bound both carrier ap)) exceeds

/-- Delete the interiors of *all* two-step returns in the two marked cells. -/
def returns (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) (L : CrossedReturnRepair.Labels) :=
  (turnInterior D U x).filter (fun j =>
    (D L.h j = true ∧ D j L.b = true) ∨ (D L.k j = true ∧ D j L.a = true))

theorem detour_bound {D U t x} (both : Both D U t x) (L : CrossedReturnRepair.Labels) :
    let A := returns D U x L
    A.card ≤ 3*((missing D U t x A) \ {L.h,L.k}).card+8 := by
  let A := returns D U x L
  have sub : A ⊆ U.erase x := fun i hi => by
    obtain ⟨iu,off⟩ := mem_sdiff.mp (mem_filter.mp hi).1
    exact mem_erase.mpr ⟨fun eq => off (mem_insert.mpr (Or.inl eq)),iu⟩
  have bound := (both.loss A sub).1
  have cards := card_sdiff_add_card_inter (missing D U t x A) {L.h,L.k}
  have pair := card_le_card (inter_subset_right :
    missing D U t x A ∩ {L.h,L.k} ⊆ {L.h,L.k})
  have two : ({L.h,L.k} : Finset ℕ).card ≤ 2 := (card_insert_le ..).trans (by simp)
  change A.card ≤ 3*((missing D U t x A) \ {L.h,L.k}).card+8
  omega

#print axioms replace
#print axioms law
#print axioms lost_heads
#print axioms on_bank
#print axioms parent_bound
#print axioms unpaid_route
#print axioms row_neighbors
#print axioms excludes_parents
#print axioms detour_bound
#print axioms excludes
end LeanCH.BR.ReturnPruning
