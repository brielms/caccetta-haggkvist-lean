import checkpoints.laws_external_20261130.results.ext_triangular_targets
import checkpoints.laws_external_20261130.results.ext_seventh_flat

namespace LeanCH.BR.ExtReturnAncestry
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6
open ShapeClimbDead ShapeClimbX ExtTailVector

/-- At each step one more core row reaches the common destination via
one of the targets. At order q*d+1 the parent supplies the final exception. -/
theorem target_set_growth {D : CH.Digraph} {V C W N Z : Finset ℕ} {q r d p : ℕ}
    (free : QFree D V q) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (wv : W ⊆ V) (nv : N ⊆ V) (cw : C ⊆ W) (zn : Z ⊆ N)
    (wc : W.card ≤ q*d+1) (paid : (N \ Z).card+d ≤ r)
    (rows : ∀ x ∈ C, outN D V x ⊆ C ∪ N)
    (parent : ∃ w ∈ W, ∃ z ∈ Z, D w z=true)
    (ch : ExtRowInduction.CHdegAt q d)
    (room : p ≤ C.card) :
    ∃ S ⊆ C, S.card=p ∧ ∀ x ∈ S, ∃ z ∈ Z, ∃ l ≤ p, Walk D V x z l := by
  classical
  induction p with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ p ih =>
    obtain ⟨S,sc,sz,reach⟩ := ih (by omega)
    let E := C \ S
    have ec : E ⊆ C := sdiff_subset
    have ev := ec.trans (cw.trans wv)
    have diff := card_sdiff_add_card_eq_card sc
    change E.card+S.card=C.card at diff
    have edge : ∃ x ∈ E, (∃ z ∈ Z, D x z=true) ∨ ∃ y ∈ S, D x y=true := by
      by_contra! absent
      by_cases small : E.card ≤ q*d
      · have enough (x : ℕ) (xe : x ∈ E) : d ≤ (outN D E x).card := by
          have cover : outN D V x ⊆ outN D E x ∪ (N \ Z) := by
            intro y yo
            rcases mem_union.mp (rows x (ec xe) yo) with yc | yn
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨yc,fun ys =>
                (absent x xe).2 y ys (mem_outN.mp yo).2⟩,(mem_outN.mp yo).2⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨yn,fun yz =>
                (absent x xe).1 y yz (mem_outN.mp yo).2⟩)
          have count := (degree x (ev xe)).trans ((card_le_card cover).trans (card_union_le _ _))
          omega
        exact (Nat.not_lt_of_le small) (ch D E (card_pos.mp (by omega)) enough (free.mono_set ev))
      · have eq : E=W := eq_of_subset_of_card_le (ec.trans cw) (by omega)
        obtain ⟨w,wm,z,zm,arc⟩ := parent
        exact (absent w (eq.symm ▸ wm)).1 z zm arc
    obtain ⟨x,xe,hit⟩ := edge
    refine ⟨insert x S,insert_subset (ec xe) sc,by rw [card_insert_of_notMem (mem_sdiff.mp xe).2,sz],?_⟩
    intro y ym
    rcases mem_insert.mp ym with rfl | ys
    · rcases hit with ⟨z,zm,xz⟩ | ⟨t,ts,xt⟩
      · exact ⟨z,zm,1,by omega,.step (nv (zn zm)) xz (.refl _)⟩
      · obtain ⟨z,zm,l,lb,road⟩ := reach t ts
        exact ⟨z,zm,l+1,by omega,.step (wv (cw (sc ts))) xt road⟩
    · obtain ⟨z,zm,l,lb,road⟩ := reach y ys
      exact ⟨z,zm,l,by omega,road⟩

/-- A suffix row returning to the first layer has too few distinct
third-layer ancestors to exhaust a certified degree's exterior allowance. -/
theorem return_sources_cap {D : CH.Digraph} {V : Finset ℕ} {u q r d a b s x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ y ∈ V, r ≤ (outN D V y).card)
    (q2 : 2 ≤ q)
    (first : (bfs D V u 1).card ≤ q) (width : (bfs D V u 2).card ≤ r+a)
    (order : (bfs D V u 2).card ≤ q*d+1)
    (price : (bfs D V u 1).card ≤ ExtTriangularTargets.gain a (Yc D V (bfs D V u) 2).card b)
    (time : b+s ≤ q) (ch : ExtRowInduction.CHdegAt q d)
    (xa : x ∈ bfs D V u 1)
    (Z : Finset ℕ) (zn : Z ⊆ bfs D V u 3) (desc : ∀ z ∈ Z, ∃ l, 1 ≤ l ∧ l ≤ s ∧ Walk D V z x l) :
    Z.card ≤ (bfs D V u 3).card+d-1-r := by
  classical
  by_cases empty : Z=∅
  · simp [empty]
  by_contra! many
  let L := bfs D V u
  let A := L 1
  let W := L 2
  let N := L 3
  let C := Yc D V L 2
  have cw : C ⊆ W := sdiff_subset
  have parts := card_sdiff_add_card_eq_card zn
  have paid : (N \ Z).card+d ≤ r := by change (L 3 \ Z).card+d ≤ r; dsimp [L]; omega
  obtain ⟨z,zm⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨y,ym,yz⟩ := ExtFlatTopTail.bfs_parent hu (by decide : 1 ≤ 2) (zn zm)
  have fromA : ∀ w ∈ A, outN D V w ⊆ A ∪ W := by
    intro w wa y yo
    obtain ⟨i,hi,yi⟩ := bfs_step free hu 1 le_rfl q2 w wa y yo
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
    · rw [bfs_zero,mem_singleton] at yi
      subst y
      exact (free u 2 (by decide) q2 ((bfs_depth 1 w wa).snoc hu (mem_outN.mp yo).2)).elim
    · exact mem_union_left _ yi
    · exact mem_union_right _ yi
  have access := ExtTriangularTargets.every_reaches_set (Z := Z) free degree
    (bfs_sub hu 1) first width fromA (c := C.card) (fun t => by
      obtain ⟨S,sc,ss,paths⟩ := target_set_growth free degree (bfs_sub hu 2) (bfs_sub hu 3) cw zn
        order paid (fun _ yc => Yc_closed yc) ⟨y,ym,z,zm,yz⟩ ch (min_le_right t C.card)
      exact ⟨S,sc.trans cw,ss,fun w ws => by
        obtain ⟨tgt,member,l,le,road⟩ := paths w ws
        exact ⟨tgt,member,l,by omega,road⟩⟩) price x xa
  obtain ⟨tgt,member,l,le,road⟩ := access
  obtain ⟨m,lo,hi,back⟩ := desc tgt member
  exact free x _ (by omega) (by omega) (road.append back)

#print axioms target_set_growth
#print axioms return_sources_cap

/-- Both surviving initial shapes, at arbitrary degree and cutoff. An
ancestor set of a returning row contains at most one third-layer vertex. -/
theorem single_return_source {D : CH.Digraph} {V : Finset ℕ} {u q r a b s x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ y ∈ V, r ≤ (outN D V y).card)
    (r8 : 8 ≤ r) (rq : r ≤ q) (choices : a=1 ∨ a=2)
    (first : (bfs D V u 1).card=r) (second : (bfs D V u 2).card=r+a)
    (third : (bfs D V u 3).card ≤ r+2-a)
    (price : r ≤ ExtTriangularTargets.gain a (r-1) b) (time : b+s ≤ q)
    (xa : x ∈ bfs D V u 1)
    (Z : Finset ℕ) (zn : Z ⊆ bfs D V u 3) (desc : ∀ z ∈ Z, ∃ l, 1 ≤ l ∧ l ≤ s ∧ Walk D V z x l) :
    Z.card ≤ 1 := by
  have admissible : 2 ∈ certifiedDegrees q r :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩, Or.inr (by omega)⟩
  have prior : (puncture D V u 1).card=r := by simpa [puncture] using first
  have core : r-1 ≤ (Yc D V (bfs D V u) 2).card := by
    apply ExtSeventhFlat.core_from_degree (a := 0) (b := 2) free hu degree admissible
      (by decide) (by omega) rq (by omega) (by change r ≤ (bfs D V u 2).card; omega)
    change (puncture D V u 1).card+((bfs D V u 2).card+2-r)*2 ≤ q*2
    rw [prior,second]
    omega
  have mono (t : ℕ) : ExtTriangularTargets.gain a (r-1) t ≤
      ExtTriangularTargets.gain a (Yc D V (bfs D V u) 2).card t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [ExtTriangularTargets.gain]
      have := min_le_min_left t core
      omega
  have small : (bfs D V u 2).card ≤ q*a+1 := by
    rcases choices with rfl | rfl <;> omega
  have certified : ExtRowInduction.CHdegAt q a := by
    rcases choices with rfl | rfl
    · exact ExtRowInduction.base_one
    · exact ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega)
  have count := return_sources_cap (a := a) free hu degree (by omega)
    (first.le.trans rq) second.le small (first.le.trans (price.trans (mono b))) time certified xa Z zn desc
  omega

/-- In particular, if a suffix vertex sends a return edge to the first layer,
all of its third-layer ancestors agree within the stated walk budget. -/
theorem single_ancestor {D : CH.Digraph} {V : Finset ℕ} {u q r a b s x v : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ y ∈ V, r ≤ (outN D V y).card)
    (r8 : 8 ≤ r) (rq : r ≤ q) (choices : a=1 ∨ a=2)
    (first : (bfs D V u 1).card=r) (second : (bfs D V u 2).card=r+a)
    (third : (bfs D V u 3).card ≤ r+2-a)
    (price : r ≤ ExtTriangularTargets.gain a (r-1) b) (time : b+s+1 ≤ q)
    (xa : x ∈ bfs D V u 1) (back : D v x=true)
    (Z : Finset ℕ) (zn : Z ⊆ bfs D V u 3) (desc : ∀ z ∈ Z, Walk D V z v s) :
    Z.card ≤ 1 := by
  apply single_return_source (s := s+1) free hu degree r8 rq choices first second third price
    (by omega) xa Z zn
  exact fun z zm => ⟨s+1,by omega,le_rfl,(desc z zm).snoc (bfs_sub hu 1 xa) back⟩

#print axioms single_return_source
#print axioms single_ancestor
end LeanCH.BR.ExtReturnAncestry
