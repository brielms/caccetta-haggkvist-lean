import checkpoints.shen_extension.JointBankFreshRepair

namespace LeanCH.BR.TriangleDeletion.ParentSetBudget
open Finset BRq2 BRq3 BR45

/-- The only new arcs go to z.
Drop outgoing arcs of z into K and arcs from its retained successors H into J. -/
private def edit (D : CH.Digraph) (z : ℕ) (J K H : Finset ℕ) : CH.Digraph := fun a b =>
  decide ((a ∈ J ∧ b=z) ∨
    (D a b = true ∧ (a=z → b ∉ K) ∧ (a ∈ H → b ∉ J)))

def shortRows (D : CH.Digraph) (U : Finset ℕ) (t : ℕ) : Finset ℕ :=
  U.filter fun x => (outN D U x).card < t

def costly (D : CH.Digraph) (U J : Finset ℕ) (z k : ℕ) : Finset ℕ :=
  (outN D U z).filter fun y => k < (outN D U y ∩ J).card

/-- Successors whose remaining degree cannot pay for cutting all arcs to J. -/
def expensive (D : CH.Digraph) (U J : Finset ℕ) (z t : ℕ) : Finset ℕ :=
  (outN D U z).filter fun y => (outN D U y).card < t+(outN D U y ∩ J).card

/-- Repair arbitrary deletions using the actual spare degree in each surviving row. -/
theorem repair_survivors {D : CH.Digraph} {U : Finset ℕ} {z t : ℕ}
    (free : QFree D U 3) (zu : z ∈ U)
    (fresh : ∀ x ∈ shortRows D U t, D x z ≠ true)
    (need : ∀ x ∈ shortRows D U t, t ≤ (outN D U x).card+1)
    (funds : ∀ y ∈ outN D U z, t ≤ (outN D U y).card)
    (budget : t+(expensive D U (shortRows D U t) z t).card ≤ (outN D U z).card) :
    ∃ E : CH.Digraph, QFree E U 3 ∧ ∀ x ∈ U, t ≤ (outN E U x).card := by
  classical
  let J := shortRows D U t
  let K := expensive D U J z t
  let H := outN D U z \ K
  let E := edit D z J K H
  have loop := loopfree free (by decide) zu
  change t+K.card ≤ (outN D U z).card at budget
  have zj : z ∉ J := fun h => by have hh := (mem_filter.mp h).2; omega
  have zh : z ∉ H := fun h => loop (mem_outN.mp (mem_sdiff.mp h).1).2
  have head (y) (yu : y ∈ U) (zy : E z y = true) : y ∈ H := by
    rcases of_decide_eq_true zy with a | ⟨ed,nk,_⟩
    · exact (zj a.1).elim
    · exact mem_sdiff.mpr ⟨mem_outN.mpr ⟨yu,ed⟩,nk rfl⟩
  have clean (y) (hy : y ∈ outN D U z) : y ∉ J := by
    intro jy
    exact (not_lt_of_ge (funds y hy)) (mem_filter.mp jy).2
  have back {x y} (xj : x ∈ J) (yu : y ∈ U) (zy : E z y = true) (yx : E y x = true) : False := by
    have yh := head _ yu zy
    rcases of_decide_eq_true yx with a | kept
    · exact clean y (mem_sdiff.mp yh).1 a.1
    · exact kept.2.2 yh xj
  have edge {a b} (ab : E a b = true) : D a b = true ∨ a ∈ J ∧ b=z := by
    rcases of_decide_eq_true ab with h | h
    · exact Or.inr h
    · exact Or.inl h.1
  refine ⟨E,?_,?_⟩
  · apply DotOriginalStarReturn.qfree_three_of_tests
    · intro a au aa
      rcases edge aa with h | ⟨aj,rfl⟩
      · exact loopfree free (by decide) au h
      · exact zj aj
    · intro a au b bu ab ba
      rcases edge ab with h | ⟨aj,rfl⟩
      · rcases edge ba with h' | ⟨bj,rfl⟩
        · exact digonfree free (by decide) au bu h h'
        · exact clean _ (mem_sdiff.mp (head _ bu ab)).1 bj
      · exact clean _ (mem_sdiff.mp (head _ au ba)).1 aj
    · intro a au b bu c cu ab bc ca
      rcases edge ab with h | ⟨aj,rfl⟩
      · rcases edge bc with h' | ⟨bj,rfl⟩
        · rcases edge ca with h'' | ⟨cj,rfl⟩
          · exact free a 3 (by decide) (by decide) (.step bu h
              (.step cu h' (.step au h'' (.refl _))))
          · exact back cj bu ab bc
        · exact back bj au ca ab
      · exact back aj cu bc ca
  · intro x xu
    by_cases xj : x ∈ J
    · have xz : x ≠ z := fun eq => zj (eq ▸ xj)
      have xh : x ∉ H := fun h => clean x (mem_sdiff.mp h).1 xj
      have row : outN E U x = insert z (outN D U x) := by
        ext b
        by_cases bz : b=z <;> simp [E,edit,mem_outN,xj,xz,xh,bz,zu]
      have off : z ∉ outN D U x := fun h => fresh x xj (mem_outN.mp h).2
      rw [row,card_insert_of_notMem off]
      exact need x xj
    · by_cases xz : x=z
      · subst x
        have row : outN E U z = outN D U z \ K := by
          ext b
          simp [E,edit,mem_outN,zj,zh,and_assoc]
        rw [row,card_sdiff_of_subset (show K ⊆ outN D U z from filter_subset _ _)]
        omega
      · by_cases xh : x ∈ H
        · have row : outN E U x = outN D U x \ J := by
            ext b
            simp [E,edit,mem_outN,xj,xz,xh,and_assoc]
          have hx := mem_sdiff.mp xh
          have bound : t+(outN D U x ∩ J).card ≤ (outN D U x).card := by
            by_contra! high
            exact hx.2 (mem_filter.mpr ⟨hx.1,high⟩)
          have count := card_sdiff_add_card_inter (outN D U x) J
          rw [row]
          omega
        · have row : outN E U x = outN D U x := by
            ext b
            simp [E,edit,mem_outN,xj,xz,xh]
          rw [row]
          by_contra! short
          exact xj (mem_filter.mpr ⟨xu,short⟩)

/-- After erasing selected parents of z, to repair all short rows by one edge, z may give up k successors, and each retained successor may give up
k outgoing arcs. Neither k nor the number of erased parents is fixed. -/
theorem repair {D : CH.Digraph} {W P : Finset ℕ} {z r k : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (zv : z ∈ W)
    (parents : P ⊆ inN D W z)
    (loss : ∀ x ∈ W \ P, (outN D P x).card ≤ k+1)
    (fresh : ∀ x ∈ shortRows D (W \ P) (r-k), D x z ≠ true)
    (budget : (costly D (W \ P) (shortRows D (W \ P) (r-k)) z k).card ≤ k) :
    let U := W \ P
    ∃ E : CH.Digraph, QFree E U 3 ∧ ∀ x ∈ U, r-k ≤ (outN E U x).card := by
  classical
  let U := W \ P
  let J := shortRows D U (r-k)
  let K := costly D U J z k
  have psub : P ⊆ W := fun _ h => (mem_inN.mp (parents h)).1
  have loop := loopfree free (by decide) zv
  have zu : z ∈ U := mem_sdiff.mpr ⟨zv,fun h => loop (mem_inN.mp (parents h)).2⟩
  have split (x) (xu : x ∈ U) : (outN D U x).card + (outN D P x).card = r := by
    have h := card_outN_union (D := D) (show Disjoint P U from disjoint_sdiff) x
    rw [show P ∪ U = W from union_sdiff_of_subset psub,reg x (mem_sdiff.mp xu).1] at h
    omega
  have full (x) (xu : x ∈ U) (no : ∀ p ∈ P, D x p ≠ true) : (outN D U x).card = r := by
    have empty : outN D P x = ∅ := eq_empty_iff_forall_notMem.mpr fun p h =>
      no p (mem_outN.mp h).1 (mem_outN.mp h).2
    simpa [empty] using split x xu
  have atZ := full z zu (fun p hp => digonfree free (by decide) (psub hp) zv (mem_inN.mp (parents hp)).2)
  have funds (y) (hy : y ∈ outN D U z) : (outN D U y).card = r := by
    obtain ⟨yu,zy⟩ := mem_outN.mp hy
    apply full y yu
    intro p hp yp
    exact free z 3 (by decide) (by decide) (.step (mem_sdiff.mp yu).1 zy
      (.step (psub hp) yp (.step zv (mem_inN.mp (parents hp)).2 (.refl _))))
  have need (x) (xj : x ∈ J) : r-k ≤ (outN D U x).card+1 := by
    have xu := (mem_filter.mp xj).1
    have h := split x xu
    have l := loss x xu
    omega
  by_cases kr : k ≤ r
  swap
  · exact ⟨D,free.mono_set (show U ⊆ W from sdiff_subset),fun _ _ => by omega⟩
  have cover : expensive D U J z (r-k) ⊆ K := by
    intro y hy
    obtain ⟨hy,high⟩ := mem_filter.mp hy
    have f := funds y hy
    exact mem_filter.mpr ⟨hy,by omega⟩
  have payment := card_le_card cover
  change K.card ≤ k at budget
  apply repair_survivors (U:=U) (t:=r-k) (free.mono_set (show U ⊆ W from sdiff_subset)) zu fresh need
  · intro y hy
    rw [funds y hy]
    omega
  · change r-k+(expensive D U J z (r-k)).card ≤ (outN D U z).card
    omega

/-- At least 3k deleted parents pay for a drop of k in the outdegree.
Every choice of such a set must incur one of three explicit costs. -/
theorem obstruction {D : CH.Digraph} {W P : Finset ℕ} {z r k : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (zv : z ∈ W)
    (parents : P ⊆ inN D W z) (order : W.card ≤ 3*r) (mass : 3*k ≤ P.card)
    (prior : BypassRepair.NoHost 3 (r-k)) :
    let U := W \ P
    (∃ x ∈ U, k+2 ≤ (outN D P x).card) ∨
    (∃ x ∈ shortRows D U (r-k), D x z = true) ∨
      k+1 ≤ (costly D U (shortRows D U (r-k)) z k).card := by
  classical
  dsimp only
  by_cases big : ∃ x ∈ W \ P, k+2 ≤ (outN D P x).card
  · exact Or.inl big
  right
  by_cases seen : ∃ x ∈ shortRows D (W \ P) (r-k), D x z = true
  · exact Or.inl seen
  right
  by_contra! small
  obtain ⟨E,safe,rows⟩ := repair (k:=k) free reg zv parents
    (fun x hx => by by_contra! h; exact big ⟨x,hx,by omega⟩)
    (fun x hx ed => seen ⟨x,hx,ed⟩) (by omega)
  have sub : P ⊆ W := fun _ h => (mem_inN.mp (parents h)).1
  have size := card_sdiff_add_card_eq_card sub
  have zu : z ∈ W \ P := mem_sdiff.mpr ⟨zv,fun h =>
    loopfree free (by decide) zv (mem_inN.mp (parents h)).2⟩
  exact prior E _ ⟨z,zu⟩ (by omega) safe rows

/-- At a root with at least 3k parents, either a neutral vertex has k+2
two-edge paths to the root, or at least k+1 first hops, with at least k+1
second hops each, have at least k+1 ways each to complete a directed square. -/
theorem whole_parent_paths {D : CH.Digraph} {W : Finset ℕ} {z r k : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (zv : z ∈ W)
    (order : W.card ≤ 3*r) (mass : 3*k ≤ (inN D W z).card)
    (prior : BypassRepair.NoHost 3 (r-k)) :
    let P := inN D W z
    let U := W \ P
    (∃ x ∈ U, x ≠ z ∧ D x z ≠ true ∧ D z x ≠ true ∧ k+2 ≤ (outN D P x).card) ∨
    ∃ Y ⊆ outN D U z, k+1 ≤ Y.card ∧ ∀ y ∈ Y,
      ∃ X ⊆ outN D U y, k+1 ≤ X.card ∧ ∀ x ∈ X, k+1 ≤ (outN D P x).card := by
  classical
  let P := inN D W z
  let U := W \ P
  let J := shortRows D U (r-k)
  let K := costly D U J z k
  have old {x} (xu : x ∈ U) : D x z ≠ true := fun xz =>
    (mem_sdiff.mp xu).2 (mem_inN.mpr ⟨(mem_sdiff.mp xu).1,xz⟩)
  have sub : P ⊆ W := fun _ h => (mem_inN.mp h).1
  rcases obstruction free reg zv (P:=P) Subset.rfl order mass prior with big | seen | many
  · left
    obtain ⟨x,xu,h⟩ := big
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (outN D P x).card)
    obtain ⟨pp,xp⟩ := mem_outN.mp hp
    obtain ⟨pv,pz⟩ := mem_inN.mp pp
    refine ⟨x,xu,fun eq => digonfree free (by decide) pv zv pz (eq ▸ xp),old xu,?_,h⟩
    intro zx
    exact free z 3 (by decide) (by decide) (.step (mem_sdiff.mp xu).1 zx
      (.step pv xp (.step zv pz (.refl _))))
  · obtain ⟨x,xj,xz⟩ := seen
    exact (old (mem_filter.mp xj).1 xz).elim
  · right
    refine ⟨K,filter_subset _ _,many,?_⟩
    intro y hy
    refine ⟨outN D U y ∩ J,inter_subset_left,by have h := (mem_filter.mp hy).2; omega,?_⟩
    intro x hx
    obtain ⟨xu,short⟩ := mem_filter.mp (mem_inter.mp hx).2
    have count := card_outN_union (D := D) (show Disjoint P U from disjoint_sdiff) x
    rw [show P ∪ U = W from union_sdiff_of_subset sub,reg x (mem_sdiff.mp xu).1] at count
    change k+1 ≤ (outN D P x).card
    omega

/-- Remove all parents and also any selected neutral vertices. The latter may
include the endpoints responsible for large families of two-step paths.
A successor of z can lose at most |X| original heads before the repair. -/
theorem neutral_extensions {D : CH.Digraph} {W X : Finset ℕ} {z r k : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (zv : z ∈ W)
    (inside : X ⊆ W) (off : z ∉ X) (miss : ∀ x ∈ X, D z x ≠ true)
    (reserve : X.card ≤ k) (order : W.card ≤ 3*r)
    (mass : 3*k ≤ (inN D W z ∪ X).card) (prior : BypassRepair.NoHost 3 (r-k)) :
    let S := inN D W z ∪ X
    let U := W \ S
    let J := shortRows D U (r-k)
    (∃ x ∈ U, x ≠ z ∧ D x z ≠ true ∧ D z x ≠ true ∧ k+2 ≤ (outN D S x).card) ∨
      k+1 ≤ (expensive D U J z (r-k)).card := by
  classical
  let P := inN D W z
  let S := P ∪ X
  let U := W \ S
  let J := shortRows D U (r-k)
  have ps : P ⊆ W := fun _ h => (mem_inN.mp h).1
  have sub : S ⊆ W := union_subset ps inside
  have zu : z ∈ U := mem_sdiff.mpr ⟨zv,fun h => (mem_union.mp h).elim
    (fun hp => loopfree free (by decide) zv (mem_inN.mp hp).2) off⟩
  have fresh {x} (xu : x ∈ U) : D x z ≠ true := fun xz => (mem_sdiff.mp xu).2
    (mem_union_left _ (mem_inN.mpr ⟨(mem_sdiff.mp xu).1,xz⟩))
  have count (x) (xu : x ∈ U) : (outN D U x).card + (outN D S x).card = r := by
    have h := card_outN_union (D := D) (show Disjoint S U from disjoint_sdiff) x
    rw [show S ∪ U = W from union_sdiff_of_subset sub,reg x (mem_sdiff.mp xu).1] at h
    omega
  have empty : outN D S z = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    (mem_union.mp (mem_outN.mp hx).1).elim
      (fun hp => digonfree free (by decide) (ps hp) zv (mem_inN.mp hp).2 (mem_outN.mp hx).2)
      (fun xx => miss x xx (mem_outN.mp hx).2)
  have atZ := count z zu
  rw [empty,card_empty,add_zero] at atZ
  have paid {y} (hy : y ∈ outN D U z) : (outN D S y).card ≤ k := by
    obtain ⟨yu,zy⟩ := mem_outN.mp hy
    apply (card_le_card (t:=X) ?_).trans reserve
    intro p hp
    exact (mem_union.mp (mem_outN.mp hp).1).resolve_left fun pp =>
      free z 3 (by decide) (by decide) (.step (mem_sdiff.mp yu).1 zy
        (.step (ps pp) (mem_outN.mp hp).2 (.step zv (mem_inN.mp pp).2 (.refl _))))
  change (∃ x ∈ U, x ≠ z ∧ D x z ≠ true ∧ D z x ≠ true ∧ k+2 ≤ (outN D S x).card) ∨
    k+1 ≤ (expensive D U J z (r-k)).card
  by_cases big : ∃ x ∈ U, k+2 ≤ (outN D S x).card
  · obtain ⟨x,xu,high⟩ := big
    refine Or.inl ⟨x,xu,?_,fresh xu,?_,high⟩
    · rintro rfl
      simp [empty] at high
    · intro zx
      have h := paid (mem_outN.mpr ⟨xu,zx⟩)
      omega
  right
  by_contra! small
  have size := card_sdiff_add_card_eq_card sub
  change U.card + S.card = W.card at size
  change 3*k ≤ S.card at mass
  have kr : k ≤ r := by omega
  obtain ⟨E,safe,rows⟩ := repair_survivors (U:=U) (t:=r-k)
    (free.mono_set (show U ⊆ W from sdiff_subset)) zu
    (fun _ hx => fresh (mem_filter.mp hx).1)
    (fun x hx => by
      have xu := (mem_filter.mp hx).1
      have h := count x xu
      have lim : (outN D S x).card ≤ k+1 := by by_contra! high; exact big ⟨x,xu,by omega⟩
      omega)
    (fun y hy => by have lim := paid hy; have h := count y (mem_outN.mp hy).1; omega)
    (by change r-k+(expensive D U J z (r-k)).card ≤ (outN D U z).card; omega)
  exact prior E U ⟨z,zu⟩ (by omega) safe rows

end LeanCH.BR.TriangleDeletion.ParentSetBudget

/-- info: 'LeanCH.BR.TriangleDeletion.ParentSetBudget.whole_parent_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.ParentSetBudget.whole_parent_paths

/-- info: 'LeanCH.BR.TriangleDeletion.ParentSetBudget.neutral_extensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.ParentSetBudget.neutral_extensions
