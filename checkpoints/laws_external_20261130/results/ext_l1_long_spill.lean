import checkpoints.laws_external_20261130.results.ext_l1_height_frontier
import checkpoints.laws_external_20261130.results.ext_l1_spill_bank

namespace LeanCH.BR.ExtL1LongSpill
open Finset BRq2 BRq3 ClaudeLawS6 ExtL1Cycle ExtL1Geometry ExtL1Cases

private theorem reserve {O : ℕ → ℕ} {B P q g r : ℕ} (height : B+3 ≤ P) (r1 : 1 ≤ r)
    (perLayer : ∀ i, B < i → i ≤ P → r ≤ O i+1)
    (room : g+(∑ i ∈ Icc B P,O i)+1 ≤ q+(P-B)*r) :
    g+O B+O (B+1)+O (B+2)+3 ≤ q+(P-B)+2*r := by
  have ints : Icc B P=insert B (insert (B+1) (insert (B+2) (Icc (B+3) P))) := by
    ext x; simp only [mem_Icc,mem_insert]; omega
  rw [ints,sum_insert (by simp),sum_insert (by simp),sum_insert (by simp)] at room
  have floor := sum_le_sum (s := Icc (B+3) P) (f := fun _ => r-1) (g := O)
    (fun i im => by obtain ⟨lo,hi⟩ := mem_Icc.mp im; have := perLayer i (by omega) hi; omega)
  simp only [sum_const,Nat.card_Icc,nsmul_eq_mul] at floor
  change (P+1-(B+3))*(r-1) ≤ ∑ i ∈ Icc (B+3) P,O i at floor
  have he : P-B=(P+1-(B+3))+2 := by omega
  have identity : (P+1-(B+3))*(r-1)+(P-B)+2*r=(P-B)*r+2 := by
    rw [he]
    obtain ⟨v,rv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [rv]
    simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
    ring
  omega

/-- The first two full off-circuit widths follow from the local one-unit price.
The clock charges the actually used holes once across both successive closures. -/
theorem bottom_two {D : CH.Digraph} {V C : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P g : ℕ}
    {F : ℕ → ℕ} (c : Circuit D V C q g F) (H : Window D V L q r B P)
    (height : B+4 ≤ P) (scale : 2*(P-B) ≤ r+1)
    (quantity : 3*(P-B) ≤ r+5) (spacing : 4*(P-B) ≤ r+11) (slack : r+(P-B)+1 ≤ q)
    (cross : ∀ j, B < j → j ≤ P → r ≤ (L j \ C).card+1)
    (room : g+(∑ i ∈ Icc B P, (L i \ C).card)+1 ≤ q+(P-B)*r) :
    r ≤ (L (B+2) \ C).card ∧ r ≤ (L (B+3) \ C).card := by
  classical
  have gq := c.long
  let O := fun i => L i \ C
  let X := O B ∪ O (B+1)
  let Y := O (B+2)
  let Z := O (B+3)
  let S := L B ∩ C
  have xsmall := card_union_le (O B) (O (B+1))
  change X.card ≤ (O B).card+(O (B+1)).card at xsmall
  have xbig := card_le_card (show O (B+1) ⊆ X from subset_union_right)
  have a1 : r ≤ (O (B+1)).card+1 := cross (B+1) (by omega) (by omega)
  have a2 : r ≤ Y.card+1 := cross (B+2) (by omega) (by omega)
  have a3 : r ≤ Z.card+1 := cross (B+3) (by omega) (by omega)
  have price := reserve (O := fun i => (L i \ C).card) (by omega) (by omega) cross room
  change g+(O B).card+(O (B+1)).card+Y.card+3 ≤ q+(P-B)+2*r at price
  have ylarge : r ≤ Y.card := by
    by_contra! small
    apply ExtL1TwoSourceHoles.bottom_small_third (h := P-B) c (ExtL1HeightThree.base_rows H (by omega))
      (by omega) scale slack a1 small
    change g+(O B).card+(O (B+1)).card+2 ≤ q+(P-B)+r
    omega
  refine ⟨ylarge,?_⟩
  change r ≤ Z.card
  by_contra! small
  have xv : X ⊆ V := union_subset (sdiff_subset.trans (H.sub _)) (sdiff_subset.trans (H.sub _))
  have yv : Y ⊆ V := sdiff_subset.trans (H.sub _)
  have cut := card_inter_add_card_sdiff (L B) C
  change S.card+(O B).card=(L B).card at cut
  have widen (i hi : ℕ) (x : ℕ) (xm : x∈ L i) (bi : B ≤ i) (ip : i ≤ P) (le : i+1 ≤ hi)
      (y : ℕ) (yo : y ∈ outN D V x) (yc : y ∉ C) : ∃ j, B ≤ j ∧ j ≤ hi ∧ y ∈ O j := by
    obtain ⟨j,j1,j2,yj⟩ := H.step i bi ip x xm y yo
    exact ⟨j,j1,j2.trans le,mem_sdiff.mpr ⟨yj,yc⟩⟩
  have loc2 (j y : ℕ) (lo : B≤j) (hi : j≤B+2) (ym : y∈O j) : y∈X ∪ Y := by
    rcases (show j=B ∨ j=B+1 ∨ j=B+2 by omega) with eq | eq | eq
    · subst j; exact mem_union_left _ (mem_union_left _ ym)
    · subst j; exact mem_union_left _ (mem_union_right _ ym)
    · subst j; exact mem_union_right _ ym
  have loc3 (j y : ℕ) (lo : B≤j) (hi : j≤B+3) (ym : y∈O j) : y∈(X ∪ Y) ∪ Z := by
    by_cases prev : j≤B+2
    · exact mem_union_left _ (loc2 j y lo prev ym)
    rw [show j=B+3 by omega] at ym
    exact mem_union_right _ ym
  have highX (x : ℕ) (xx : x∈X) : r ≤ (outN D V x).card ∧ outN D V x ⊆ (X ∪ Y) ∪ C := by
    obtain ⟨i,bi,iu,xm⟩ : ∃ i, B ≤ i ∧ i ≤ B+1 ∧ x ∈ L i := by
      rcases mem_union.mp xx with x0 | x1
      · exact ⟨B,le_rfl,by omega,(mem_sdiff.mp x0).1⟩
      exact ⟨B+1,by omega,le_rfl,(mem_sdiff.mp x1).1⟩
    refine ⟨H.quota i bi (by omega) x xm,?_⟩
    intro y yo
    by_cases yc : y∈C
    · exact mem_union_right _ yc
    obtain ⟨j,l,u,ym⟩ := widen i (B+2) x xm bi (by omega) (by omega) y yo yc
    exact mem_union_left _ (loc2 j y l u ym)
  have highY (x : ℕ) (xy : x∈Y) : r ≤ (outN D V x).card ∧ outN D V x ⊆ ((X ∪ Y) ∪ Z) ∪ C := by
    have xm := (mem_sdiff.mp xy).1
    refine ⟨H.quota (B+2) (by omega) (by omega) x xm,?_⟩
    intro y yo
    by_cases yc : y∈C
    · exact mem_union_right _ yc
    obtain ⟨j,l,u,ym⟩ := widen (B+2) (B+3) x xm (by omega) (by omega) (by omega) y yo yc
    exact mem_union_left _ (loc3 j y l u ym)
  have cost (a : ℕ) (am : a ∈ S) : (X \ outN D X a).card+(r) ≤ X.card+(g-q) := by
    obtain ⟨i,ig,rfl⟩ := c.rep (mem_inter.mp am).2
    have row := (ExtL1HeightThree.base_rows H (by omega)).a _ (mem_inter.mp am).1
    have caps := c.out_cap ig (by omega : 0+1 ≤ q) (.refl _)
    have inc : outN D V (F i) ⊆ X ∪ C := by
      intro y yo
      by_cases yc : y∈C
      · exact mem_union_right _ yc
      rcases mem_union.mp (row.2 yo) with ym | ym
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨ym,yc⟩))
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨ym,yc⟩))
    have bill := pay_off row.1 inc
    have parts := card_sdiff_add_card_eq_card (show outN D X (F i) ⊆ X from fun _ yo => (mem_outN.mp yo).1)
    omega
  let m := (O B).card+(O (B+1)).card+(g-q)-r
  let n := Y.card-r
  let u := 2+2*m+n
  have base := H.lo B le_rfl (by omega)
  apply ExtL1SpillBank.mixed_spill_paid (m := m) (n := n) (u := u) c xv yv
      (show S ⊆ C from inter_subset_right) (by omega) (by omega) (by omega) (by omega)
      (by dsimp [n]; omega) small (by dsimp [m]; omega) ?_ highX highY (by rfl)
      (by dsimp [u,m,n]; omega) (by dsimp [u,m,n]; omega) (by dsimp [u,m,n]; omega)
  intro a am
  have := cost a am
  dsimp [m]
  omega

/-- At a failed closed window either the auxiliary circuit starts higher
at a controlled depth, or each of its second and third successor shells
has at least r vertices off the circuit. -/
theorem failure_frontier {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P : ℕ}
    (H : Window D V L q r B P) (b1 : 1 ≤ B) (height : B+4 ≤ P) (scale : 2*(P-B) ≤ r+1)
    (quantity : 3*(P-B) ≤ r+5) (spacing : 4*(P-B) ≤ r+11)
    (slack : r+(P-B)+1 ≤ q) (wide : ∀ i, B < i → i ≤ P → r < (L i).card)
    (budget : (∑ i ∈ Icc B P, (L i).card)+1 ≤ q+(P-B)*r)
    (fail : ¬∃ x ∈ Yc D V L (P-1), outN D V x ⊆ L P \ Tl D V L P) :
    ∃ g b C, q < g ∧ B ≤ b ∧ b ≤ P ∧
      (b=B → r ≤ (L (B+2) \ C).card ∧ r ≤ (L (B+3) \ C).card) ∧
      (B<b → g+2*(b-B) ≤ q+(P-B)) ∧
      g+(∑ i ∈ Icc B P, (L i \ C).card)+1 ≤ q+(P-B)*r := by
  obtain ⟨g,b,F,C,gq,per,arc,pts,_,_,low,high,below,cross,size⟩ :=
    window_cycle_general H (by omega) (by omega) b1 (by omega) fail
  let circ : Circuit D V C q g F := ⟨H.free,gq,per,arc,pts⟩
  have room : g+(∑ i ∈ Icc B P, (L i \ C).card)+1 ≤ q+(P-B)*r := by omega
  refine ⟨g,b,C,gq,low,high,?_,?_,room⟩
  · rintro rfl
    exact bottom_two circ H height scale quantity spacing slack cross room
  · intro raised
    have eq (i : ℕ) (ib : i<b) : L i \ C=L i := sdiff_eq_left.mpr (below i ib).symm
    apply ExtL1HeightFrontier.raised_limit (O := fun i => (L i \ C).card) raised high (by omega) ?_ ?_ cross room
    · rw [eq B raised]
      exact H.lo B le_rfl (by omega)
    · intro i bi ib
      rw [eq i ib]
      exact wide i bi (by omega)

#print axioms bottom_two
#print axioms failure_frontier
end LeanCH.BR.ExtL1LongSpill
