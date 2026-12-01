import checkpoints.laws_external_20261130.results.ext_l1_interior_packet
import checkpoints.laws_external_20261130.results.ext_l1_paid_plateau

namespace LeanCH.BR.ExtL1DisplacedPacket
open Finset BRq2 BRq3 ClaudeLawS6 ExtL1Cycle ExtL1Geometry ExtL1Cases

private theorem prefix_reserve {O : ℕ → ℕ} {q g r B P p : ℕ}
    (lo : B+2 ≤ p) (hi : p ≤ P) (r1 : 1 ≤ r)
    (cross : ∀ j, B < j → j ≤ P → r ≤ O j+1)
    (earlier : ∀ j, B+2 ≤ j → j < p → r ≤ O j)
    (room : g+(∑ i ∈ Icc B P,O i)+1 ≤ q+(P-B)*r) :
    g+O B+O (B+1)+(p-(B+2))+2 ≤ q+(P-B)+r := by
  let J := Ico (B+2) p
  let T := Icc p P
  have span : Icc B P=insert B (insert (B+1) (J ∪ T)) := by
    ext i; simp only [J,T,mem_Icc,mem_Ico,mem_union,mem_insert]; omega
  have left : B ∉ insert (B+1) (J ∪ T) := by simp only [J,T,mem_insert,mem_union,mem_Ico,mem_Icc]; omega
  have next : B+1 ∉ J ∪ T := by simp only [J,T,mem_union,mem_Ico,mem_Icc]; omega
  have dis : Disjoint J T := disjoint_left.mpr (fun i im it' => by
    have := (mem_Ico.mp im).2; have := (mem_Icc.mp it').1; omega)
  rw [span,sum_insert left,sum_insert next,sum_union dis] at room
  have a := sum_le_sum (s := J) (f := fun _ => r) (g := O) (fun i im =>
    earlier i (mem_Ico.mp im).1 (mem_Ico.mp im).2)
  have b := sum_le_sum (s := T) (f := fun _ => r-1) (g := O) (fun i im => by
    have := cross i (by have := (mem_Icc.mp im).1; omega) (mem_Icc.mp im).2; omega)
  simp only [J,T,sum_const,Nat.card_Ico,Nat.card_Icc,nsmul_eq_mul] at a b
  change (p-(B+2))*r ≤ ∑ i∈J,O i at a
  change (P+1-p)*(r-1) ≤ ∑ i∈T,O i at b
  have h : P-B=(p-(B+2))+(P+1-p)+1 := by omega
  have bmul : (P+1-p)*(r-1)+(P+1-p)=(P+1-p)*r := by
    rw [←Nat.mul_succ,show (r-1).succ=r by omega]
  rw [h,Nat.add_mul,Nat.add_mul,one_mul,←bmul] at room
  omega

/-- Before the first internally undersized packet there must be an oversized
one; arbitrary missing direct heads in the initial packet cannot pay the dip. -/
theorem before_low {D : CH.Digraph} {V C : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P p g : ℕ}
    {F : ℕ → ℕ} (c : Circuit D V C q g F) (H : Window D V L q r B P)
    (height : B+4 ≤ p) (bound : p ≤ P) (scale : 2*(P-B) ≤ r+1)
    (quantity : 3*(P-B) ≤ r+5) (spacing : 4*(P-B) ≤ r+11) (slack : r+(P-B)+1 ≤ q)
    (cross : ∀ j, B < j → j ≤ P → r ≤ (L j \ C).card+1)
    (room : g+(∑ i ∈ Icc B P, (L i \ C).card)+1 ≤ q+(P-B)*r)
    (earlier : ∀ j, B+2 ≤ j → j < p → r ≤ (L j \ C).card) (low : (L p \ C).card < r) :
    ∃ j, B+2 ≤ j ∧ j < p ∧ r < (L j \ C).card := by
  classical
  by_contra! upper
  let O := fun i => L i \ C
  let X := O B ∪ O (B+1)
  let S := L B ∩ C
  let t := p-(B+2)
  let A := fun i : ℕ => if i=0 then X else O (B+1+i)
  let m := (O B).card+(O (B+1)).card+(g-q)-r
  have gq := c.long
  have price := prefix_reserve (O := fun i => (O i).card) (by omega) bound (by omega) cross earlier room
  change g+(O B).card+(O (B+1)).card+t+2 ≤ q+(P-B)+r at price
  have a1 := cross (B+1) (by omega) (by omega)
  change r ≤ (O (B+1)).card+1 at a1
  have cut := card_inter_add_card_sdiff (L B) C
  change S.card+(O B).card=(L B).card at cut
  have large := H.lo B le_rfl (by omega)
  have two : 2 ≤ t := by dsimp [t]; omega
  have xsmall := card_union_le (O B) (O (B+1))
  change X.card ≤ (O B).card+(O (B+1)).card at xsmall
  have xbig := card_le_card (show O (B+1) ⊆ X from subset_union_right)
  have zero : A 0=X := by simp [A]
  have pos (i : ℕ) (one : 1 ≤ i) : A i=O (B+1+i) := by simp [A,show i≠0 by omega]
  have dist (i : ℕ) (it : i ≤ t) : B+1+i < p := by dsimp [t] at it; omega
  have inside (i : ℕ) (_it : i ≤ t) : A i ⊆ V := by
    by_cases z : i=0
    · subst i; rw [zero]; exact union_subset (sdiff_subset.trans (H.sub _)) (sdiff_subset.trans (H.sub _))
    rw [pos i (by omega)]
    exact sdiff_subset.trans (H.sub _)
  have can (i : ℕ) (it : i ≤ t) : (A i).Nonempty := by
    by_cases z : i=0
    · subst i; rw [zero]; exact card_pos.mp (by omega)
    rw [pos i (by omega)]
    have prior := earlier (B+1+i) (by omega) (dist i it)
    change r ≤ (O (B+1+i)).card at prior
    exact card_pos.mp (by omega)
  have time (i : ℕ) (it : i ≤ t) : (A i).card+t ≤ q := by
    by_cases z : i=0
    · subst i; rw [zero]; omega
    rw [pos i (by omega)]
    have cap := upper (B+1+i) (by omega) (dist i it)
    change (O (B+1+i)).card ≤ r at cap
    dsimp [t]
    omega
  have small (i : ℕ) (it : i ≤ t) : (A (i+1)).card ≤ r := by
    rw [pos _ (by omega)]
    by_cases last : B+1+(i+1)=p
    · rw [last]; exact low.le
    exact upper _ (by omega) (by dsimp [t] at it; omega)
  have holes (a : ℕ) (am : a∈S) : (A 0 \ outN D (A 0) a).card ≤ m := by
    obtain ⟨i,ig,rfl⟩ := c.rep (mem_inter.mp am).2
    have row := (ExtL1HeightThree.base_rows H (by omega)).a _ (mem_inter.mp am).1
    have cap := c.out_cap ig (by omega : 0+1 ≤ q) (.refl _)
    have inside' : outN D V (F i) ⊆ X ∪ C := by
      intro y yo
      by_cases yc : y∈C
      · exact mem_union_right _ yc
      rcases mem_union.mp (row.2 yo) with a | b
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨a,yc⟩))
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨b,yc⟩))
    have paid := pay_off row.1 inside'
    have split := card_sdiff_add_card_eq_card (show outN D X (F i) ⊆ X from fun _ yo => (mem_outN.mp yo).1)
    rw [zero]
    dsimp [m]
    omega
  have finalWidth : (A (t+1)).card < r := by
    rw [pos _ (by omega),show B+1+(t+1)=p by dsimp [t]; omega]; exact low
  apply ExtL1PaidPlateau.paired_chain (A := A) (t := t) (m := m) c
    (show S ⊆ C from inter_subset_right) inside can time small finalWidth holes
    (by rw [zero]; dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)
  intro i it x xm
  obtain ⟨j,bj,ji,xj⟩ : ∃ j, B ≤ j ∧ j ≤ B+1+i ∧ x∈L j := by
    by_cases z : i=0
    · subst i; rw [zero] at xm
      rcases mem_union.mp xm with x0 | x1
      · exact ⟨B,le_rfl,by omega,(mem_sdiff.mp x0).1⟩
      exact ⟨B+1,by omega,by omega,(mem_sdiff.mp x1).1⟩
    rw [pos i (by omega)] at xm
    exact ⟨B+1+i,by omega,le_rfl,(mem_sdiff.mp xm).1⟩
  have jp : j ≤ P := by have := dist i it; omega
  refine ⟨H.quota j bj jp x xj,?_⟩
  intro y yo
  by_cases yc : y∈C
  · exact Or.inl yc
  obtain ⟨k,bk,kj,yk⟩ := H.step j bj jp x xj y yo
  by_cases base : k ≤ B+1
  · refine Or.inr ⟨0,by omega,?_⟩
    rw [zero]
    rcases (show k=B ∨ k=B+1 by omega) with z | z
    · subst k; exact mem_union_left _ (mem_sdiff.mpr ⟨yk,yc⟩)
    subst k; exact mem_union_right _ (mem_sdiff.mpr ⟨yk,yc⟩)
  refine Or.inr ⟨k-(B+1),by omega,?_⟩
  rw [pos _ (by omega),show B+1+(k-(B+1))=k by omega]
  exact mem_sdiff.mpr ⟨yk,yc⟩

/-- Every bottom-minimum failure has a strictly oversized earlier packet
and a strictly undersized later one. Both indices are internal. -/
theorem failure_frontier {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P : ℕ}
    (H : Window D V L q r B P) (b1 : 1 ≤ B) (height : B+4 ≤ P) (scale : 2*(P-B) ≤ r+1)
    (quantity : 3*(P-B) ≤ r+5) (spacing : 4*(P-B) ≤ r+11)
    (slack : r+(P-B)+1 ≤ q) (wide : ∀ i, B < i → i ≤ P → r < (L i).card)
    (budget : (∑ i ∈ Icc B P, (L i).card)+1 ≤ q+(P-B)*r)
    (fail : ¬∃ x ∈ Yc D V L (P-1), outN D V x ⊆ L P \ Tl D V L P) :
    ∃ g b C, q < g ∧ B ≤ b ∧ b ≤ P ∧
      (b=B → ∃ i j, B+2 ≤ i ∧ i < j ∧ B+4 ≤ j ∧ j < P ∧ r < (L i \ C).card ∧
        (L j \ C).card+1=r) ∧ (B < b → g+2*(b-B) ≤ q+(P-B)) := by
  classical
  obtain ⟨g,b,F,C,gq,per,arc,pts,_,_,low,hi,below,cross,size⟩ :=
    window_cycle_general H (by omega) (by omega) b1 (by omega) fail
  let circ : Circuit D V C q g F := ⟨H.free,gq,per,arc,pts⟩
  have room : g+(∑ i ∈ Icc B P, (L i \ C).card)+1 ≤ q+(P-B)*r := by omega
  refine ⟨g,b,C,gq,low,hi,?_,?_⟩
  · intro base; subst b
    let bad := fun i => B+2 ≤ i ∧ i < P ∧ (L i \ C).card < r
    have existsBad : ∃ i,bad i :=
      ExtL1InteriorPacket.interior_small circ H (by omega) (by omega) (by omega) cross room
    let p := Nat.find existsBad
    have h := Nat.find_spec existsBad
    change B+2 ≤ p ∧ p < P ∧ (L p \ C).card < r at h
    have pre (j : ℕ) (jb : B+2 ≤ j) (jp : j < p) : r ≤ (L j \ C).card := by
      by_contra! small
      exact Nat.find_min existsBad jp ⟨jb,by omega,small⟩
    obtain ⟨one,two⟩ := ExtL1LongSpill.bottom_two circ H height scale quantity spacing slack cross room
    have late : B+4 ≤ p := by
      by_contra! early
      rcases (show p=B+2 ∨ p=B+3 by omega) with eq | eq <;> rw [eq] at h <;> omega
    obtain ⟨i,ib,ip,top⟩ := before_low circ H late h.2.1.le scale quantity spacing slack cross room pre h.2.2
    have floor := cross p (by omega) h.2.1.le
    exact ⟨i,p,ib,ip,late,h.2.1,top,by omega⟩
  · intro raised
    have eq (i : ℕ) (ib : i < b) : L i \ C=L i := sdiff_eq_left.mpr (below i ib).symm
    apply ExtL1HeightFrontier.raised_limit (O := fun i => (L i \ C).card) raised hi (by omega) ?_ ?_ cross room
    · rw [eq B raised]
      exact H.lo B le_rfl (by omega)
    · intro i bi ib
      rw [eq i ib]
      exact wide i bi (by omega)

#print axioms before_low
#print axioms failure_frontier
end LeanCH.BR.ExtL1DisplacedPacket
