import checkpoints.laws_external_20261130.results.ext_l1_packet_chain

namespace LeanCH.BR.ExtL1InteriorPacket
open Finset BRq2 BRq3 ClaudeLawS6 ExtL1Cycle ExtL1Geometry ExtL1Cases

private theorem saturated {O : ℕ → ℕ} {q g B P r : ℕ}
    (height : B+3 ≤ P) (_r1 : 1 ≤ r) (gq : q < g)
    (cross : ∀ j, B < j → j ≤ P → r ≤ O j+1)
    (high : ∀ i, B+2 ≤ i → i < P → r ≤ O i)
    (room : g+(∑ i ∈ Icc B P,O i)+1 ≤ q+(P-B)*r) :
    g=q+1 ∧ O B=0 ∧ O (B+1)+1=r ∧ O P+1=r ∧ ∀ i, B+2 ≤ i → i < P → O i=r := by
  classical
  let J := Ico (B+2) P
  have span : Icc B P = insert B (insert (B+1) (insert P J)) := by
    ext i; simp only [J,mem_Icc,mem_insert,mem_Ico]; omega
  have left : B ∉ insert (B+1) (insert P J) := by simp only [J,mem_Ico,mem_insert]; omega
  have mid : B+1 ∉ insert P J := by simp only [J,mem_Ico,mem_insert]; omega
  have right : P ∉ J := by simp [J]
  rw [span,sum_insert left,sum_insert mid,sum_insert right] at room
  have mass : (∑ i ∈ J,O i)=(P-(B+2))*r+(∑ i ∈ J,(O i-r)) := by
    have eq : (∑ i ∈ J,O i)=(∑ i ∈ J,(r+(O i-r))) := by
      apply sum_congr rfl
      intro i im
      have := high i (mem_Ico.mp im).1 (mem_Ico.mp im).2
      omega
    rw [eq,sum_add_distrib,sum_const_nat (fun _ _ => rfl)]
    simp [J]
  have length : P-B=P-(B+2)+2 := by omega
  have mul : (P-B)*r=(P-(B+2))*r+2*r := by rw [length,Nat.add_mul]
  rw [mass,mul] at room
  have first := cross (B+1) (by omega) (by omega)
  have last := cross P (by omega) le_rfl
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro i lo hi
  have im : i∈J := mem_Ico.mpr ⟨lo,hi⟩
  have cost := Finset.single_le_sum (f := fun x => O x-r) (fun _ _ => Nat.zero_le _) im
  have := high i lo hi
  omega

/-- When all interior off-circuit widths are at least r the entire reserve
is exhausted. The resulting exact packet chain is impossible. -/
theorem interior_small {D : CH.Digraph} {V C : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P g : ℕ}
    {F : ℕ → ℕ} (c : Circuit D V C q g F) (H : Window D V L q r B P)
    (height : B+3 ≤ P) (scale : P-B+1 ≤ r) (slack : r+(P-B) ≤ q)
    (cross : ∀ j, B < j → j ≤ P → r ≤ (L j \ C).card+1)
    (room : g+(∑ i ∈ Icc B P, (L i \ C).card)+1 ≤ q+(P-B)*r) :
    ∃ i, B+2 ≤ i ∧ i < P ∧ (L i \ C).card < r := by
  classical
  by_contra! high
  let O := fun i => L i \ C
  obtain ⟨length,zero,first,last,mid⟩ := saturated (O := fun i => (O i).card)
    height (by omega) c.long cross high room
  have erased : O B=∅ := card_eq_zero.mp zero
  have allBase : L B ⊆ C := sdiff_eq_empty_iff_subset.mp erased
  let t := P-(B+2)
  let A := fun i => O (B+1+i)
  have width (i : ℕ) (hi : i ≤ t+1) : (A i).card ≤ r := by
    by_cases start : i=0
    · simpa [A,start] using (show (O (B+1)).card ≤ r from by omega)
    by_cases top : B+1+i=P
    · simpa [A,top] using (show (O P).card ≤ r from by omega)
    exact (mid (B+1+i) (by omega) (by dsimp [t] at hi; omega)).le
  have positive (i : ℕ) (hi : i ≤ t) : (A i).Nonempty := by
    apply card_pos.mp
    have cap := cross (B+1+i) (by omega) (by dsimp [t] at hi; omega)
    change r ≤ (A i).card+1 at cap
    omega
  apply ExtL1PacketChain.full_chain (A := A) (t := t) c allBase (by omega)
    (by dsimp [t]; omega) (by have := H.lo B le_rfl (by omega); dsimp [t]; omega)
    (fun _ _ => sdiff_subset.trans (H.sub _)) positive width ?_ ?_ ?_
  · change (O (B+1+(t+1))).card < r
    rw [show B+1+(t+1)=P by dsimp [t]; omega]
    omega
  · intro x xm a am
    obtain ⟨deg,edges⟩ := (ExtL1HeightThree.base_rows H (by omega)).a a am
    apply complete c (by omega) (allBase am) deg (X := O (B+1)) ?_ (by omega) x xm
    intro y yo
    by_cases yc : y∈C
    · exact mem_union_right _ yc
    have yn := (mem_union.mp (edges yo)).resolve_left (fun yb => yc (allBase yb))
    exact mem_union_left _ (mem_sdiff.mpr ⟨yn,yc⟩)
  intro i hi x xm
  have bound : B+1+i ≤ P := by dsimp [t] at hi; omega
  have layer := (mem_sdiff.mp xm).1
  refine ⟨H.quota (B+1+i) (by omega) bound x layer,?_⟩
  intro y yo
  by_cases yc : y∈C
  · exact Or.inl yc
  obtain ⟨j,bj,ji,yj⟩ := H.step (B+1+i) (by omega) bound x layer y yo
  have jb : B < j := lt_of_le_of_ne bj (fun eq => yc (allBase (eq ▸ yj)))
  refine Or.inr ⟨j-(B+1),by omega,?_⟩
  change y∈L (B+1+(j-(B+1))) \ C
  rw [show B+1+(j-(B+1))=j by omega]
  exact mem_sdiff.mpr ⟨yj,yc⟩

/-- A bottom-minimum failure needs an internal deficient packet, strictly
before the last layer and at least four layers after its base. -/
theorem failure_frontier {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P : ℕ}
    (H : Window D V L q r B P) (b1 : 1 ≤ B) (height : B+4 ≤ P) (scale : 2*(P-B) ≤ r+1)
    (quantity : 3*(P-B) ≤ r+5) (spacing : 4*(P-B) ≤ r+11)
    (slack : r+(P-B)+1 ≤ q) (wide : ∀ i, B < i → i ≤ P → r < (L i).card)
    (budget : (∑ i ∈ Icc B P, (L i).card)+1 ≤ q+(P-B)*r)
    (fail : ¬∃ x ∈ Yc D V L (P-1), outN D V x ⊆ L P \ Tl D V L P) :
    ∃ g b C, q < g ∧ B ≤ b ∧ b ≤ P ∧
      (b=B → ∃ i, B+4 ≤ i ∧ i < P ∧ (L i \ C).card+1=r) ∧
      (B < b → g+2*(b-B) ≤ q+(P-B)) := by
  obtain ⟨g,b,F,C,gq,per,arc,pts,_,_,low,hi,below,cross,size⟩ :=
    window_cycle_general H (by omega) (by omega) b1 (by omega) fail
  let circ : Circuit D V C q g F := ⟨H.free,gq,per,arc,pts⟩
  have room : g+(∑ i ∈ Icc B P, (L i \ C).card)+1 ≤ q+(P-B)*r := by omega
  refine ⟨g,b,C,gq,low,hi,?_,?_⟩
  · intro atBase
    subst b
    obtain ⟨i,lo,ip,small⟩ := interior_small circ H (by omega) (by omega) (by omega) cross room
    obtain ⟨one,two⟩ := ExtL1LongSpill.bottom_two circ H height scale quantity spacing slack cross room
    have off := cross i (by omega) ip.le
    refine ⟨i,?_,ip,by omega⟩
    by_contra! early
    rcases (show i=B+2 ∨ i=B+3 by omega) with eq | eq <;> subst i <;> omega
  · intro raised
    have eq (i : ℕ) (ib : i < b) : L i \ C=L i := sdiff_eq_left.mpr (below i ib).symm
    apply ExtL1HeightFrontier.raised_limit (O := fun i => (L i \ C).card) raised hi (by omega) ?_ ?_ cross room
    · rw [eq B raised]
      exact H.lo B le_rfl (by omega)
    · intro i bi ib
      rw [eq i ib]
      exact wide i bi (by omega)

#print axioms interior_small
#print axioms failure_frontier
end LeanCH.BR.ExtL1InteriorPacket
