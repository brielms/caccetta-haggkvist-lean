import checkpoints.compromise_generic_20261201.cg_IndependentPacking
import checkpoints.compromise_generic_20261201.cg_MinimumRoot

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y a : V}

/-- Above the packing bound, a family of zero-return vertices must contain
an arc. The degrees of its members need not be equal. -/
theorem arc_of_closed_rows (S : Finset V) (many : Fintype.card V<∑ u∈S,((outN A u).card+1))
    (zero : ∀ u∈S, mark A u true=∅) : ∃ u∈S, ∃ v∈S, A u v := by
  by_contra! independent
  exact many.not_ge (independent_packing S independent (fun u hu _ _ _ => Or.inl (zero u hu)))

/-- At order at most 3d there are at least three maxima when the ceiling
is d+1. If every maximum has zero returns, some arc joins two maxima. -/
theorem Context.maximum_arc (H : Context A s y) (pos : 0<s.d) (first : s.h=s.d+1)
    (room : Fintype.card V≤3*s.d) : ∃ u v, (inN A u).card=s.h ∧ (inN A v).card=s.h ∧ A u v := by
  let _ : Nonempty V := ⟨y⟩
  let S := maxima A s.h
  have lower := WeightedSeymour.max_count_lower H.reg pos room (fun u => first ▸ H.cap u)
  have three : 3≤S.card := by dsimp [S,maxima]; rw [first]; omega
  have many : Fintype.card V<∑ u∈S,((outN A u).card+1) := by
    simp only [H.reg.degree,sum_const,smul_eq_mul]
    have := Nat.mul_le_mul_right (s.d+1) three
    omega
  obtain ⟨u,hu,v,hv,arc⟩ := arc_of_closed_rows S many (fun u hu => H.zero u (mem_filter.mp hu).2)
  exact ⟨u,v,(mem_filter.mp hu).2,(mem_filter.mp hv).2,arc⟩

/-- The two rooted partitions at an arc between maxima have six possibly
nonempty classes. Their sizes are determined by the number of common heads. -/
theorem Context.paired_sizes (H : Context A s y) (narrow : s.z<s.d) (edge : A y a) (full : (inN A a).card=s.h) :
    let R := outN A y
    let Z := neutral A y
    let P := inN A y
    let Q := outN A a
    let W := neutral A a
    let J := inN A a
    let t := (R∩Q).card
    (R∩W).card=0 ∧ (Z∩J).card=0 ∧ (P∩Q).card=0 ∧
    (R∩J).card=s.d-1-t ∧ (Z∩Q).card=s.d-t ∧ (Z∩W).card=s.z+t-s.d ∧
    (P∩J).card=s.h+t-s.d ∧ (P∩W).card=s.d-t ∧ 3*(s.d-s.z)+1≤t ∧ t<s.d := by
  dsimp only
  have head := (mem_outN ..).mpr edge
  have parent := (mem_inN ..).mpr edge
  have rw0 : (outN A y∩neutral A a).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨row,ne⟩ := mem_inter.mp hu
    obtain ⟨ua,noUA,noAU⟩ := (RowReplacement.neutral_iff ..).mp ne
    exact (H.row_comparable narrow head full row ua).elim noAU noUA
  have zj0 : (neutral A y∩inN A a).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨neutral_,par⟩ := mem_inter.mp hu
    have hit : u∈mark A y true := mem_filter.mpr ⟨neutral_,Or.inr ⟨a,mem_inter.mpr
      ⟨(mem_outN ..).mpr ((mem_inN ..).mp par),head⟩⟩⟩
    simp [H.zero y H.full] at hit
  have pq0 : (inN A y∩outN A a).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact H.reg.triangle y a u edge ((mem_outN ..).mp (mem_inter.mp hu).2) ((mem_inN ..).mp (mem_inter.mp hu).1)
  have pR := StarSampling.root_parts H.loop H.reg.digon a (outN A y)
  have pZ := StarSampling.root_parts H.loop H.reg.digon a (neutral A y)
  have pP := StarSampling.root_parts H.loop H.reg.digon a (inN A y)
  have qQ := StarSampling.root_parts H.loop H.reg.digon y (outN A a)
  have qJ := StarSampling.root_parts H.loop H.reg.digon y (inN A a)
  have aZ : a∉neutral A y := fun m => (mem_sdiff.mp m).2 head
  have reverse := H.reg.digon _ _ edge
  simp only [head,ite_true,H.reg.degree] at pR
  simp only [aZ,ite_false,H.neut] at pZ
  simp only [mem_inN,reverse,ite_false,H.full] at pP
  rw [inter_comm (outN A a) (outN A y),inter_comm (outN A a) (neutral A y),inter_comm (outN A a) (inN A y)] at qQ
  rw [inter_comm (inN A a) (outN A y),inter_comm (inN A a) (neutral A y),inter_comm (inN A a) (inN A y)] at qJ
  simp only [mem_outN,reverse,ite_false,H.reg.degree] at qQ
  simp only [parent,ite_true,full] at qJ
  have rank := H.row_rank_floor narrow head full
  rw [inter_comm] at rank
  exact ⟨rw0,zj0,pq0,by omega,by omega,by omega,by omega,by omega,rank,by omega⟩

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.paired_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.paired_sizes