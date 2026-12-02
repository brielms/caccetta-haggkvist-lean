import checkpoints.compromise_generic_20261201.cg_ZeroArcOrder
import checkpoints.compromise_generic_20261201.cg_TagSamples
import checkpoints.compromise_generic_20261201.cg_PairedRoots

namespace CH.CompromiseGeneric.Paired
open Finset CH.CompromiseSeven MaxRoot
open Tagged (Frame)
open CH.CompromiseEleven.Flags (mode permitted reverse_mode allowedArc allowedPair)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y a : V}

def Good (A : V → V → Prop) [DecidableRel A] (s : Frame) (a : V) := (inN A a).card=s.h ∧ mark A a true=∅

structure LocalMax (A : V → V → Prop) [DecidableRel A] (s : Frame) (y : V) : Prop where
  reg : RowReplacement.Regular A s.d
  small : SmallUpTo A s.d
  cap : ∀ u, (inN A u).card≤s.h
  full : (inN A y).card=s.h
  neut : (neutral A y).card=s.z
  clear : mark A y true=∅
  width : s.z≤s.d

theorem LocalMax.from_context (H : Tagged.Context A s y) : LocalMax A s y :=
  ⟨H.reg,H.small,H.cap,H.full,H.neut,H.zero y H.full,H.width⟩

theorem LocalMax.loop (H : LocalMax A s y) (x : V) : ¬A x x := fun e => H.reg.digon x x e e
theorem LocalMax.one (H : LocalMax A s y) (u v : V) : mode A u v=1 ↔ A u v := by
  unfold mode; split_ifs <;> simp_all [H.reg.digon]
theorem LocalMax.two (H : LocalMax A s y) (u v : V) : mode A u v=2 ↔ A v u := by
  unfold mode; split_ifs <;> simp_all [H.reg.digon]

theorem LocalMax.order (H : LocalMax A s y) : Fintype.card V=s.pop+1 := by
  obtain ⟨p,q⟩ := partition_sizes H.loop H.reg.digon y
  rw [H.reg.degree,H.neut] at p
  rw [H.full] at q
  unfold Frame.pop; omega

theorem LocalMax.size (H : LocalMax A s y) : (univ.erase y).card=s.pop := by
  rw [card_erase_of_mem (mem_univ y),card_univ,H.order]; omega

theorem LocalMax.at_maximum (H : LocalMax A s y) (good : Good A s a) : LocalMax A s a := by
  obtain ⟨p,q⟩ := partition_sizes H.loop H.reg.digon a
  rw [H.reg.degree] at p
  rw [good.1,H.order] at q
  unfold Frame.pop at q
  exact ⟨H.reg,H.small,H.cap,good.1,by omega,good.2,H.width⟩

theorem LocalMax.row_comparable (H : LocalMax A s y) (narrow : s.z<s.d) {u v : V}
    (hu : u∈outN A y) (good : Good A s u) (hv : v∈outN A y) (vu : v≠u) : A u v ∨ A v u := by
  have bound := row_overlap H.reg hu hv
  rw [H.full,H.order] at bound
  unfold Frame.pop at bound
  exact comparable_of_shared vu.symm good.2 (card_pos.mp (by omega))

theorem LocalMax.mode_four (H : LocalMax A s y) (F : ℕ → V) {i j : ℕ} (hi : i<4) (hj : j<4) :
    Tagged.sampleMode F (mode A) i j=mode A (F i) (F j) := by
  have self (v : V) : mode A v v=0 := by simp [mode,H.loop]
  interval_cases i <;> interval_cases j <;> simp [Tagged.sampleMode,Tagged.modes,reverse_mode H.reg.digon,self]

open Tagged (tagCol base group tag_neut tag_row tag_group)

theorem LocalMax.allowed (H : LocalMax A s y) {u v : V} (uy : u≠y) (uv : A u v) :
    allowedArc (base (tagCol A s y u)) (base (tagCol A s y v))=true := by
  have miss : ¬(group (tagCol A s y u)=1 ∧ group (tagCol A s y v)=0) := by
    rintro ⟨uz,va⟩
    have m : u∈mark A y true := mem_filter.mpr ⟨(tag_neut u uy).mp uz,Or.inr
      ⟨v,mem_inter.mpr ⟨(mem_outN ..).mpr uv,(mem_outN ..).mpr ((tag_row v).mp va)⟩⟩⟩
    simp [H.clear] at m
  have ban := H.reg.triangle y u v
  simp only [allowedArc,base,tag_group] at *
  split_ifs <;> simp_all

theorem LocalMax.pair (H : LocalMax A s y) {u v : V} (uy : u≠y) (vy : v≠y) :
    allowedPair (base (tagCol A s y u)) (base (tagCol A s y v)) (mode A u v)=true := by
  have a := H.allowed (u:=u) (v:=v) uy
  have b := H.allowed (u:=v) (v:=u) vy
  by_cases p : A u v <;> by_cases q : A v u <;> simp_all [allowedPair,H.one,H.two]

theorem LocalMax.paired_sizes (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (good : Good A s a) :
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
  have full := good.1
  have head := (mem_outN ..).mpr edge
  have parent := (mem_inN ..).mpr edge
  have rw0 : (outN A y∩neutral A a).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨row,ne⟩ := mem_inter.mp hu
    obtain ⟨ua,noUA,noAU⟩ := (RowReplacement.neutral_iff ..).mp ne
    exact (H.row_comparable narrow head good row ua).elim noAU noUA
  have zj0 : (neutral A y∩inN A a).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨neutral_,par⟩ := mem_inter.mp hu
    have hit : u∈mark A y true := mem_filter.mpr ⟨neutral_,Or.inr ⟨a,mem_inter.mpr
      ⟨(mem_outN ..).mpr ((mem_inN ..).mp par),head⟩⟩⟩
    simp [H.clear] at hit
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
  have ranks := arc_rank_bounds H.reg H.small edge (H.neut ▸ narrow)
  have rank := ranks.1
  rw [inter_comm (outN A a) (outN A y),rw0,H.neut] at rank
  exact ⟨rw0,zj0,pq0,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end CH.CompromiseGeneric.Paired

/-- info: 'CH.CompromiseGeneric.Paired.LocalMax.paired_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Paired.LocalMax.paired_sizes
