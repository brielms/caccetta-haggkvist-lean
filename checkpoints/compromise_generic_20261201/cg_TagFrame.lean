import checkpoints.compromise_generic_20261201.cg_DensePairs
import checkpoints.compromise_generic_20261201.cg_StarRoot
import checkpoints.compromise_generic_20261201.cg_TagPopulation

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

structure Context (A : V → V → Prop) [DecidableRel A] (s : Frame) (y : V) : Prop where
  reg : RowReplacement.Regular A s.d
  small : SmallUpTo A s.d
  cap : ∀ x, (inN A x).card≤s.h
  full : (inN A y).card=s.h
  neut : (neutral A y).card=s.z
  zero : ∀ x, (inN A x).card=s.h → mark A x true=∅
  width : s.z≤s.d

def tagCol (A : V → V → Prop) [DecidableRel A] (s : Frame) (y x : V) : ℕ :=
  2*(if A y x then 0 else if A x y then 2 else 1)+(if (inN A x).card=s.h then 1 else 0)

omit [DecidableEq V] in
theorem tag_group (x : V) : group (tagCol A s y x)=(if A y x then 0 else if A x y then 2 else 1) := by
  unfold group tagCol; split_ifs <;> decide

omit [DecidableEq V] in
theorem tag_rich (x : V) : rich (tagCol A s y x)=decide ((inN A x).card=s.h) := by
  unfold rich tagCol; split_ifs <;> simp_all

omit [DecidableEq V] in
theorem tag_lt (x : V) : tagCol A s y x<6 := by unfold tagCol; split_ifs <;> decide

theorem Context.loop (H : Context A s y) (x : V) : ¬A x x := fun e => H.reg.digon x x e e

theorem Context.order (H : Context A s y) : Fintype.card V=s.pop+1 := by
  obtain ⟨p,q⟩:= partition_sizes H.loop H.reg.digon y
  rw [H.reg.degree,H.neut] at p
  rw [H.full] at q
  unfold Frame.pop; omega

theorem Context.size (H : Context A s y) : (univ.erase y).card=s.pop := by
  rw [card_erase_of_mem (mem_univ y),card_univ,H.order]; omega

omit [DecidableEq V] in
theorem tag_row (x : V) : group (tagCol A s y x)=0 ↔ A y x := by
  rw [tag_group]; split_ifs <;> simp_all

theorem Context.tag_par (H : Context A s y) (x : V) : group (tagCol A s y x)=2 ↔ A x y := by
  rw [tag_group]; split_ifs <;> simp_all [H.reg.digon]

theorem tag_neut (x : V) (hx : x≠y) : group (tagCol A s y x)=1 ↔ x∈neutral A y := by
  rw [tag_group,RowReplacement.neutral_iff]; split_ifs <;> simp_all

theorem Context.one (H : Context A s y) (u v : V) : mode A u v=1 ↔ A u v := by
  unfold mode; split_ifs <;> simp_all [H.reg.digon]

theorem Context.two (H : Context A s y) (u v : V) : mode A u v=2 ↔ A v u := by
  unfold mode; split_ifs <;> simp_all [H.reg.digon]

theorem Context.stats (H : Context A s y) {u : V} (uy : u≠y) :
    (StarSampling.actual A y u).valid s.d s.h s.z (base (tagCol A s y u))=true := by
  have eq : base (tagCol A s y u)=tag A y true u := by
    unfold base tag
    rw [tag_group,H.zero y H.full]
    split_ifs <;> simp_all
  rw [eq,←H.full,←H.neut]
  exact StarSampling.valid_actual H.loop H.reg.digon H.reg.triangle s.d H.reg.degree H.small y u uy
    (fun v => H.full ▸ H.cap v) (H.zero y H.full) (H.neut ▸ H.width)

theorem Context.budget_counts (H : Context A s y) {u b c : V} (uy : u≠y) (by_ : b≠y) (cy : c≠y) :
    let col := tagCol A s y
    let t := triple col (mode A) u b c
    let k := StarSampling.actual A y u
    (active s t 0=true → 3*(k.inA+k.inZ)+2*k.outA+(if group t.u=2 then 1 else 4)≤3*s.z) ∧
    (active s t 1=true → 3*(k.inZ+k.inP)+2*k.outZ+(if group t.u=0 then 1 else 4)+3*s.d≤3*(s.z+s.h)) := by
  let col := tagCol A s y
  let k := StarSampling.actual A y u
  let a := group (col u)
  have st := H.stats uy
  change k.valid s.d s.h s.z (if a==0 then 0 else if a==1 then 2 else 3)=true at st
  have al : a=0 ∨ a=1 ∨ a=2 := by dsimp [a,col]; rw [tag_group]; split_ifs <;> simp
  have hitA (x : V) (ax : group (col x)=0) (ux : mode A u x=1) : 0<k.outA :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_outN ..).mpr ((H.one ..).mp ux),(mem_outN ..).mpr ((tag_row x).mp ax)⟩⟩
  have hitZ (x : V) (xy : x≠y) (zx : group (col x)=1) (ux : mode A u x=1) : 0<k.outZ :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_outN ..).mpr ((H.one ..).mp ux),(tag_neut x xy).mp zx⟩⟩
  simp only [StarSampling.Counts.valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at st
  change (active s (triple col (mode A) u b c) 0=true → _) ∧ (active s (triple col (mode A) u b c) 1=true → _)
  constructor
  · intro act
    change 3*(k.inA+k.inZ)+2*k.outA+(if a=2 then 1 else 4)≤3*s.z
    simp only [active,triple,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,BEq.rfl,ite_true,decide_eq_true_eq] at act
    have hit : 0<k.outA := by
      rcases act with (⟨ar,lt⟩ | ⟨ab,ub⟩) | ⟨ac,uc⟩
      · change a=0 at ar; simp [ar] at st; omega
      · exact hitA b ab ub
      · exact hitA c ac uc
    rcases al with h|h|h <;> simp [h] at st ⊢ <;> omega
  · intro act
    change 3*(k.inZ+k.inP)+2*k.outZ+(if a=0 then 1 else 4)+3*s.d≤3*(s.z+s.h)
    simp [active,triple] at act
    have hit : 0<k.outZ := by
      rcases act with (ar | ⟨ab,ub⟩) | ⟨ac,uc⟩
      · change a=0 at ar; simp [ar] at st; omega
      · exact hitZ b by_ ab ub
      · exact hitZ c cy ac uc
    rcases al with h|h|h <;> simp [h] at st ⊢ <;> omega

end CH.CompromiseGeneric.Tagged