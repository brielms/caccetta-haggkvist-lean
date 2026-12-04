import checkpoints.compromise_generic_20261201.cg_PairedCells

namespace CH.CompromiseGeneric.Paired
open Finset CH.CompromiseSeven MaxRoot
open Tagged (Context Frame ind)
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

def zone (A : V → V → Prop) [DecidableRel A] (y : V) (j : Nat) :=
  if j=0 then available A y else farSide A y

theorem zone_iff (H : LocalMax A s y) {x : V} (ne : x≠y) (j : Nat) :
    inside j (code A y x)=true ↔ x∈zone A y j := by
  by_cases a : A y x <;> by_cases b : A x y <;> by_cases zero : j=0 <;>
    simp_all [zone,inside,code,farSide,neutral,available,H.reg.digon]

theorem cost_sum (H : LocalMax A s y) (j : Nat) (u : V) :
    (∑ x∈univ.erase y,cost j (code A y x) (mode A u x))=
      2*((outN A u∩region A y j).card:ℤ)+3*((inN A u∩zone A y j).card:ℤ) := by
  let B := univ.erase y
  have o (x : V) (hx : x∈B) : ((code A y x==j) && (mode A u x==1))=true ↔ x∈outN A u∩region A y j := by
    simp only [Bool.and_eq_true,beq_iff_eq,H.one,mem_inter,mem_outN,region,mem_filter]
    exact ⟨fun h => ⟨h.2,hx,h.1⟩,fun h => ⟨h.2.2,h.1⟩⟩
  have i (x : V) (hx : x∈B) : (inside j (code A y x) && (mode A u x==2))=true ↔ x∈inN A u∩zone A y j := by
    simp only [Bool.and_eq_true,beq_iff_eq,H.two,zone_iff H (mem_erase.mp hx).1,mem_inter,mem_inN,and_comm]
  have os : outN A u∩region A y j⊆B := fun x hx => (mem_filter.mp (mem_inter.mp hx).2).1
  have ins : inN A u∩zone A y j⊆B := by
    intro x hx
    have z := (mem_inter.mp hx).2
    by_cases j0 : j=0
    · exact (mem_sdiff.mp (show x∈available A y by simpa [zone,j0] using z)).1
    · rcases mem_union.mp (show x∈farSide A y by simpa [zone,j0] using z) with m|m
      · exact (mem_sdiff.mp (mem_sdiff.mp m).1).1
      · exact mem_erase.mpr ⟨by rintro rfl; exact H.loop _ ((mem_inN ..).mp m),mem_univ _⟩
  simp only [cost,sum_add_distrib,←mul_sum]
  rw [Tagged.sum_indicator B _ _ o,Tagged.sum_indicator B _ _ i,
    inter_eq_left.mpr os,inter_eq_left.mpr ins]

theorem root_cost (H : LocalMax A s y) (narrow : s.z<s.d) {u : V} (uy : u≠y) (j : Nat) (kind : j=0 ∨ j=2)
    (activated : code A y u=0 ∨ ∃ x, x≠y ∧ code A y x=j ∧ A u x) :
    (if inside j (code A y u) then (4:ℤ) else 1)-3*(if j==0 then (s.z:ℤ) else (s.z:ℤ)+s.h-s.d)+
      (∑ x∈univ.erase y,cost j (code A y x) (mode A u x))≤0 := by
  obtain ⟨reg0,reg2,_⟩ := regions H
  have row (e : code A y u=0) : u∈outN A y := reg0 ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨uy,mem_univ _⟩,e⟩
  have hit : (outN A u∩region A y j).Nonempty := by
    rcases activated with first | ⟨x,xy,cx,ux⟩
    · rcases kind with rfl|rfl
      · rw [reg0]; exact row_hits_row H.reg.digon H.reg.triangle s.d H.reg.degree y (row first) (H.neut ▸ narrow)
      · rw [reg2]; exact row_hits_neutral H.loop H.reg.digon H.reg.triangle s.d H.reg.degree y (row first)
    · exact ⟨x,mem_inter.mpr ⟨(mem_outN ..).mpr ux,mem_filter.mpr ⟨mem_erase.mpr ⟨xy,mem_univ _⟩,cx⟩⟩⟩
  rw [cost_sum H,if_congr (zone_iff H uy j) rfl rfl]
  rcases kind with rfl|rfl
  · rw [reg0] at hit ⊢
    have bound := budget H.loop H.reg.digon H.reg.triangle s.d H.reg.degree H.small y u hit
    rw [H.neut] at bound
    simp only [zone,ite_true,BEq.rfl]
    by_cases c : u∈available A y <;> simp [c] at bound ⊢ <;> omega
  · rw [reg2] at hit ⊢
    have bound := neutral_budget H.loop H.reg.digon H.reg.triangle s.d H.reg.degree H.small y u (H.clear)
      (by rw [H.neut]; exact H.width) hit
    rw [H.neut,H.full] at bound
    by_cases c : u∈farSide A y <;> simp [zone,c] at bound ⊢ <;> omega

end CH.CompromiseGeneric.Paired

/-- info: 'CH.CompromiseGeneric.Paired.root_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Paired.root_cost
