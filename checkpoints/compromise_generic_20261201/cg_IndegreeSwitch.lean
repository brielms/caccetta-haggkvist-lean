import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V]

def energy (A : V → V → Prop) [DecidableRel A] : ℕ := ∑ u, (inN A u).card^2

variable {A : V → V → Prop} [DecidableRel A] {d : ℕ}

omit [DecidableEq V] in
theorem energy_bound : energy A≤Fintype.card V*(Fintype.card V)^2 := by
  have b := sum_le_sum (s:=(univ : Finset V)) (fun u _ =>
    Nat.pow_le_pow_left (card_le_univ (inN A u)) 2)
  simpa [energy] using b

/-- Extremizing the indegree potential can always be done on the original
vertex type and at the specified regular outdegree. -/
theorem exists_extremal (g : Regular A d) : ∃ (E : V → V → Prop) (_ : DecidableRel E),
    Regular E d ∧ ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → energy F≤energy E := by
  classical
  let witness := fun i => ∃ (F : V → V → Prop) (_ : DecidableRel F), Regular F d ∧ energy F=i
  let B := (range (Fintype.card V*(Fintype.card V)^2+1)).filter witness
  have member (F : V → V → Prop) [DecidableRel F] (ok : Regular F d) : energy F∈B :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le energy_bound),⟨F,inferInstance,ok,rfl⟩⟩
  obtain ⟨i,hi,largest⟩ := exists_max_image B id ⟨_,member A g⟩
  obtain ⟨E,dec,ok,eqn⟩ := (mem_filter.mp hi).2
  exact ⟨E,dec,ok,fun F _ g' => eqn ▸ largest _ (member F g')⟩

theorem energy_switch {x b t : V} (old : A x b) (fresh : ¬A x t)
    (order : (inN A b).card≤(inN A t).card) :
    energy A<energy (replace A x b t) := by
  let E := replace A x b t
  have bt : b≠t := by rintro rfl; exact fresh old
  have atB : inN E b=(inN A b).erase x := by
    ext u; by_cases ux : u=x <;> simp [E,replace,ux,bt]
  have dropped := congrArg card atB
  rw [card_erase_of_mem ((mem_inN ..).mpr old)] at dropped
  have pos := card_pos.mpr (show (inN A b).Nonempty from ⟨x,(mem_inN ..).mpr old⟩)
  have lifted := gain x b t fresh
  change (inN E t).card=(inN A t).card+1 at lifted
  let T := (univ.erase b).erase t
  have same (u : V) (hu : u∈T) : inN E u=inN A u := by
    obtain ⟨ut,rest⟩ := mem_erase.mp hu
    have ub := (mem_erase.mp rest).1
    ext v; by_cases vx : v=x <;> simp [E,replace,vx,ut,ub]
  have eq := sum_congr (s₁:=T) rfl (fun u hu => congrArg (fun B : Finset V => B.card^2) (same u hu))
  have tb := mem_erase.mpr ⟨Ne.symm bt,mem_univ t⟩
  have expand (F : V → V → Prop) [DecidableRel F] : energy F =
      (∑ u∈T,(inN F u).card^2)+(inN F t).card^2+(inN F b).card^2 := by
    rw [energy,←sum_erase_add _ _ (mem_univ b),←sum_erase_add _ _ tb]
  change energy A<energy E
  rw [expand A,expand E,eq,lifted]
  have bb : (inN E b).card+1=(inN A b).card := by omega
  nlinarith

/-- In a potential-maximizing regular graph, an unused arc can only replace
a head of strictly larger indegree. All other neutral targets reach the
source in two steps. No numerical order, degree or rank is fixed. -/
theorem reach_of_switch (g : Regular A d)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → energy F≤energy A)
    {x b t : V} (old : A x b) (non : t∈MaxRoot.neutral A x)
    (rank : (inN A b).card≤(inN A t).card) : ∃ m, A t m ∧ A m x := by
  obtain ⟨tx,noTX,noXT⟩ := (neutral_iff ..).mp non
  by_contra! short
  have reg := regular_replace g old noXT (Ne.symm tx) noTX short
  exact (maximal _ reg).not_gt (energy_switch old noXT rank)

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.reach_of_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.reach_of_switch
