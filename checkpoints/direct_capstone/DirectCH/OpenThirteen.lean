import checkpoints.direct_capstone.DirectCH.OpenLinks

/-! # A maximal graph where four compatible links cannot pay the arc inequalities -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone
namespace Thirteen

abbrev V := Fin 13

def rows : V → ℕ := ![30,516,232,144,1026,2368,280,4384,1,492,934,347,2419]
def edge (i j : V) : Prop := (rows i).testBit j.val = true
instance : DecidableRel edge := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val = true))

def weight : V → ℤ := ![1,45,34,34,60,17,23,34,56,1,1,1,1]

/-- Lower bounds indexed by the number of links still to traverse. -/
def pot : ℕ → V → ℤ
  | 0 => fun _ => 0
  | 1 => ![65,-2,32,-36,-3,-37,-55,-26,-2,-3,-25,-52,-34]
  | 2 => ![59,30,6,-62,-5,-39,-57,-28,63,-5,-27,-54,-36]
  | 3 => ![33,4,3,-64,27,19,-8,37,57,4,37,11,29]
  | _ => fun _ => 1

set_option maxHeartbeats 2200000 in
theorem free : IsQFree edge 3 := by
  have l : ∀ i, ¬edge i i := by decide +kernel
  have d : ∀ i j, edge i j → ¬edge j i := by decide +kernel
  have t : ∀ i j k, edge i j → edge j k → ¬edge k i := by decide +kernel
  intro k hk le i walk
  interval_cases k
  · obtain ⟨j,a,rfl⟩ := walk
    exact l _ a
  · obtain ⟨j,a,z,b,e⟩ := walk
    change z = i at e
    subst z
    exact d i j a b
  obtain ⟨j,a,z,b,x,c,e⟩ := walk
  change x = i at e
  subst x
  exact t i j z a b c

set_option maxHeartbeats 2200000 in
theorem complete : ShortReturnComplete edge 3 := by
  have full : ∀ i j, edge j i ∨ i = j ∨ edge i j ∨ ∃ k, edge i k ∧ edge k j := by
    decide +kernel
  intro i j
  rcases full i j with e | e | e | ⟨k,a,b⟩
  · exact .inl e
  · exact .inr ⟨0,by decide,e⟩
  · exact .inr ⟨1,by decide,j,e,rfl⟩
  exact .inr ⟨2,by decide,k,a,j,b,rfl⟩


set_option maxHeartbeats 10000000 in
theorem lower : ∀ t : Fin 4, ∀ i j, edge i j →
    pot (t.val + 1) i ≤ bill edge weight i j + pot t.val j := by
  decide +kernel

theorem blocked : ¬OpenDual edge 4 :=
  no_open_dual free (by decide) weight pot (by decide +kernel) (fun _ => rfl)
    (fun _ => le_rfl) (fun t ht => lower ⟨t,ht⟩)

theorem positive : ∀ i, 0 < (outN edge i).card := by decide +kernel
theorem feasible : Psi2AutomatonDual edge := by
  intro _
  let μ (i j : V) : ℝ := if i = 8 ∧ j = 0 then 1 else 0
  have nn (i j) : 0 ≤ μ i j := by unfold μ; split <;> norm_num
  refine ⟨μ,nn,?_,?_,?_⟩
  · intro i j off
    exact ite_eq_right fun e => off (by rw [e.1,e.2]; decide +kernel)
  · have p : 0 < μ 8 0 := by simp [μ]
    exact p.trans_le ((single_le_sum (f := μ 8) (fun j _ => nn 8 j) (mem_univ 0)).trans
      (single_le_sum (f := fun i => ∑ j, μ i j)
        (fun i _ => sum_nonneg fun j _ => nn i j) (mem_univ 8)))
  intro x
  have zero : (∑ u ∈ inN edge x, ∑ v ∈ inN edge x, μ u v) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ite_eq_right fun e => ?_
    have miss : ∀ y, edge 8 y → ¬edge 0 y := by decide +kernel
    rw [e.1] at hu
    rw [e.2] at hv
    exact miss x (mem_inN.mp hu) (mem_inN.mp hv)
  rw [zero,mul_zero]
  exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _)


end Thirteen

theorem four_separation :
    ∃ (D : Fin 13 → Fin 13 → Prop) (_ : DecidableRel D), IsQFree D 3 ∧
      ShortReturnComplete D 3 ∧ (∀ i, 0 < (outN D i).card) ∧
      Psi2AutomatonDual D ∧ ¬OpenDual D 4 :=
  ⟨Thirteen.edge, inferInstance, Thirteen.free, Thirteen.complete, Thirteen.positive,
    Thirteen.feasible, Thirteen.blocked⟩

end
end LeanCH.DirectCapstone.SquareLift
