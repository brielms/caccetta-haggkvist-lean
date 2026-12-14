import checkpoints.direct_capstone.DirectCH.PotentialFlow

/-! # A maximal three-free graph separating the arc dual from stationary walks -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone
namespace Ten

abbrev V := Fin 10

def rows : V → ℕ := ![98,132,24,113,289,322,130,276,512,79]
def edge (i j : V) : Prop := (rows i).testBit j.val = true
instance : DecidableRel edge := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val = true))

def weight : V → ℤ := ![8,82,55,28,51,46,59,8,46,8]
def price : V → ℤ := ![10,-6,-22,64,-38,18,48,0,-54,-62]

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

set_option maxHeartbeats 4500000 in
theorem eight : ∀ i j, edge i j → 8 ≤ bill edge weight i j + price i - price j := by
  decide +kernel

theorem blocked : ¬Stationary edge :=
  no_stationary free weight price (by decide +kernel)
    (fun i j a => le_trans (by decide) (eight i j a))

theorem feasible : Psi2AutomatonDual edge := by
  intro _
  let μ (i j : V) : ℝ := if i = 8 ∧ j = 9 then 1 else 0
  have nn (i j) : 0 ≤ μ i j := by unfold μ; split <;> norm_num
  refine ⟨μ,nn,?_,?_,?_⟩
  · intro i j off
    exact ite_eq_right fun e => off (by rw [e.1,e.2]; decide +kernel)
  · have p : 0 < μ 8 9 := by simp [μ]
    exact p.trans_le ((single_le_sum (f := μ 8) (fun j _ => nn 8 j) (mem_univ 9)).trans
      (single_le_sum (f := fun i => ∑ j, μ i j)
        (fun i _ => sum_nonneg fun j _ => nn i j) (mem_univ 8)))
  intro x
  have zero : (∑ u ∈ inN edge x, ∑ v ∈ inN edge x, μ u v) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ite_eq_right fun e => ?_
    have miss : ∀ y, edge 8 y → ¬edge 9 y := by decide +kernel
    rw [e.1] at hu
    rw [e.2] at hv
    exact miss x (mem_inN.mp hu) (mem_inN.mp hv)
  rw [zero,mul_zero]
  exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _)

end Ten

theorem separation :
    ∃ (D : Fin 10 → Fin 10 → Prop) (_ : DecidableRel D), IsQFree D 3 ∧
      ShortReturnComplete D 3 ∧ Psi2AutomatonDual D ∧ ¬Stationary D :=
  ⟨Ten.edge, inferInstance, Ten.free, Ten.complete, Ten.feasible, Ten.blocked⟩

end
end LeanCH.DirectCapstone.SquareLift
