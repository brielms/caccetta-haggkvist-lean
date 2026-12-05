import checkpoints.laws_external_20261130.results.ext_p1_reach_clock

namespace LeanCH.BR.ExtP1SourceCharge
open Finset ExtUniformFar

/-- At a wide starting shell the source excess is disjoint from the
following suffix. It pays the increase in the triangular demand. -/
theorem start_triangle {L : ℕ → Finset ℕ} {r k j X C s : ℕ}
    (lo : ∀ m, 1 ≤ m → m < k → r ≤ (L m).card)
    (mass : suffixExcess L r 0 k ≤ (X : ℤ)) (tri : 2 * r ≤ C * (C + 1))
    (j1 : 1 ≤ j) (jk : j < k) (size : s ≤ (L j).card) :
    ∃ c : ℕ, (c:ℤ) ≤ ((C+X:ℕ):ℤ)-suffixExcess L r j k ∧ 2*s ≤ c*(c+1) := by
  let e := (L j).card-r
  have row := lo j j1 jk
  have eq : r+e=(L j).card := by dsimp [e]; omega
  have eZ : (e:ℤ)=((L j).card:ℤ)-r := Nat.cast_sub row
  have step := suffixExcess_step L r (j-1) k (by omega)
  rw [show j-1+1=j by omega] at step
  have small : suffixExcess L r (j-1) k ≤ suffixExcess L r 0 k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨a,b⟩ := mem_Icc.mp hm
      exact mem_Icc.mpr ⟨by omega,b⟩
    intro m hm _
    obtain ⟨a,b⟩ := mem_Icc.mp hm
    have := lo m (by omega) (by omega)
    omega
  refine ⟨C+e,by omega,?_⟩
  have square := Nat.le_mul_self e
  nlinarith only [tri,size,eq,square,Nat.zero_le (C*e)]

#print axioms start_triangle
end LeanCH.BR.ExtP1SourceCharge
