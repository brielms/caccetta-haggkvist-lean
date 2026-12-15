import checkpoints.direct_capstone.DirectCH.TransitCycle

/-! # Three disjoint outgoing neighborhoods suffice without any stationarity -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Transit
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {D : V → V → Prop} [DecidableRel D] {c : V → I} {i : I}

/-- Select three arcs in a fiber. Their tails have disjoint outgoing
neighborhoods there. Each head can send arcs anywhere outside their union. -/
theorem of_three (u v : Fin 3 → V)
    (tail : ∀ j, c (u j) = i) (head : ∀ j, c (v j) = i)
    (edge : ∀ j, D (u j) (v j))
    (dis : ∀ x, c x = i → ∀ j k, D (u j) x → D (u k) x → j = k)
    (avoid : ∀ x, c x = i → ∀ j k, D (u j) x → ¬D (v k) x) :
    Through D c i := by
  intro w pw
  obtain ⟨j,_,least⟩ := exists_min_image univ (fun k => inside D c w (u k)) univ_nonempty
  refine ⟨u j,v j,tail j,head j,edge j,?_⟩
  have low : 3 * inside D c w (u j) ≤ ∑ k, inside D c w (u k) := by
    simpa using (sum_le_sum (s := univ) (fun k hk => least k hk))
  have pay : (∑ k, inside D c w (u k)) + inside D c w (v j) ≤ total c w i := by
    unfold inside
    rw [sum_comm,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases h : c x = i
    · by_cases yes : ∃ k, D (u k) x
      · obtain ⟨k,hk⟩ := yes
        rw [sum_eq_single k]
        · simp [incoming,tail,head,h,hk,avoid x h k j hk,part]
        · intro l _ ne
          have miss : ¬D (u l) x := fun e => ne (dis x h l k e hk)
          simp [incoming,miss]
        simp
      have miss (k) : ¬D (u k) x := fun e => yes ⟨k,e⟩
      simp only [incoming,miss, and_false, ↓reduceIte,zero_mul,sum_const_zero,zero_add,part,h]
      split <;> simp [(pw x).le]
    simp [part,h,incoming,head,tail,Ne.symm h]
  have easy : w (v j) ≤ inside D c w (u j) := by
    have h := single_le_sum (s := univ) (f := fun x => incoming D c x (u j) * w x)
      (fun x _ => mul_nonneg (by unfold incoming; split <;> norm_num) (pw x).le) (mem_univ (v j))
    simpa [inside,incoming,tail,head,edge] using h
  have bill := discount (u := u j) (v := v j) (i := i) (c := c) (D := D) w pw
    (fun x h => avoid x h j j)
  linarith only [bill,pay,low,easy]

end Transit

end
end LeanCH.DirectCapstone.SquareLift
