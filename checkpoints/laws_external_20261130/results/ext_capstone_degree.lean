import checkpoints.laws_external_20261130.results.ext_row_induction
import checkpoints.shen_extension.DotTwoPassShellTransport_20261117
import LeanCH.BR.BRq5All
import LeanCH.BR.BR76Residual

namespace LeanCH.BR.ExtCapstoneDegree
open BRq2 BRq3 ExtRowInduction

/-- The closed strip as an arbitrary finite-set order input. Each finite-set
endpoint already handles smaller hosts directly. -/
theorem capstone_degree {q d : ℕ} (d2 : 2 ≤ d) (dq : d ≤ q) (wide : 2 * d - 5 ≤ q) : CHdegAt q d := by
  intro D V ne deg free
  by_cases shen : 2*d-2 ≤ q
  · exact BRsGen.order_in_window d d2 q shen free deg ne
  by_cases small : d ≤ 5
  · rcases (by omega : d=2 ∨ d=3 ∨ d=4 ∨ d=5) with rfl | rfl | rfl | rfl
    · omega
    · exact BR45.dt_size (by omega) (BRq3.ball_all q (by omega)) free deg ne
    · exact BR45.dt_size (by omega) (BRq4.ball_all4 q dq) free deg ne
    · exact BRq5.card_ge_five_mul dq free deg ne
  by_cases third : q=2*d-5
  · by_cases six : d=6
    · subst d
      have eq : q=7 := by omega
      subst q
      exact BRq6.card_ge_forty_three free deg ne
    obtain ⟨a,ra⟩ : ∃ a, d=a+6 := ⟨d-6,by omega⟩
    subst d
    have eq : q=2*a+7 := by omega
    subst q
    exact DotTwoPassShellTransport.order_third_strip_closed (by omega) free deg ne
  obtain ⟨a,ra⟩ : ∃ a, d=a+5 := ⟨d-5,by omega⟩
  subst d
  have cut : q=2*a+6 ∨ q=2*a+7 := by omega
  rcases cut with rfl | rfl
  · exact ShenFirstStrip.even_strip_order free deg ne
  · have lb := ShenFirstStrip.order_first_strip free deg ne
    by_contra! fail
    exact ShenFirstStrip.odd_endpoint_false free deg (by omega)

#print axioms capstone_degree
end LeanCH.BR.ExtCapstoneDegree
