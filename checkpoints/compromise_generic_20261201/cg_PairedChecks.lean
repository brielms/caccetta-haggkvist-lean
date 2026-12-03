import checkpoints.compromise_generic_20261201.cg_PairedScore

namespace CH.CompromiseGeneric.Paired

theorem parts (value : FullFour.Score) (a b c d : Nat)
    (checks : ∀ i : Fin 27, block value a b c d (27*i.val) 27=true) :
    palette value a b c d=true := by
  apply List.all_eq_true.mpr
  intro j hj
  have le := List.mem_range.mp hj
  have chosen := checks ⟨j/27,by omega⟩
  have done_ := List.all_eq_true.mp chosen (j%27) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change test value a b c d (27*(j/27)+j%27)=true at done_
  change test value a b c d (0+j)=true
  rwa [show 27*(j/27)+j%27=0+j by omega] at done_

theorem positive (value : FullFour.Score) (a b c d ab ac ad bc bd cd : Nat)
    (checked : palette value a b c d=true)
    (trits : ab<3 ∧ ac<3 ∧ ad<3 ∧ bc<3 ∧ bd<3 ∧ cd<3)
    (ok : legal a b c d ab ac ad bc bd cd=true) : 0<value a b c d ab ac ad bc bd cd := by
  let j := ab+3*ac+9*ad+27*bc+81*bd+243*cd
  have fine := List.all_eq_true.mp checked j (List.mem_range.mpr (show j<729 by dsimp [j]; omega))
  change test value a b c d (0+j)=true at fine
  rw [Nat.zero_add] at fine
  have h₁ : j%3=ab := by dsimp [j]; omega
  have h₂ : j/3%3=ac := by dsimp [j]; omega
  have h₃ : j/9%3=ad := by dsimp [j]; omega
  have h₄ : j/27%3=bc := by dsimp [j]; omega
  have h₅ : j/81%3=bd := by dsimp [j]; omega
  have h₆ : j/243%3=cd := by dsimp [j]; omega
  simpa [test,h₁,h₂,h₃,h₄,h₅,h₆,ok] using fine

end CH.CompromiseGeneric.Paired
