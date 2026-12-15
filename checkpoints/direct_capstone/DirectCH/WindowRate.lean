import checkpoints.direct_capstone.DirectCH.WindowBits

/-! # Nonnegative vertex prices from signed local coefficients -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Window
variable {V : Type} {t : Equiv.Perm V} {b : V → Bool} {q : V → ℝ}

def price (t : Equiv.Perm V) (q : V → ℝ) (i : V) :=
  q (t.symm (t.symm i)) + q (t.symm i) + q i

/-- The cost at an optional head is offset by the saving two steps
later, together with the contribution of the three base neighborhoods. -/
structure Rates (t : Equiv.Perm V) (b : V → Bool) (q : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ price t q i
  nz : ∃ i, 0 < price t q i
  col : ∀ i, 3 * (if b (t.symm i) then price t q (t.symm i) else 0) ≤
    2 * q (t.symm (t.symm i)) + 2 * q (t.symm i) - q i +
      3 * (if b i && b (t i) then price t q (t (t i)) else 0)

private def read (t : Equiv.Perm V) (b : V → Bool) (i : V) : ℝ :=
  tick (b (t.symm (t.symm (t.symm i)))) (b (t.symm (t.symm i))) (b (t.symm i)) (b i)
    (b (t i)) (b (t (t i))) (b (t (t (t i)))) (b (t (t (t (t i)))))
    (b (t (t (t (t (t i)))))) (b (t (t (t (t (t (t i)))))))

private lemma actual {f g h : Bool} {A B C D E F : ℤ} (ok : check f g h A B C D E F = true) :
    0 ≤ (B : ℝ) + C + D ∧
    (h = false → 0 < ((A : ℝ) + B + C) + (B + C + (D : ℝ)) + (C + D + (E : ℝ))) ∧
    3 * (if f then (A : ℝ) + B + C else 0) ≤
      2 * (B : ℝ) + 2 * C - D + 3 * (if g && h then (D : ℝ) + E + F else 0) := by
  simp only [check,decide_eq_true_eq] at ok
  refine ⟨by exact_mod_cast ok.1,fun no => by exact_mod_cast ok.2.1 no,?_⟩
  have le := (Int.cast_le (R := ℝ)).mpr ok.2.2
  push_cast at le
  exact le

private theorem at_vertex (t : Equiv.Perm V) (b : V → Bool) (i : V) :
    let q := read t b
    0 ≤ price t q i ∧
    (b (t i) = false → 0 < price t q (t.symm i) + price t q i + price t q (t i)) ∧
    3 * (if b (t.symm i) then price t q (t.symm i) else 0) ≤
      2 * q (t.symm (t.symm i)) + 2 * q (t.symm i) - q i +
        3 * (if b i && b (t i) then price t q (t (t i)) else 0) := by
  have ok := actual (table (b (t.symm (t.symm (t.symm (t.symm (t.symm (t.symm i)))))))
    (b (t.symm (t.symm (t.symm (t.symm (t.symm i)))))) (b (t.symm (t.symm (t.symm (t.symm i)))))
    (b (t.symm (t.symm (t.symm i)))) (b (t.symm (t.symm i))) (b (t.symm i)) (b i)
    (b (t i)) (b (t (t i))) (b (t (t (t i)))) (b (t (t (t (t i)))))
    (b (t (t (t (t (t i)))))) (b (t (t (t (t (t (t i)))))))
    (b (t (t (t (t (t (t (t i)))))))) (b (t (t (t (t (t (t (t (t i))))))))))
  intro q
  simpa only [q,price,read,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using ok

/-- A single rule for every permutation and every assignment of bits.
The constant assignment with all optional arcs uses uniform prices. -/
theorem rates [Nonempty V] (t : Equiv.Perm V) (b : V → Bool) :
    ∃ q, Rates t b q := by
  by_cases h : ∀ i, b i = true
  · refine ⟨fun _ => 1,fun i => ?_,⟨Classical.arbitrary V,?_⟩,fun i => ?_⟩ <;>
      norm_num [price,h]
  refine ⟨read t b,fun i => (at_vertex t b i).1,?_,fun i => (at_vertex t b i).2.2⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have no : b (t (t.symm j)) = false := by simpa using hj
  have hit := (at_vertex t b (t.symm j)).2.1 no
  by_contra! fail
  exact hit.not_ge (add_nonpos (add_nonpos (fail _) (fail _)) (fail _))

end Window

end
end LeanCH.DirectCapstone.SquareLift
