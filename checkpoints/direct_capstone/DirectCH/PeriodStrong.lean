import checkpoints.direct_capstone.DirectCH.PeriodTarget
import checkpoints.direct_capstone.DirectCH.Q3ClosureCore

/-! # Strong connectivity and uniqueness of the stationary law -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PeriodFour
open Finset
open scoped Classical
noncomputable section

open ResidualFlow

variable {t : ℕ}

open Q3ClosureCore

private def steps (x y : Vertex t) :=
  if x.1.val < y.1.val then y.1.val - x.1.val else 12 * t + 4 - x.1.val + y.1.val

private lemma path (x y : Vertex t) : hasWalk (graph t) (steps x y) x y := by
  suffices ∀ n, ∀ a : Vertex t, steps a y = n → hasWalk (graph t) n a y from
    this _ x rfl
  intro n
  induction n with
  | zero =>
    intro a e
    unfold steps at e
    split_ifs at e <;> omega
  | succ n ih =>
    intro a e
    by_cases z : n = 0
    · subst n
      refine ⟨y,?_,rfl⟩
      unfold steps at e
      have ne : a.1 ≠ y.1 := by
        intro eq
        have v := congrArg Fin.val eq
        split_ifs at e <;> omega
      rw [graph,band,ite_eq_right ne]
      unfold dist
      split_ifs at e ⊢ <;> omega
    let b : Slot t := ⟨if a.1.val+1 < 12 * t + 4 then a.1.val+1 else 0, by split <;> omega⟩
    let v : Vertex t := ⟨b,⟨0,lt_of_le_of_lt (Nat.zero_le _) (widths _)⟩⟩
    have nb : a.1 ≠ b := by
      intro h
      have l := congrArg Fin.val h
      dsimp [b] at l
      split_ifs at l <;> omega
    refine ⟨v,?_,ih v ?_⟩
    · rw [graph,band,ite_eq_right nb]
      dsimp [dist, v, b]
      split_ifs <;> omega
    dsimp [steps, v, b] at e ⊢
    split_ifs at e ⊢ <;> omega

theorem strong (t : ℕ) : IsStronglyConnected (graph t) :=
  fun x y => ⟨_,path x y⟩

section
variable {V : Type*} [Fintype V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} {p q : V → ℝ}

private lemma average (hr : 0 < r) (reg : IsOutRegular D r) (sc : IsStronglyConnected D)
    (P : IsStationary D r p) (Q : IsStationary D r q) (f : V → ℝ) :
    (∑ i, p i * f i) = ∑ i, q i * f i := by
  let m := ∑ i, q i * f i
  have hz : (∑ i, q i * (f i - m)) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,Q.2.1,one_mul]
    exact sub_self _
  obtain ⟨g,_,_,poisson⟩ := exists_exact_poisson_potential hr reg sc Q hz
  have flip : (∑ i, p i * ∑ j ∈ outN D i, g j) = (r : ℝ) * ∑ i, p i * g i := by
    have h : (∑ i, p i * ∑ j ∈ outN D i, g j) =
        ∑ j, (∑ i ∈ inN D j, p i) * g j := by
      simp only [outN,inN,sum_filter,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      split <;> simp
    rw [h,mul_sum]
    exact sum_congr rfl fun j _ => by rw [P.2.2 j]; ring
  have zero : (∑ i, p i * (f i - m)) = 0 := by
    simp_rw [← poisson,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div]
    rw [flip,mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne'),sub_self]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,P.2.1,one_mul] at zero
  exact sub_eq_zero.mp zero

theorem unique (hr : 0 < r) (reg : IsOutRegular D r) (sc : IsStronglyConnected D)
    (P : IsStationary D r p) (Q : IsStationary D r q) : p = q := by
  classical
  funext j
  simpa [mul_ite] using average hr reg sc P Q (fun i => if j = i then 1 else 0)
end

theorem stationary_fails (ht : 2 ≤ t) (p : Vertex t → ℝ)
    (P : IsStationary (graph t) (28 * t + 8) p) : ¬TargetC (graph t) (28 * t + 8) p := by
  let _ : Nonempty (Vertex t) := Fintype.card_pos_iff.mp (by rw [order]; omega)
  rw [unique (by omega) (regular t) (strong t) P (stationary t)]
  exact not_target ht

end
end LeanCH.DirectCapstone.PeriodFour
