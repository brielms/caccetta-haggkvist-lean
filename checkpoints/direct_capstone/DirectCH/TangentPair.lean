import checkpoints.direct_capstone.DirectCH.TangentCompletion

/-! # Full support and one-dimensional null spaces at a fixed parameter -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

/-- Both null spaces are lines spanned by distinct positive
probabilities. Simplicity here concerns the kernel, not root multiplicity. -/
structure Pair (D : V → V → Prop) [DecidableRel D] (s : ℝ) (x y : V → ℝ) : Prop where
  free : IsQFree D 3
  complete : ShortReturnComplete D 3
  lower : 0 ≤ s
  upper : s < 1
  xp : ∀ i, 0 < x i
  yp : ∀ i, 0 < y i
  xm : ∑ i, x i = 1
  ym : ∑ i, y i = 1
  right : game D s *ᵥ x = 0
  left : y ᵥ* game D s = 0
  ne : x ≠ y
  unique : Simple D s x
  back : Simple (revAdj D) s y

omit [DecidableEq V] in
lemma rev_dot (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) :
    x ⬝ᵥ (turn (revAdj D) *ᵥ y) = y ⬝ᵥ (turn D *ᵥ x) := by
  rw [turn_rev, Matrix.neg_mulVec, dotProduct_neg, flip_turn, neg_neg]

theorem uneven_ne (U : Uneven D s x) (hi : s < 1) (left : y ᵥ* game D s = 0) : x ≠ y := by
  intro eq
  subst y
  have z : (3 - 2 * s) • (turn D *ᵥ x) = 0 := by
    rw [← Matrix.smul_mulVec, ← skew_part, Matrix.sub_mulVec, Matrix.mulVec_transpose,
      U.flat, left, sub_zero]
  exact U.different ((smul_eq_zero.mp z).resolve_left (by linarith only [hi]))

variable [Nonempty V]

/-- A smallest unbalanced positive law at an interior parameter,
on an order where no strict inequality is possible, yields a full
stationary pair on a completed graph. -/
theorem stationary_pair (hf : IsQFree D 3) (lo : 0 < s) (hi : s < 1)
    (U : Uneven D s x) (cold : ¬Skew.Failure (Fintype.card V))
    (least : ∀ m < Fintype.card V, ¬Occurs s m) :
    ∃ y, Pair D s x y ∧ y ⬝ᵥ (turn D *ᵥ x) = 0 := by
  obtain ⟨y, nn, one, ker, dot, sat⟩ := completion hf lo hi U cold
  have z := null_rev ker
  have p (i) : 0 < y i := by
    refine (nn i).lt_of_ne fun e => ?_
    have h := boundary_sign (isQFree_revAdj hf) lo hi least nn one z ⟨i, e.symm⟩ U.positive
    rw [rev_dot, dot] at h
    exact h.false
  exact ⟨y, ⟨hf, sat p, lo.le, hi, U.positive, p, U.one, one, U.flat, ker,
    uneven_ne U hi ker, simple_of_boundary U.positive U.one U.flat dot
      (fun _ n m k h => boundary_sign hf lo hi least n m k h p),
    simple_of_boundary p one z ((rev_dot D x y).trans dot)
      (fun _ n m k h => boundary_sign (isQFree_revAdj hf) lo hi least n m k h U.positive)⟩, dot⟩

omit [Nonempty V] in
/-- At a first strict graph an interior null vector with a zero
coordinate would already force an unbalanced law on a smaller graph.
At parameter zero we use the integer shift instead. -/
theorem full_pair {r : ℝ} (F : Skew.First D) (L : Live D r) (sat : ShortReturnComplete D 3)
    (W : Witness D s x y) (least : 0 < s → ∀ m < Fintype.card V, ¬Occurs s m) :
    Pair D s x y := by
  obtain ⟨xp, a⟩ := simple_of_live F L W.low W.high least W.un W.um W.right
  have G : Skew.First (revAdj D) := ⟨isQFree_revAdj F.free, F.least⟩
  obtain ⟨yp, b⟩ := simple_of_live G (F.back L) W.low W.high least W.vn W.vm (null_rev W.left)
  exact ⟨F.free, sat, W.low, W.high, xp, yp, W.um, W.vm, W.right, W.left, W.apart, a, b⟩

end
end LeanCH.DirectCapstone.Tangent
