import checkpoints.direct_capstone.DirectCH.ProductTest

/-! # A weighted quadratic bound on the cone of Seymour slacks -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowProduct
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {x : V → ℝ} {r : ℝ}

structure Domain (D : V → V → Prop) [DecidableRel D] (r : ℝ) (x : V → ℝ) : Prop where
  nn : ∀ j, 0 ≤ x j
  cone : ∀ j, 0 ≤ slack D r 1 x j
  gap : ∀ j, slack D r 1 x j = 0 ∨ r * (∑ k, x k) ≤ slack D r 1 x j

def Bound (D : V → V → Prop) [DecidableRel D] (r : ℝ) : Prop :=
  ∀ i : V, ∃ d : V → ℝ, 0 < d i ∧
    ∀ x, Domain D r x → 0 ≤ ∑ j, d j * term D r x j

/-- Only the multiplier at the prescribed coordinate needs a sign. -/
theorem Bound.excludes (B : Bound D r) (i : V) (x : V → ℝ) (W : Isolated D r i x) :
    False := by
  obtain ⟨d, pos, good⟩ := B i
  have h := good x ⟨fun j => (W.pos j).le, W.cone, W.gap⟩
  rw [sum_eq_single i (fun j _ ne => by rw [W.off j ne, mul_zero])
    (by simp)] at h
  exact (mul_neg_of_pos_of_neg pos W.neg).not_ge h

theorem test_of_bounds (h : ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ r < a ∧ Bound D r) :
    Test D := by
  intro a pa
  obtain ⟨s, ps, small, b⟩ := h a pa
  exact ⟨s, ps, small, b.excludes⟩

/-- Stack the vertex weights, the common level and the Seymour
slacks. The index none in the first summand records the level. -/
def liftVec (D : V → V → Prop) [DecidableRel D] (t : ℝ) (x : V → ℝ) :
    Option V ⊕ V → ℝ
  | .inl none => t
  | .inl (some j) => x j
  | .inr j => t - (game D 1 *ᵥ x) j

/-- A single finite semidefinite feasibility problem per vertex.
The last inequality says that the residual quadratic form in
(x,t) is positive semidefinite, with no restriction on its inputs. -/
def Certificate (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ i : V, ∃ (d g : V → ℝ) (W : Matrix (Option V ⊕ V) (Option V ⊕ V) ℝ),
    0 < d i ∧ (∀ j, 0 ≤ g j) ∧ (∀ a b, 0 ≤ W a b) ∧
    ∀ (x : V → ℝ) (t : ℝ),
      liftVec D t x ⬝ᵥ (W *ᵥ liftVec D t x) +
        (∑ j, g j * ((t - (game D 1 *ᵥ x) j) * (-(game D 1 *ᵥ x) j))) ≤
      ∑ j, d j * ((t - (game D 1 *ᵥ x) j) * (t - (game D 0 *ᵥ x) j))

theorem Certificate.bound (C : Certificate D) (hr : 0 ≤ r) : Bound D r := by
  intro i
  obtain ⟨d, g, W, di, ng, nw, psd⟩ := C i
  refine ⟨d, di, fun x dom => ?_⟩
  let t := r * ∑ k, x k
  have nn (a) : 0 ≤ liftVec D t x a := by
    rcases a with (_ | j) | j
    · exact mul_nonneg hr (sum_nonneg fun k _ => dom.nn k)
    · exact dom.nn j
    exact dom.cone j
  have pos : 0 ≤ liftVec D t x ⬝ᵥ (W *ᵥ liftVec D t x) :=
    sum_nonneg fun a _ => mul_nonneg (nn a)
      (sum_nonneg fun b _ => mul_nonneg (nw a b) (nn b))
  apply le_trans _ (psd x t)
  refine add_nonneg pos (sum_nonneg fun j _ => mul_nonneg (ng j) ?_)
  rcases dom.gap j with z | high
  · change 0 ≤ slack D r 1 x j * _
    rw [z, zero_mul]
  apply mul_nonneg (dom.cone j)
  unfold slack at high
  linarith only [high]

theorem Certificate.test (C : Certificate D) : Test D := by
  apply test_of_bounds
  intro a pa
  exact ⟨a / 2, by linarith, by linarith, C.bound (by linarith)⟩

end
end LeanCH.DirectCapstone.RowProduct
