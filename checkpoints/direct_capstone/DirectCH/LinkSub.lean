import checkpoints.direct_capstone.DirectCH.MixDual

/-! # Lifting every layer along a substitution -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open ArcCore

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {B : I → I → Prop} [DecidableRel B] {D : V → V → Prop} [DecidableRel D]
  {c : V → I} {s : V → ℝ} {k : ℕ}

def incoming (D : V → V → Prop) [DecidableRel D] (c : V → I) (x u : V) : ℝ :=
  if c u = c x ∧ D u x then 1 else 0

/-- Each fiber has its own probability law giving the sharp internal column bound. -/
structure Sub (B : I → I → Prop) (D : V → V → Prop) [DecidableRel D]
    (c : V → I) (s : V → ℝ) : Prop where
  free : IsQFree D 3
  base : IsQFree B 3
  between : ∀ u v, c u ≠ c v → (D u v ↔ B (c u) (c v))
  nn : ∀ u, 0 ≤ s u
  unit : ∀ i, Fiber.mass c s i = 1
  cap : ∀ x, s x + 3 * (∑ u, s u * incoming D c x u) ≤ 1

def spread (c : V → I) (s : V → ℝ) (μ : I → I → ℝ) (u v : V) :=
  s u * s v * μ (c u) (c v)

namespace Sub

omit [DecidableEq V] [DecidableRel B] in
lemma average (S : Sub B D c s) (g : I → ℝ) :
    (∑ u, s u * g (c u)) = ∑ i, g i := by
  have t : ∑ i, g i = ∑ i, Fiber.mass c s i * g i := by simp [S.unit]
  rw [t]
  simp only [Fiber.mass,sum_mul,sum_filter]
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_congr rfl fun u _ => by simp

omit [DecidableEq V] [DecidableRel B] in
lemma row (S : Sub B D c s) (μ : I → I → ℝ) (u : V) :
    ∑ v, spread c s μ u v = s u * ∑ j, μ (c u) j := by
  simp only [spread, mul_assoc, ← mul_sum]
  rw [S.average (μ (c u))]

omit [DecidableEq V] [DecidableRel B] in
lemma col (S : Sub B D c s) (μ : I → I → ℝ) (v : V) :
    ∑ u, spread c s μ u v = s v * ∑ i, μ i (c v) := by
  simp only [spread,mul_comm (s _) (s v),mul_assoc,← mul_sum]
  rw [S.average (fun i => μ i (c v))]

omit [Fintype I] [DecidableEq V] [DecidableRel B] in
lemma edge (S : Sub B D c s) {u v : V} (h : B (c u) (c v)) : D u v :=
  (S.between u v (fun eq => isQFree_irrefl (by decide) S.base _ (eq ▸ h))).mpr h

def lift (S : Sub B D c s) (L : Links B k) : Links D k where
  p t u := s u * L.p t (c u)
  f t := spread c s (L.f t)
  pos := by rw [S.average (L.p k)]; exact L.pos
  nn t ht u v := mul_nonneg (mul_nonneg (S.nn u) (S.nn v)) (L.nn t ht _ _)
  along t ht u v off := by
    rw [spread,L.along t ht _ _ (fun h => off (S.edge h)),mul_zero]
  source t ht u := by rw [S.row,L.source t ht]
  target t ht v := by rw [S.col,L.target t ht]

omit [DecidableEq V] [DecidableRel B] in
theorem arc (S : Sub B D c s) (L : Links B k) :
    (S.lift L).arc = spread c s L.arc := by
  funext u v
  simp [Links.arc,lift,spread,mul_sum]

end Sub

end
end LeanCH.DirectCapstone.SquareLift
