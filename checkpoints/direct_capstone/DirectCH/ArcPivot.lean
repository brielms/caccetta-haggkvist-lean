import checkpoints.direct_capstone.DirectCH.ArcSlack

/-! # Reducing the arc test to a descent from a positive independent subsystem -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace ArcCore
open CH3Capstone Table
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

theorem neutral_pays (n : Neutral (charges D)) (w : V → ℝ) :
    Psi2ArcWeighted D w := by
  intro _
  obtain ⟨p,nn,one,off,_⟩ := n.vector
  by_contra! bad
  have pos (e : Edge D) : 0 < eval (charges D) w e := by
    change 0 < ∑ x, coef D e.val.1 e.val.2 x * w x
    rw [score]
    exact bad _ _ e.property
  have some : ∃ e, 0 < p e := by
    by_contra! low
    have h := sum_nonpos (s := univ) fun e _ => low e
    linarith only [h,one]
  obtain ⟨e,pe⟩ := some
  have hi : 0 < ∑ a, p a * eval (charges D) w a :=
    sum_pos' (fun a _ => mul_nonneg (nn a) (pos a).le)
      ⟨e,mem_univ _,mul_pos pe (pos e)⟩
  rw [exchange] at hi
  simp [off] at hi

/-- The selected arcs alone have to supply a common-successor witness for every column. -/
theorem active_cover {S : Finset (Edge D)} {r : Edge D → ℝ} {z : V → ℝ}
    (b : Basis (charges D) S r z) (pz : ∀ x, 0 < z x) (x : V) :
    ∃ e ∈ S, D e.val.1 x ∧ D e.val.2 x := by
  by_contra! none
  apply (pz x).not_ge
  rw [← b.mix]
  refine sum_nonpos fun e he => mul_nonpos_of_nonneg_of_nonpos (b.pos e he).le ?_
  have miss : ¬(D e.val.1 x ∧ D e.val.2 x) := fun h => none e he h.1 h.2
  simp only [charges,coef,miss, ↓reduceIte]
  split <;> norm_num

/-- Only scores on S are given. A strictly cheaper arc necessarily lies outside S. -/
def PivotTest : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D],
    IsQFree D 3 → Nonempty (Edge D) → Covered D → Full D →
    ∀ (S : Finset (Edge D)) (r : Edge D → ℝ) (z : V → ℝ),
      S.card ≤ Fintype.card V → LinearIndependent ℝ (fun i : S => charges D i) →
      (∀ x, ∃ e ∈ S, D e.val.1 x ∧ D e.val.2 x) →
      (∀ i ∈ S, 0 < r i) → (∀ x, ∑ i ∈ S, r i * charges D i x = z x) →
      (∀ x, 0 < z x) → (∀ i ∈ S, eval (charges D) z i = 1) →
      ∃ e, eval (charges D) z e < 1

theorem PivotTest.test (test : PivotTest) : Test := by
  intro V _ _ D _ free live covered full w _
  obtain ⟨R,fr⟩ := full
  let _ : Nonempty (Edge D) := live
  rcases alternative fr with n | ⟨S,r,z,b,pos⟩
  · exact neutral_pays n w
  obtain ⟨e,lt⟩ := test V D free live covered ⟨R,fr⟩ S r z b.size b.ind
    (active_cover b pos) b.pos b.mix pos b.tight
  exact False.elim (lt.not_ge (b.high e))

end ArcCore

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_arc_pivot (test : SquareLift.ArcCore.PivotTest) :
    CaccettaHaggkvistFixedQ 3 :=
  literal_CH3_of_arc_frame test.test

end LeanCH.DirectCapstone
