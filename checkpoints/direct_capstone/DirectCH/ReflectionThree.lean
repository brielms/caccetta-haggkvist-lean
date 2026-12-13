import checkpoints.direct_capstone.DirectCH.DeletionReflection
import checkpoints.direct_capstone.DirectCH.SkewThree

/-! # Opposite row losses at one uniform parameter and a test for CH at three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

open Skew

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {x y : V → ℝ}

theorem opposite (a : game D t *ᵥ x = 1) (b : y ᵥ* game D t = 1) :
    x ⬝ᵥ (game D t *ᵥ y) = (∑ i, x i) - energy D (y - x) := by
  rw [← invariant D t, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, a, Matrix.dotProduct_mulVec y, b, one_dotProduct, dotProduct_one,
    dotProduct_one, Skew.mass a b]
  ring

/-- Either orientation suffices and the choice can depend on t. -/
def Reflected (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1,
    Reflects (game D t) c ∨ Reflects (game D t)ᵀ c

theorem Reflected.bounded (R : Reflected D) : Bounded D := by
  obtain ⟨c, hc, test⟩ := R
  refine ⟨1 + c, by linarith, ?_⟩
  intro s hs u v pu pv a b
  have bound : -c * (∑ i, u i) ≤ u ⬝ᵥ (game D s *ᵥ v) := by
    rcases test s hs with P | P
    · exact P.lower (fun i => (pv i).le) b (by simp [a])
    have h := P.lower (x := v) (y := u) (fun i => (pu i).le)
      (by rw [Matrix.vecMul_transpose, a]) (by simp [Matrix.mulVec_transpose, b])
    rwa [Matrix.dotProduct_transpose_mulVec, Skew.mass a b] at h
  rw [opposite a b] at bound
  linarith only [bound]

/-- At a first live graph the losses occur simultaneously for one
parameter and one pair of equalizers. Each selected index obstructs
every price, even if it is allowed to be signed. -/
theorem simultaneous_loss [Nonempty V] (F : First D) (seed : Live D t)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ (s : ℝ) (u v : V → ℝ) (i j : V), t ≤ s ∧ s < 1 ∧
      (∀ k, 0 < u k) ∧ (∀ k, 0 < v k) ∧
      game D s *ᵥ u = 1 ∧ v ᵥ* game D s = 1 ∧
      (∀ p, Away (game D s) i p → p ⬝ᵥ (game D s *ᵥ v) < -c) ∧
      (∀ q, Away (game D s)ᵀ j q → q ⬝ᵥ ((game D s)ᵀ *ᵥ u) < -c) := by
  obtain ⟨s, u, v, ts, lt, pu, pv, a, b, high, _⟩ :=
    F.unbounded seed (1 + c) (by linarith)
  have loss : u ⬝ᵥ (game D s *ᵥ v) < -c * (∑ i, u i) := by
    rw [opposite a b]
    linarith only [high]
  obtain ⟨i, hi⟩ := forced_row (fun k => (pv k).le) b (by simp [a]) loss
  obtain ⟨j, hj⟩ := forced_row (M := (game D s)ᵀ) (x := v) (y := u) (b := c)
    (fun k => (pu k).le) (by rw [Matrix.vecMul_transpose, a])
    (by simp [Matrix.mulVec_transpose, b])
    (by rwa [Matrix.dotProduct_transpose_mulVec, Skew.mass a b])
  exact ⟨s, u, v, i, j, ts, lt, pu, pv, a, b, hi, hj⟩

def ReflectionThrough (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G], First G → ShortReturnComplete G 3 →
      Crossing G → Reflected G

theorem ReflectionThrough.excludes {n : ℕ} (test : ReflectionThrough n) :
    ¬ShiftFailure 3 n := by
  intro bad
  obtain ⟨U, _, _, _, le, G, _, F, sat, t, seed⟩ := Skew.first bad
  exact F.not_bounded seed (test U le G F sat (F.crossing seed)).bounded

end
end LeanCH.DirectCapstone.DeletionFrame

namespace LeanCH.DirectCapstone
open DeletionFrame

theorem literal_CH3_of_deletion_reflection {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : ReflectionThrough n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_path_payment hn hr hloop hmin hnr
  intro m hm le D _ F _
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have below : ReflectionThrough m := fun U _ _ _ small => test U (small.trans le)
  obtain ⟨w, pos, strict⟩ := F.strict
  exact (below.excludes (by simpa using UnitLoads.shiftFailure F.free w pos strict)).elim

end LeanCH.DirectCapstone
