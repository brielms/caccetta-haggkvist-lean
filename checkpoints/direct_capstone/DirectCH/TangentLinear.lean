import checkpoints.direct_capstone.DirectCH.TangentActions

/-! # A graph-only system of linear tests for the three-cycle bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

open TiedNeighborhoods

/-- A common null line, or a two-sided improvement. All witnesses are
signed. No positivity condition is imposed on the multipliers. -/
def Pass (D : V → V → Prop) [DecidableRel D] : Prop :=
  (∃ z : V → ℝ, z ≠ 0 ∧ game D 0 *ᵥ z = 0 ∧ game D 1 *ᵥ z = 0) ∨ Repair D

theorem Pair.no_pass (P : Pair D s x y) : ¬Pass D := by
  rintro (⟨z, nz, a, b⟩ | h)
  · rw [game, zero_smul, sub_zero] at a
    rw [game, one_smul, Matrix.sub_mulVec, a, zero_sub, neg_eq_zero] at b
    have k : game D s *ᵥ z = 0 := by
      rw [game, Matrix.sub_mulVec, Matrix.smul_mulVec, a, b, smul_zero, sub_zero]
    have u := P.unique z k
    have v := P.back z (common_of_balanced k b s)
    have ne : (∑ i, z i) ≠ 0 := by
      intro eq
      exact nz (u.trans (by rw [eq, zero_smul]))
    exact P.ne (smul_right_injective _ ne (u.symm.trans v))
  exact P.no_repair h

/-- Every signed simultaneous price embeds in the matrix test.
Only one column of the right multiplier is needed. -/
theorem pass_of_signed {z : V → ℝ} (nz : z ≠ 0)
    (h : ∀ i, (game D 0 *ᵥ z) i ≤ 0) (f : ∀ i, (game D 1 *ᵥ z) i ≤ 0) : Pass D := by
  classical
  by_cases both : game D 0 *ᵥ z = 0 ∧ game D 1 *ᵥ z = 0
  · exact .inl ⟨z, nz, both⟩
  obtain ⟨k, _⟩ : ∃ k, z k ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let B : Matrix V V ℝ := Matrix.of fun i j => if j = k then z i else 0
  have entry (r : ℝ) (i j : V) :
      action 0 B (game D r) i j = if j = k then (game D r *ᵥ z) i else 0 := by
    rw [action, Matrix.zero_mul, zero_add, Matrix.mul_apply]
    by_cases e : j = k <;> simp [B, e, Matrix.mulVec, dotProduct]
  refine .inr ⟨0, B, fun i j => ?_, .inr ⟨fun i j => ?_, ?_⟩⟩
  · rw [entry]; split
    · exact h i
    exact le_rfl
  · rw [entry]; split
    · exact f i
    exact le_rfl
  · by_contra! no
    exact both ⟨funext fun i => by simpa [entry] using Matrix.ext_iff.mpr no.1 i k,
      funext fun i => by simpa [entry] using Matrix.ext_iff.mpr no.2 i k⟩

theorem pass_of_joint (J : Joint D) : Pass D := by
  obtain ⟨z, _, one, h, f⟩ := J
  exact pass_of_signed (z := z) (by intro e; simp [e] at one) h f

/-- A symmetric second image suffices regardless of its signs. -/
theorem pass_of_symmetric (C B : Matrix V V ℝ)
    (h : ∀ i j, action C B (game D 0) i j ≤ 0)
    (ne : action C B (game D 0) ≠ 0)
    (sym : (action C B (game D 1)).IsSymm) : Pass D := by
  refine .inr ⟨C, B, h, .inl ⟨ne, fun i j => ?_⟩⟩
  have e := Matrix.ext_iff.mpr sym.eq j i
  rw [Matrix.transpose_apply] at e
  rw [e, sub_self, mul_zero, add_zero]
  exact h j i

def LinearTest (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G],
      IsQFree G 3 → ShortReturnComplete G 3 → StronglyConnected G → Prime G →
      Pass G ∨ Pass (revAdj G)

theorem Pair.reverse_pair (P : Pair D s x y) : Pair (revAdj D) s y x := by
  refine ⟨isQFree_revAdj P.free, ?_, P.lower, P.upper, P.yp, P.xp, P.ym, P.xm,
    null_rev P.left, ?_, P.ne.symm, P.back, ?_⟩
  · intro i j
    rcases P.complete j i with edge | ⟨k, small, path⟩
    · exact .inl edge
    right
    refine ⟨k, small, ?_⟩
    interval_cases k
    · exact Eq.symm (show j = i from path)
    · obtain ⟨a, e, rfl⟩ := path
      exact ⟨j, e, rfl⟩
    · obtain ⟨a, e, b, f, rfl⟩ := path
      exact ⟨a, f, j, e, rfl⟩
  · rw [Skew.reverse, Matrix.vecMul_transpose, P.right]
  · intro z law
    apply P.unique
    rwa [Skew.reverse, Skew.reverse, Matrix.transpose_transpose] at law

theorem LinearTest.restrict {n : ℕ} (test : LinearTest n) : Through n := by
  intro U _ _ _ le G _ t u v C
  exact ((test U le G C.free C.complete C.strong C.prime).elim
    C.no_pass C.reverse_pair.no_pass).elim

end
end LeanCH.DirectCapstone.Tangent

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_linear_test {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : Tangent.LinearTest n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_tangent hn hr hloop hmin hnr test.restrict

end LeanCH.DirectCapstone
