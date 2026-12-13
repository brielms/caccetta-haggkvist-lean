import checkpoints.direct_capstone.DirectCH.TangentDescent

/-! # A single inverse symmetry test for the three-cycle bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

open TiedNeighborhoods

theorem Pair.no_joint (P : Pair D s x y) (lo : 0 < s) : ¬Joint D := by
  intro J
  obtain ⟨p, _, one, law⟩ := J.rigid lo P.upper P.yp P.left
  have a := P.unique p (law s)
  rw [one, one_smul] at a
  have h := law 0
  have k := law 1
  rw [game, zero_smul, sub_zero] at h
  rw [game, one_smul, Matrix.sub_mulVec, h, zero_sub, neg_eq_zero] at k
  have b := P.back p (common_of_balanced (law s) k s)
  rw [one, one_smul] at b
  exact P.ne (a.symm.trans b)

theorem Pair.no_reverse_joint (P : Pair D s x y) (lo : 0 < s) :
    ¬Joint (revAdj D) := by
  intro J
  have rev : x ᵥ* game (revAdj D) s = 0 := by
    rw [Skew.reverse, Matrix.vecMul_transpose, P.right]
  obtain ⟨p, _, one, law⟩ := J.rigid lo P.upper P.xp rev
  have b := P.back p (law s)
  rw [one, one_smul] at b
  have h := law 0
  have k := law 1
  rw [game, zero_smul, sub_zero] at h
  rw [game, one_smul, Matrix.sub_mulVec, h, zero_sub, neg_eq_zero] at k
  have a := P.unique p (common_of_balanced (law s) k s)
  rw [one, one_smul] at a
  exact P.ne (a.symm.trans b)

theorem Critical.excludes (C : Critical D s x y) :
    ¬Joint D ∧ ¬Joint (revAdj D) := by
  rcases C.origin with ⟨_, _, fail, _⟩ | ⟨pos, _⟩
  · exact ⟨fun h => fail h.bounded, fun h => fail (reverse_bounded h)⟩
  exact ⟨C.no_joint pos, C.no_reverse_joint pos⟩

/-- Every failure leads to a prime positive pair. The descending
case keeps exactly the parameter, even when the order decreases. -/
theorem necessary {n : ℕ} (bad : ShiftFailure 3 n) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U),
      Fintype.card U ≤ n ∧ ∃ (G : U → U → Prop) (_ : DecidableRel G) (s : ℝ) (u v : U → ℝ),
        Critical G s u v := by
  obtain ⟨U, _, _, _, le, G, _, F, sat, r, L⟩ := Skew.first bad
  obtain ⟨s, x, y, W, _⟩ := force F L
  rcases extract F L sat W with C | ⟨V, _, _, _, lt, B, _, p, q, C⟩
  · exact ⟨U, inferInstance, inferInstance, inferInstance, le, G, inferInstance, s, x, y, C⟩
  exact ⟨V, inferInstance, inferInstance, inferInstance, lt.le.trans le, B, inferInstance, s, p, q, C⟩

/-- A graph-only sufficient test. It concerns a single invertible
matrix with a specified total inverse mass and two positive marginals. -/
def InverseTest (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G],
      IsQFree G 3 → ShortReturnComplete G 3 → StronglyConnected G → Prime G →
      ∀ s ∈ Set.Ico (0 : ℝ) 1, IsUnit (loads G s) →
      let u := (loads G s)⁻¹ *ᵥ (1 : U → ℝ)
      let v := (1 : U → ℝ) ᵥ* (loads G s)⁻¹
      (∀ i, 0 < u i) → (∀ i, 0 < v i) → (∑ i, u i) = 1 → u = v

/-- The alternative target uses the extra minimum-order information
and asks only for a common price in one orientation. -/
def Through (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G] (s : ℝ) (u v : U → ℝ),
      Critical G s u v → Joint G ∨ Joint (revAdj G)

theorem InverseTest.restrict {n : ℕ} (test : InverseTest n) : Through n := by
  intro U _ _ _ le G _ t u v C
  have eq := test U le G C.free C.complete C.strong C.prime t
    ⟨C.lower, C.upper⟩ C.invertible
  dsimp only at eq
  rw [C.inverse_prices.1, C.inverse_prices.2] at eq
  exact (C.ne (eq C.xp C.yp C.xm)).elim

theorem Through.excludes {n : ℕ} (test : Through n) : ¬ShiftFailure 3 n := by
  intro bad
  obtain ⟨U, _, _, _, le, G, _, t, u, v, C⟩ := necessary bad
  exact (test U le G t u v C).elim C.excludes.1 C.excludes.2

end
end LeanCH.DirectCapstone.Tangent

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_tangent {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : Tangent.Through n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_path_payment hn hr hloop hmin hnr
  intro m hm le D _ F _
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have below : Tangent.Through m := fun U _ _ _ small => test U (small.trans le)
  obtain ⟨w, pos, strict⟩ := F.strict
  exact (below.excludes (by simpa using UnitLoads.shiftFailure F.free w pos strict)).elim

theorem literal_CH3_of_inverse_symmetry {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : Tangent.InverseTest n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_tangent hn hr hloop hmin hnr test.restrict

end LeanCH.DirectCapstone
