import checkpoints.direct_capstone.DirectCH.SkewContact

/-! # A signed arc test at a singular parameter suffices for CH at three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Skew
open Finset UnitLoads
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {x : V → ℝ}

variable {y : V → ℝ}

omit [DecidableEq V] in
theorem signed_arcs (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) :
    y ⬝ᵥ (turn D *ᵥ x) = (∑ i, y i * outLoad D x i) - ∑ i, x i * outLoad D y i := by
  rw [turn, Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_transpose_mulVec]
  change (∑ i, y i * matVec (adjMat D) x i) - (∑ i, x i * matVec (adjMat D) y i) = _
  simp only [matVec_adjMat_eq_outN, outLoad]

theorem null_sign (ht : t ≤ 1) (a : game D t *ᵥ x = 0) (b : y ᵥ* game D t = 0)
    (h : 0 ≤ energy D (y - x)) :
    (∑ i, x i * outLoad D y i) ≤ ∑ i, y i * outLoad D x i := by
  have eq : (3 - 2 * t) * (y ⬝ᵥ (turn D *ᵥ x)) = energy D (y - x) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, ← skew_part,
      Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_transpose_mulVec, a, dotProduct_zero,
      ← invariant D t, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, a, Matrix.dotProduct_mulVec y, b, zero_dotProduct,
      dotProduct_zero, dotProduct_zero]
    ring
  rw [signed_arcs] at eq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.trans_eq eq.symm) (by linarith only [ht]))

/-- This test only looks for exact null vectors of the matrix pencil.
There is no positivity assumption on the inverse in this definition. -/
def Crossing (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ (s : ℝ) (u v : V → ℝ), 0 < s ∧ s ≤ 1 ∧
    (∃ r ∈ Set.Ico (0 : ℝ) s, IsUnit (game D r)) ∧
    (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ (∑ i, u i) = 1 ∧ (∑ i, v i) = 1 ∧
    game D s *ᵥ u = 0 ∧ v ᵥ* game D s = 0 ∧ u ≠ v ∧
    (s = 1 → (∃ i, u i = 0) ∧ ∃ j, v j = 0) ∧
    (∑ i, u i * outLoad D v i) ≤ ∑ i, v i * outLoad D u i

theorem First.crossing [Nonempty V] (F : First D) (seed : Live D t) : Crossing D := by
  obtain ⟨s, u, v, lt, pair, a, b, ne⟩ := F.singular seed
  refine ⟨s, u, v, seed.1.1.trans_lt lt, pair.interval.2, ⟨t, ⟨seed.1.1, lt⟩, F.unit seed⟩,
    pair.un, pair.vn, pair.um, pair.vm, a, b, ne, ?_, null_sign pair.interval.2 a b pair.diff⟩
  rintro rfl
  exact F.endpoint seed pair.un pair.vn a b

/-- A graph-dependent finite upper bound is enough. It only has to
hold on completed graphs admitting a crossing. -/
def Bounded (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ u v : V → ℝ,
    (∀ i, 0 < u i) → (∀ i, 0 < v i) → game D s *ᵥ u = 1 → v ᵥ* game D s = 1 →
      energy D (v - u) ≤ c * ∑ i, u i

theorem First.not_bounded [Nonempty V] (F : First D) (seed : Live D t) : ¬Bounded D := by
  rintro ⟨c, hc, cap⟩
  obtain ⟨s, u, v, ts, lt, pu, pv, a, b, big, _⟩ := F.unbounded seed c hc
  exact big.not_ge (cap s ⟨seed.1.1.trans ts, lt⟩ u v pu pv a b)

/-- The open graph-only test. Ruling out all the crossings suffices
as a stronger alternative. -/
def Through (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G], IsQFree G 3 → ShortReturnComplete G 3 →
      Crossing G → Bounded G

theorem Through.excludes {n : ℕ} (test : Through n) : ¬ShiftFailure 3 n := by
  intro bad
  obtain ⟨U, _, _, _, le, G, _, F, sat, t, seed⟩ := first bad
  exact F.not_bounded seed (test U le G F.free sat (F.crossing seed))

end
end LeanCH.DirectCapstone.Skew

namespace LeanCH.DirectCapstone
open Finset

theorem literal_CH3_of_skew {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : Skew.Through n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  refine test.excludes ⟨hn, chAdj G n, inferInstance, free, fun _ => 1, fun _ => one_pos, ?_⟩
  intro i
  have lt : n < 1 + 3 * (outN (chAdj G n) i).card := by
    have h := ch_minOutdeg_to_finset_card hmin i
    omega
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast lt

end LeanCH.DirectCapstone
