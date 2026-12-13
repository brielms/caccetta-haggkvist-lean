import checkpoints.direct_capstone.DirectCH.RectangleBalls

/-! # The weighted positive ball law on completed graphs is equivalent to literal CH -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Rectify
open Finset UnitLoads
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {q n : ℕ}

omit [DecidableEq V] [DecidableRel D] in
lemma outside (hf : IsQFree D q) (i : V) : i ∉ outBall D q i := by
  classical
  intro h
  obtain ⟨k, lo, hi, path⟩ := (mem_filter.mp h).2
  exact hf k lo hi i path

/-- No cold predecessors need to be charged. Every vertex missing
the target within q steps receives an arc from each of its parents. -/
theorem weighted (P : Pack (revAdj D) q) (hf : IsQFree D q)
    (sat : ShortReturnComplete D q) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    ∃ v, (q : ℝ) * (∑ i ∈ outN D v, w i) ≤ ∑ i ∈ outBall D q v, w i := by
  classical
  by_contra! bad
  let S (i) := univ.filter fun v => i ∉ outBall D q v
  have ne (i) : (S i).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, outside hf i⟩⟩
  have edge (i) (a) (ha : a ∈ S i) (b) (hb : b ∈ inN D i) : revAdj D a b := by
    rcases sat a b with e | ⟨k, lt, walk⟩
    · exact e
    exact ((mem_filter.mp ha).2 (mem_filter.mpr ⟨mem_univ _, k + 1, by omega, by omega,
      hasWalk_append walk (show hasWalk D 1 b i from ⟨i, mem_inN.mp hb, rfl⟩)⟩)).elim
  apply P.blocks S _ ne edge w nn
  intro v
  have eq : ∑ i, w i * gain q (S i) (inN D i) v =
      ∑ i, gain q (outBall D q v)ᶜ (outN D v) i * w i := by
    refine sum_congr rfl fun i _ => ?_
    simp [gain, S, mem_inN, mem_outN, mul_comm]
  rw [eq, total_gain, sub_pos, ← sum_add_sum_compl (outBall D q v) w]
  linarith only [bad v]

/-- This tests the actual positive ball on completed graphs only. -/
def BallTest (q n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U < n →
    ∀ (G : U → U → Prop) [DecidableRel G], IsQFree G q → ShortReturnComplete G q →
      ∀ w : U → ℝ, (∀ j, 0 ≤ w j) →
        ∃ i, (q : ℝ) * (∑ j ∈ outN G i, w j) ≤ ∑ j ∈ outBall G q i, w j

theorem balls_iff (q n : ℕ) : BallTest q n ↔ Below q n := by
  constructor
  · intro test
    classical
    apply (below_iff _ _).mpr
    rintro m lt ⟨pos, G, _, free, w, wp, high⟩
    let _ : Nonempty (Fin m) := ⟨⟨0, pos⟩⟩
    obtain ⟨E, sub, hf, sat⟩ := exists_shortReturnComplete G free
    obtain ⟨i, bound⟩ := test (Fin m) (by simpa using lt) E hf sat w (fun i => (wp i).le)
    have incl : outN G i ⊆ outN E i :=
      fun j hj => mem_outN.mpr (sub _ _ (mem_outN.mp hj))
    have a := sum_le_sum_of_subset_of_nonneg incl (fun j _ _ => (wp j).le)
    have b := sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (outBall E q i)))
      (fun j _ _ => (wp j).le)
    rw [sum_insert (outside hf i)] at b
    exact (high i).not_ge ((add_le_add_right
      ((mul_le_mul_of_nonneg_left a (Nat.cast_nonneg q)).trans bound) _).trans b)
  intro low U _ _ _ lt G _ hf sat
  exact weighted (low U lt (revAdj G) (isQFree_revAdj hf)) hf sat

theorem all_iff : CH.CaccettaHaggkvistConjecture ↔ ∀ q ≥ 3, ∀ n, Below q n := by
  constructor
  · intro ch q _ n
    apply (below_iff q n).mpr
    rintro m _ ⟨pos, G, _, hf, w, wp, bad⟩
    let _ : Nonempty (Fin m) := ⟨⟨0, pos⟩⟩
    have prior : Prior (q + 1) 0 := fun _ _ _ fail => fail.not_CH ch
    obtain ⟨i, le⟩ := prior.outward (by omega : q < q + 1) hf w wp
    exact (bad i).not_ge le
  intro h
  by_contra bad
  obtain ⟨q, m, hm, G, _, F, _⟩ := shiftFirst_of_not_CH bad
  obtain ⟨x, px, rows⟩ := F.strict
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (below_iff _ _).mp (h q F.hq (m+1)) m (by omega)
    (by simpa using shiftFailure F.free x px rows)

end
end LeanCH.DirectCapstone.Rectify

namespace LeanCH.DirectCapstone

theorem literal_CH_iff_rectangles :
    CH.CaccettaHaggkvistConjecture ↔ ∀ q ≥ 3, ∀ n, Rectify.Below q n :=
  Rectify.all_iff

theorem literal_CH_iff_completed_balls :
    CH.CaccettaHaggkvistConjecture ↔ ∀ q ≥ 3, ∀ n, Rectify.BallTest q n := by
  simp only [Rectify.balls_iff, literal_CH_iff_rectangles]

end LeanCH.DirectCapstone
