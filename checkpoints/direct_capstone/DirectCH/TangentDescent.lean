import checkpoints.direct_capstone.DirectCH.TangentCurvature

/-! # Descending at a fixed parameter to a prime positive pair -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

open TiedNeighborhoods

/-- A terminal set would gain strictly from the deletion of every
outside vertex, since even an incoming arc has coefficient below one. -/
theorem Pair.strong (P : Pair D s x y) (F : Skew.First D) : StronglyConnected D := by
  classical
  intro i j
  by_contra miss
  let reach (k : V) := ∃ n, hasWalk D n i k
  let z (k) := if reach k then x k else 0
  have low (k) : z k ≤ x k := by unfold z; split; exact le_rfl; exact (P.xp k).le
  obtain ⟨k, nz, le⟩ := small_row F ⟨P.lower, P.upper.le⟩ (x := z)
    (fun k => by unfold z; split; exact (P.xp k).le; exact le_rfl)
    ⟨i, by rw [show z i = x i from ite_eq_left (show reach i from ⟨0, rfl⟩)]; exact P.xp i⟩
    ⟨j, ite_eq_right miss⟩
  have along : reach k := by by_contra no; simp [z, no] at nz
  have out : (∑ a ∈ outN D k, z a) = ∑ a ∈ outN D k, x a := by
    refine sum_congr rfl fun a ha => ite_eq_left ?_
    obtain ⟨b, path⟩ := along
    exact ⟨b + 1, hasWalk_append path (show hasWalk D 1 k a from ⟨a, mem_outN.mp ha, rfl⟩)⟩
  have lost := sum_le_sum_of_subset_of_nonneg (subset_univ (inN D k))
    (f := fun a => x a - z a) (fun a _ _ => sub_nonneg.mpr (low a))
  rw [sum_sub_distrib, sum_sub_distrib] at lost
  have lt : (∑ a, z a) < ∑ a, x a := by
    refine sum_lt_sum (fun a _ => low a) ⟨j, mem_univ _, ?_⟩
    rw [show z j = 0 from ite_eq_right miss]
    exact P.xp j
  rw [Skew.load, out, show z k = x k from ite_eq_left along] at le
  have row : (game D s *ᵥ x) k = 0 := congrFun P.right k
  rw [Skew.load] at row
  linarith only [le, row, mul_le_mul_of_nonneg_left lost P.lower,
    mul_pos (sub_pos.mpr P.upper) (sub_pos.mpr lt)]

/-- All the data needed at the final test. The second branch allows
a descent to a smaller graph at the same parameter. -/
structure Critical (D : V → V → Prop) [DecidableRel D] (s : ℝ) (x y : V → ℝ)
    : Prop extends Pair D s x y where
  prime : Prime D
  strong : StronglyConnected D
  first : Skew.First D
  child : 0 < s → RigidBelow s (Fintype.card V)
  origin : (Skew.Crossing D ∧ Obstruction D ∧ ¬Skew.Bounded D ∧ ∃ r, Live D r) ∨
    (0 < s ∧ y ⬝ᵥ (turn D *ᵥ x) = 0 ∧
      0 ≤ y ⬝ᵥ (turn D *ᵥ ((loads D s)⁻¹ *ᵥ (turn D *ᵥ x))))

theorem descend {n : ℕ} (lo : 0 < s) (hi : s < 1)
    (cold : ∀ k < n, ¬Skew.Failure k)
    (some : ∃ k < n, Occurs s k) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U),
      Fintype.card U < n ∧ ∃ (G : U → U → Prop) (_ : DecidableRel G) (u v : U → ℝ),
        Critical G s u v := by
  classical
  obtain ⟨k, kn, occ⟩ := some
  have ex : ∃ k, Occurs s k := ⟨k, occ⟩
  obtain ⟨U, _, _, _, size, G, _, hf, u, law⟩ := Nat.find_spec ex
  have sm := (size.trans_le (Nat.find_min' ex occ)).trans_lt kn
  have least (m) (lt : m < Fintype.card U) : ¬Occurs s m := Nat.find_min ex (lt.trans_eq size)
  have F : Skew.First G := ⟨hf, fun _ lt => cold _ (lt.trans sm)⟩
  have rig := rigid_below lo hi F.least least
  obtain ⟨v, P, dot⟩ := stationary_pair hf lo hi law (cold _ sm) least
  have block (r) : ¬Live G r := by
    rintro ⟨inside, z, pz, high⟩
    exact cold _ sm ⟨U, inferInstance, inferInstance, inferInstance, rfl, G, inferInstance,
      hf, r, inside, z, pz, high⟩
  exact ⟨U, inferInstance, inferInstance, inferInstance, sm, G, inferInstance, u, v, P,
    tangent_prime F law ⟨lo.le, hi.le⟩ rig, P.strong F, F, fun _ => rig,
    .inr ⟨lo, dot, P.curvature block dot⟩⟩

theorem extract [Nonempty V] {r : ℝ} (F : Skew.First D) (L : Live D r)
    (sat : ShortReturnComplete D 3) (W : Witness D s x y) :
    Critical D s x y ∨
      ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U),
        Fintype.card U < Fintype.card V ∧ ∃ (G : U → U → Prop) (_ : DecidableRel G) (u v : U → ℝ),
          Critical G s u v := by
  by_cases prior : 0 < s → ∀ m < Fintype.card V, ¬Occurs s m
  · have P := full_pair F L sat W prior
    exact .inl ⟨P, live_prime F L, P.strong F, F,
      fun h => rigid_below h W.high F.least (prior h),
      .inl ⟨F.crossing L, force F L, F.not_bounded L, r, L⟩⟩
  push Not at prior
  exact .inr (descend prior.1 W.high F.least prior.2)

end
end LeanCH.DirectCapstone.Tangent
