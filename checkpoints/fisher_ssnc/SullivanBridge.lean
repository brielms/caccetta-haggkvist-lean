import LeanCH.BR.BRWeightedSmallRow
import LeanCH.BR.BRWeightedTightCut

/-! The weighted Sullivan row implies the repository's SmallRow on every q-free
host. The shell is the union of exact outgoing layers 2 through q-1. -/
namespace LeanCH.Fisher
open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.BR45 LeanCH.BR.WeightedSD

/-- The all-q pointwise law. At q = 3 the shell is exactly the second neighborhood. -/
def WeightedSullivan (q : ℕ) (D : CH.Digraph) (V : Finset ℕ) : Prop :=
  ∀ w : ℕ → ℚ, (∀ v ∈ V, 0 ≤ w v) → V.Nonempty → ∃ u ∈ V,
    ((q : ℚ) - 1) * mass (outN D V u) w ≤
      mass (ball D V u (q - 1) \ ball D V u 1) w + mass (inN D V u) w

theorem smallRow_of_weighted_sullivan {q : ℕ} (hq : 2 ≤ q) {D : CH.Digraph} {V : Finset ℕ}
    (hf : QFree D V q) (hs : WeightedSullivan q D V) : SmallRow q D V := by
  intro w hw hV
  obtain ⟨u, hu, h⟩ := hs w hw hV
  refine ⟨u, hu, ?_⟩
  have hball : ball D V u 1 = insert u (outN D V u) := by
    ext v
    rw [mem_ball_one hu, mem_insert]
  have hloop : u ∉ outN D V u := fun e => loopfree hf (by omega) hu (mem_outN.mp e).2
  have hone : mass (ball D V u 1) w = w u + mass (outN D V u) w := by
    rw [hball]
    exact sum_insert hloop
  let B := ball D V u (q - 1)
  have hn : ball D V u 1 ⊆ B := ball_mono_radius (by omega)
  have hsum : mass (B \ ball D V u 1) w + mass (ball D V u 1) w = mass B w :=
    sum_sdiff hn
  have hd : Disjoint B (inN D V u) := by
    apply disjoint_left.mpr
    intro v hv hi
    exact no_back_arc hf hu hv (by omega) (mem_inN.mp hi).2
  have hpack := mass_mono (Finset.union_subset (ball_subset (D := D) (W := V) (u := u)
    (k := q-1)) (Finset.filter_subset _ _) : B ∪ inN D V u ⊆ V) hw
  have he : mass (B ∪ inN D V u) w = mass B w + mass (inN D V u) w := sum_union hd
  rw [he] at hpack
  rw [row, outW_eq_mass]
  change ((q : ℚ) - 1) * mass (outN D V u) w ≤ mass (B \ ball D V u 1) w + _ at h
  linarith only [h, hone, hsum, hpack]

/-- Membership in the radius-two shell in adjacency language, including the intermediate
vertex's membership in the host. -/
theorem mem_second_shell {D : CH.Digraph} {V : Finset ℕ} {u z : ℕ} (hu : u ∈ V) :
    z ∈ ball D V u 2 \ ball D V u 1 ↔
      z ∈ V ∧ z ≠ u ∧ D u z ≠ true ∧ ∃ y ∈ V, D u y = true ∧ D y z = true := by
  constructor
  · intro hz
    obtain ⟨hb, hn⟩ := mem_sdiff.mp hz
    obtain ⟨hzV, k, hk, walk⟩ := mem_ball.mp hb
    have hk2 : k = 2 := by
      by_contra h
      exact hn (mem_ball.mpr ⟨hzV, k, by omega, walk⟩)
    subst k
    refine ⟨hzV, fun e => hn ((mem_ball_one hu).mpr (Or.inl e)),
      fun e => hn (ball_of_adj hzV e), ?_⟩
    cases walk with
    | step hy e tail =>
      cases tail with
      | step _ f tail =>
        cases tail
        exact ⟨_, hy, e, f⟩
  · rintro ⟨hz, hne, he, y, hy, e, f⟩
    refine mem_sdiff.mpr ⟨mem_ball.mpr ⟨hz, 2, le_rfl, .step hy e (.step hz f (.refl z))⟩, ?_⟩
    intro h
    exact ((mem_ball_one hu).mp h).elim hne (fun h' => he (mem_outN.mp h').2)

theorem smallRow_three_of_weighted_sullivan {D : CH.Digraph} {V : Finset ℕ}
    (hf : QFree D V 3)
    (hs : ∀ w : ℕ → ℚ, (∀ v ∈ V, 0 ≤ w v) → V.Nonempty → ∃ u ∈ V,
      2 * mass (outN D V u) w ≤
        mass (ball D V u 2 \ ball D V u 1) w + mass (inN D V u) w) :
    SmallRow 3 D V := by
  apply smallRow_of_weighted_sullivan (by decide) hf
  norm_num [WeightedSullivan] at ⊢
  exact hs

end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.smallRow_of_weighted_sullivan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.smallRow_of_weighted_sullivan

/-- info: 'LeanCH.Fisher.mem_second_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mem_second_shell

/-- info: 'LeanCH.Fisher.smallRow_three_of_weighted_sullivan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.smallRow_three_of_weighted_sullivan
