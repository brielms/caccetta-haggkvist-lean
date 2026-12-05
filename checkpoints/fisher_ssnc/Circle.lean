import checkpoints.fisher_ssnc.LocalHeads

namespace LeanCH.Fisher
open Finset Classical
noncomputable section

/-- Clockwise distance between coordinates in the unit interval. -/
def clockwise (a b : ℝ) : ℝ := if a ≤ b then b - a else 1 + b - a

/-- Digraph induced by clockwise arcs of length strictly below the radius. -/
def circleArc {I : Type*} (x : I → ℝ) (r : ℝ) (i j : I) : Prop :=
  0 < clockwise (x i) (x j) ∧ clockwise (x i) (x j) < r

/-- For radii at most half a turn the farthest successor is beaten by every
other successor. This includes every finite induced subgraph of S¹(1/3). -/
theorem law_circleArc {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ)
    (inj : Function.Injective x) (range : ∀ i, 0 ≤ x i ∧ x i < 1) {r c : ℝ}
    (radius : r ≤ 1 / 2) (hc : 0 ≤ c) : Law (circleArc x r) c := by
  classical
  have ori (i j : I) (e : circleArc x r i j) (f : circleArc x r j i) : False := by
    obtain ⟨h₁,h₂⟩ := e
    obtain ⟨h₃,h₄⟩ := f
    unfold clockwise at *
    split_ifs at * <;> linarith
  apply law_of_dominated_head ori _ hc
  intro u existsOut
  let O := univ.filter (circleArc x r u)
  obtain ⟨z,ez⟩ := existsOut
  have hn : O.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,ez⟩⟩
  obtain ⟨t,ht,greatest⟩ := exists_max_image O (fun i => clockwise (x u) (x i)) hn
  refine ⟨t,(mem_filter.mp ht).2,fun z hz ne => ?_⟩
  have le := greatest z (mem_filter.mpr ⟨mem_univ _,hz⟩)
  have diff : x z ≠ x t := fun eq => ne (inj eq)
  obtain ⟨hz₁,hz₂⟩ := hz
  obtain ⟨ht₁,ht₂⟩ := (mem_filter.mp ht).2
  obtain ⟨bz,ez⟩ := range z
  obtain ⟨bt,et⟩ := range t
  change 0 < clockwise (x z) (x t) ∧ clockwise (x z) (x t) < r
  unfold clockwise at *
  rcases lt_or_gt_of_ne diff with h | h <;> split_ifs at * <;> constructor <;> linarith

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.law_circleArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_circleArc
