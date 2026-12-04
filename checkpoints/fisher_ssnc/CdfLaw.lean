import checkpoints.fisher_ssnc.SeymourHomotopy

namespace LeanCH.Fisher.CdfFlags
open Finset Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Restrict the Seymour row to a nonempty set, and account for the two kinds of arcs leaving it. -/
private theorem outside_budget {A : V → V → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (G : Finset V) (hne : Gᶜ.Nonempty) {a b : ℝ}
    (ho : ∀ u ∈ Gᶜ, a ≤ weight w (A u))
    (hi : ∀ u ∈ Gᶜ, b ≤ weight w (fun j => A j u)) :
    2*a + b ≤ (∑ i, w i) + ∑ i ∈ G, w i := by
  classical
  let B := Gᶜ
  let : Nonempty B := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let R (x z : B) := A x z
  have o (x z : B) : R x z → ¬R z x := ori x z
  obtain ⟨u, h⟩ := mixed_row_of_law o (fun x z t => tri x z t) (weighted_seymour_from_project o)
    (fun i : B => w i) (fun i => hw i)
  change w u + (2+0)*_ + (1-0)*_ ≤ ∑ i : B, w i at h
  let part (S : Finset V) (Q : V → Prop) := ∑ i ∈ S, w i * bit (Q i)
  have inner (Q : V → Prop) :
      weight (fun i : B => w i) (fun i => Q i) = part B Q := by
    exact Finset.sum_attach B (fun i => w i * bit (Q i))
  change w u + (2+0)*weight (fun i : B => w i) (fun i => A u i) +
    (1-0)*weight (fun i : B => w i) (fun i => A i u) ≤ _ at h
  rw [inner (A u), inner (fun j => A j u), Finset.sum_coe_sort] at h
  have split (Q : V → Prop) : part G Q + part B Q = weight w Q := sum_add_sum_compl G _
  have totals : (∑ i ∈ G, w i) + ∑ i ∈ B, w i = ∑ i, w i := sum_add_sum_compl G w
  have outside : 2*part G (A u) + part G (fun i => A i u) ≤ 2*∑ i ∈ G, w i := by
    simp only [part, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases e : A u i
    · simp [bit, e, ori _ _ e]
    · by_cases f : A i u <;> simp [bit, e, f] <;> linarith [hw i]
  linarith only [ho u u.2, hi u u.2, hw u, h, split (A u), split (fun i => A i u), outside, totals]

/-- Lower envelope for the weighted indegree distribution, allowing zero vertex weights. -/
theorem indegree_cdf {A : V → V → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    {r t : ℝ} (hout : ∀ u, r ≤ weight w (A u)) :
    let m := ∑ i, w i
    let G := univ.filter (fun u => weight w (fun i => A i u) ≤ t)
    min m (max 0 (max (2*r+t-m) (r+2*t-m))) ≤ ∑ i ∈ G, w i := by
  classical
  dsimp only
  let G := univ.filter (fun u => weight w (fun i => A i u) ≤ t)
  change _ ≤ ∑ i ∈ G, w i
  by_cases h : Gᶜ.Nonempty
  · have hi (u : V) (hu : u ∈ Gᶜ) : t ≤ weight w (fun i => A i u) := by
      have hn := Finset.mem_compl.mp hu
      exact le_of_lt (lt_of_not_ge fun hx => hn (Finset.mem_filter.mpr ⟨mem_univ _,hx⟩))
    have f := outside_budget ori tri w hw G h (fun u _ => hout u) hi
    have g := outside_budget (A := fun i j => A j i) (fun i j => ori j i)
      (fun i j k ij jk => tri k j i jk ij) w hw G h hi (fun u _ => hout u)
    exact le_trans (min_le_right ..) (max_le (sum_nonneg fun i _ => hw i)
      (max_le (by linarith only [f]) (by linarith only [g])))
  · have allG : G = univ := by
      apply eq_univ_of_forall
      intro i
      by_contra hh
      exact h ⟨i,mem_compl.mpr hh⟩
    rw [allG]
    exact min_le_left ..

end
end LeanCH.Fisher.CdfFlags

/-- info: 'LeanCH.Fisher.CdfFlags.indegree_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.Fisher.CdfFlags.indegree_cdf
