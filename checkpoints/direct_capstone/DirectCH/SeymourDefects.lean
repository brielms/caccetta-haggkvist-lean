import checkpoints.direct_capstone.DirectCH.SeymourCutTies
import checkpoints.direct_capstone.DirectCH.OrientedClosure

/-! # Simultaneous elimination of missing targets

At each active vertex the demand from a set of missing targets costs
twice its p-mass. If every intermediary belongs to the same family
and serves at most as many rows as any target it serves, normalize
by these row counts. Summing weighted Hall inequalities would give
twice a positive mass at most itself.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SeymourCuts
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D] {p w : V → ℝ}

namespace Coupled

/-- H y lists the rows at which y is a missing target. K x lists
the possible rows of service for the intermediate vertex x. These
lists can be local to one particular subset of vertices. -/
structure Lists (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (H K : V → Finset V) : Prop where
  active : ∀ y i, i ∈ H y → 0 < w i
  miss : ∀ y i, i ∈ H y → y ∈ holes D i
  service : ∀ y i x, i ∈ H y → D i x → D x y →
    w x = 0 ∧ i ∈ K x ∧ (K x).card ≤ (H y).card
  charged : ∀ x, (K x).Nonempty → (H x).Nonempty

private def share (S : Finset V) (a : ℝ) (i : V) : ℝ :=
  (if i ∈ S then a else 0) * (S.card : ℝ)⁻¹

private lemma recover (S : Finset V) (a : ℝ) :
    ∑ i, share S a i = if S.Nonempty then a else 0 := by
  by_cases ne : S.Nonempty
  · have h : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
    simp only [share, ← sum_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul, ite_eq_left ne]
    field_simp
  simp [share, not_nonempty_iff_eq_empty.mp ne]

variable (C : Coupled D p w) {H K : V → Finset V} (L : Lists D w H K)
include C L

private theorem row (i : V) :
    (∑ y, share (H y) (2 * p y) i) ≤ ∑ x, share (K x) (p x) i := by
  classical
  let E (y x : V) := i ∈ H y ∧ D i x ∧ D x y
  let a (y : V) := if i ∈ H y then 2 * p y else 0
  let b (x : V) := if i ∈ K x then p x else 0
  have hall (S : Finset V) :
      (∑ y ∈ S, a y) ≤ ∑ x ∈ univ.filter (fun x => ∃ y ∈ S, E y x), b x := by
    let Z := S.filter fun y => i ∈ H y
    let U := univ.filter fun x => ∃ y ∈ S, E y x
    have good {x} (hx : x ∈ U) : w x = 0 ∧ i ∈ K x := by
      obtain ⟨y, _, hy, ix, xy⟩ := (mem_filter.mp hx).2
      have g := L.service y i x hy ix xy
      exact ⟨g.1, g.2.1⟩
    have src : ∑ y ∈ S, a y = 2 * ∑ y ∈ Z, p y := by
      unfold a Z
      rw [mul_sum, sum_filter]
    have dst : ∑ x ∈ U, b x = ∑ x ∈ U, p x :=
      sum_congr rfl fun x hx => ite_eq_left (good hx).2
    rw [src, dst]
    by_cases ne : Z.Nonempty
    · obtain ⟨y, hy⟩ := ne
      refine C.twice (L.active y i (mem_filter.mp hy).2) Z U ?_ (fun _ h => (good h).1) ?_
      · exact fun z hz => L.miss z i (mem_filter.mp hz).2
      intro x ix z hz xz
      exact mem_filter.mpr ⟨mem_univ _, z, (mem_filter.mp hz).1,
        (mem_filter.mp hz).2, ix, xz⟩
    rw [not_nonempty_iff_eq_empty.mp ne, sum_empty, mul_zero]
    exact sum_nonneg fun x _ => (C.pos x).le
  refine OrientedClosure.weighted_hall_sum_le E a b (fun y => ?_) (fun x => ?_) hall
    (fun y => ((H y).card : ℝ)⁻¹) (fun x => ((K x).card : ℝ)⁻¹)
    (fun _ => by positivity) (fun _ => by positivity) ?_
  · unfold a
    split <;> first | exact le_rfl | exact mul_nonneg (by norm_num) (C.pos _).le
  · unfold b
    split <;> first | exact le_rfl | exact (C.pos _).le
  intro y x hit
  obtain ⟨_, mem, le⟩ := L.service y i x hit.1 hit.2.1 hit.2.2
  have pos : (0 : ℝ) < (K x).card := by exact_mod_cast card_pos.mpr (show (K x).Nonempty from ⟨i, mem⟩)
  simpa only [one_div] using one_div_le_one_div_of_le pos
    (show ((K x).card : ℝ) ≤ (H y).card by exact_mod_cast le)

/-- No nonempty family of this kind can survive the cut inequalities. -/
theorem eliminate (y : V) : H y = ∅ := by
  classical
  have b := sum_le_sum (s := univ) fun i _ => row C L i
  rw [sum_comm, sum_comm (f := fun i x => share (K x) (p x) i)] at b
  simp_rw [recover] at b
  let f (x : V) := if (H x).Nonempty then p x else 0
  have bound (x) : (if (K x).Nonempty then p x else 0) ≤ f x := by
    by_cases ne : (K x).Nonempty
    · simp [f, ne, L.charged x ne]
    simp only [f, ne, ↓reduceIte]
    split <;> first | exact le_rfl | exact (C.pos _).le
  have le : 2 * (∑ x, f x) ≤ ∑ x, f x := by
    have h := b.trans (sum_le_sum fun x _ => bound x)
    simpa only [f, mul_sum, mul_ite, mul_zero] using h
  by_contra ne
  have h : 0 < ∑ x, f x := by
    refine sum_pos' (fun i _ => ?_) ⟨y, mem_univ _, ?_⟩
    · unfold f
      split <;> first | exact le_rfl | exact (C.pos _).le
    simpa [f, nonempty_iff_ne_empty.mpr ne] using C.pos y
  linarith only [le, h]

end Coupled
end
end LeanCH.DirectCapstone.SeymourCuts
