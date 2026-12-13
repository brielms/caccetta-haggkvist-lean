import checkpoints.direct_capstone.DirectCH.TransportMove

/-! # Reweighting the two outer endpoints independently -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {a b u v : V → ℝ}

/-- A pair of arcs i → j and k → l has requests aᵢvⱼ and uₖbₗ.
Only the two inner weights must be positive. -/
def EndpointPays (D : V → V → Prop) [DecidableRel D] (q t : ℕ)
    (a u v b : V → ℝ) (d : ℝ) : Prop :=
  Pays (partners D q t) (arrows D) (arrows D) (request a v) (request u b) d

theorem endpoint_bound {d : ℝ} (pay : EndpointPays D q t a u v b d)
    (hf : IsQFree D q) (ht : t ∈ positions q) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i)
    (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i) :
    d ≤ crossMass a u (band D q t) + crossMass v b (band D q t) := by
  classical
  let S := arrows D
  let E := band D q t
  let J := hasWalk D t
  obtain ⟨h, H⟩ := prices J S E pv (fun i => (pu i).le)
  obtain ⟨g, G⟩ := prices (revAdj J) (flipSet S) (flipSet E) pu (fun i => (pv i).le)
  have ok : ∀ e ∈ S, ∀ z ∈ S, partners D q t e z → 1 ≤ h e.1 e.2 * g z.2 z.1 := by
    rintro ⟨i, j⟩ a ⟨k, l⟩ b ⟨jk, li⟩
    refine reciprocal pu pv H G ?_ a (flip_mem.mpr b) jk
    intro x y ix ly xy
    obtain ⟨c, f⟩ := band_corners hf ht i x y l ix (flip_mem.mp ly) xy li
    exact ⟨c, flip_mem.mpr f⟩
  have gate := pay (fun e => h e.1 e.2) (fun z => g z.2 z.1)
    (fun e => (H _).nn _) (fun z => (G _).nn _) ok
  have left := H.total_cost na (fun i => (pu i).le)
  have right := G.total_cost nb (fun i => (pv i).le)
  rw [flip_mass] at right
  have sw : (∑ z ∈ S, request u b z * g z.2 z.1) =
      ∑ z ∈ flipSet S, b z.1 * u z.2 * g z.1 z.2 := by
    rw [flipSet, sum_map]
    refine sum_congr rfl fun ⟨i, j⟩ _ => ?_
    change u i * b j * g j i = b j * u i * g j i
    rw [mul_comm (u i)]
  exact gate.trans (add_le_add left (sw.le.trans right))

private lemma mixed_bands (hf : IsQFree D q) (na : ∀ i, 0 ≤ a i) (nu : ∀ i, 0 ≤ u i) :
    (∑ t ∈ positions q, crossMass a u (band D q t)) ≤ crossMass a u (gaps D) := by
  unfold crossMass
  rw [← sum_biUnion (bands_disjoint hf)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => mul_nonneg (na _) (nu _))
  rintro ⟨i, j⟩ h
  obtain ⟨t, _, ht⟩ := mem_biUnion.mp h
  exact (band_mem.mp ht).1

theorem endpoint_total {d : ℕ → ℝ} (hf : IsQFree D q)
    (na : ∀ i, 0 ≤ a i) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i) (nb : ∀ i, 0 ≤ b i)
    (pay : ∀ t ∈ positions q, EndpointPays D q t a u v b (d t)) :
    (∑ t ∈ positions q, d t) ≤ crossMass a u (gaps D) + crossMass v b (gaps D) := by
  have h := sum_le_sum (s := positions q) fun t ht => endpoint_bound (pay t ht) hf ht pu pv na nb
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add (mixed_bands hf na fun i => (pu i).le)
    (mixed_bands hf (fun i => (pv i).le) nb))

open UnitLoads SeymourCuts

/-- The load available at an endpoint before subtracting its shifted slack. -/
def allowance (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) (i : V) :=
  (q - 1 : ℝ) * (∑ j ∈ outN D i, w j) - ∑ j ∈ inN D i, w j

variable {w : V → ℝ}

private lemma mixed_holes_aux (D : V → V → Prop) [DecidableRel D]
    (a w : V → ℝ) : crossMass a w (gaps D) = ∑ i, a i * ∑ j ∈ holes D i, w j := by
  have row (i) : rowSet (gaps D) i = holes D i := by
    ext j
    simp [row_mem, holes, ne_comm]
  rw [crossMass, split_rows]
  simp only [row, ← mul_sum]

theorem endpoint_slack_of_bands {d : ℕ → ℝ} (hf : IsQFree D q) (hq : 3 ≤ q)
    (na : ∀ i, 0 ≤ a i) (pw : ∀ i, 0 < w i) (nb : ∀ i, 0 ≤ b i)
    (pay : ∀ t ∈ positions q, d t ≤ crossMass a w (band D q t) +
      crossMass w b (band D q t)) :
    (∑ t ∈ positions q, d t) +
      (∑ i, (a i + b i) * (w i + q * (∑ j ∈ outN D i, w j) - ∑ j, w j)) ≤
      ∑ i, (a i + b i) * allowance D q w i := by
  have h := sum_le_sum (s := positions q) pay
  rw [sum_add_distrib] at h
  have bound := h.trans (add_le_add (mixed_bands hf na fun i => (pw i).le)
    (mixed_bands hf (fun i => (pw i).le) nb))
  have sym : flipSet (gaps D) = gaps D := by
    ext ⟨i, j⟩
    rw [flip_mem, mem_gaps, mem_gaps]
    simp [ne_comm, and_comm]
  have flip := flip_mass b w (gaps D)
  rw [sym] at flip
  rw [← flip, mixed_holes_aux, mixed_holes_aux, ← sum_add_distrib] at bound
  apply le_trans (add_le_add_left bound _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have free : IsQFree D 3 := fun k hk le => hf k hk (le.trans hq)
  unfold allowance
  linarith only [congrArg (fun z => (a i + b i) * z) (mass free w i)]

theorem endpoint_slack {d : ℕ → ℝ} (hf : IsQFree D q) (hq : 3 ≤ q)
    (na : ∀ i, 0 ≤ a i) (pw : ∀ i, 0 < w i) (nb : ∀ i, 0 ≤ b i)
    (pay : ∀ t ∈ positions q, EndpointPays D q t a w w b (d t)) :
    (∑ t ∈ positions q, d t) +
      (∑ i, (a i + b i) * (w i + q * (∑ j ∈ outN D i, w j) - ∑ j, w j)) ≤
      ∑ i, (a i + b i) * allowance D q w i :=
  endpoint_slack_of_bands hf hq na pw nb fun t ht => endpoint_bound (pay t ht) hf ht pw pw na nb

/-- Sufficient endpoint payments force a nonpositive shifted row on their support. -/
theorem endpoint_row {d : ℕ → ℝ} (hf : IsQFree D q) (hq : 3 ≤ q)
    (na : ∀ i, 0 ≤ a i) (pw : ∀ i, 0 < w i) (nb : ∀ i, 0 ≤ b i)
    (some : ∃ i, 0 < a i + b i)
    (pay : ∀ t ∈ positions q, EndpointPays D q t a w w b (d t))
    (enough : (∑ i, (a i + b i) * allowance D q w i) ≤ ∑ t ∈ positions q, d t) :
    ∃ i, 0 < a i + b i ∧ w i + q * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  have bound := (endpoint_slack hf hq na pw nb pay).trans enough
  by_contra! bad
  obtain ⟨i, hi⟩ := some
  have pos : 0 < ∑ j, (a j + b j) * (w j + q * (∑ l ∈ outN D j, w l) - ∑ l, w l) := by
    refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, mul_pos hi (sub_pos.mpr (bad i hi))⟩
    rcases (add_nonneg (na j) (nb j)).eq_or_lt with h | h
    · rw [← h, zero_mul]
    exact (mul_pos h (sub_pos.mpr (bad j h))).le
  linarith only [bound, pos]

end
end LeanCH.DirectCapstone.SquareRate
