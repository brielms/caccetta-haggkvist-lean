import checkpoints.direct_capstone.DirectCH.GapFloor

/-! # Cycle tests using only nonedges linked by two steps -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset Filter Topology
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
    {w z u p : V → ℝ} {X : Finset (V × V)} {r a : ℝ}

variable [DecidableEq V]

/-- Exact algebraic bound, including the endpoint of the cubic.
The cost parameter can also count a larger family of pairs. -/
theorem polynomial (hf : IsQFree D 3) (hr : 0 < r) (f : Feasible D r w)
    {g : ℝ} (paid : pairMass w (linked D) ≤ g) :
    r ^ 2 * (r ^ 2 + g) * (r ^ 2 + 2 * g) < 2 * g ^ 3 := by
  have gp : 0 < g := by
    have u := linked_bound (a := 171351 / 500000) hf hr f
      (by norm_num) (by norm_num) (by norm_num [cubic])
    linarith only [u, paid, sq_pos_of_pos hr]
  have bp : 0 < r ^ 2 + g := by positivity
  have ap : 0 < r ^ 2 / (r ^ 2 + g) := by positivity
  have lt : r ^ 2 / (r ^ 2 + g) < 1 := (div_lt_one bp).mpr (lt_add_of_pos_right _ gp)
  have neg : cubic (r ^ 2 / (r ^ 2 + g)) < 0 := by
    by_contra! sg
    have h := (linked_bound hf hr f ap lt sg).trans_le (mul_le_mul_of_nonneg_left paid ap.le)
    field_simp at h
    linarith only [h]
  unfold cubic at neg
  field_simp at neg
  linarith only [neg]

theorem count [Nonempty V] (hf : IsQFree D 3) {k : ℕ} (hk : 0 < k)
    (degree : ∀ i, k ≤ (outN D i).card) {g : ℕ} (paid : (linked D).card ≤ g) :
    k ^ 2 * (k ^ 2 + g) * (k ^ 2 + 2 * g) < 2 * g ^ 3 := by
  have f : Feasible D (k : ℝ) (fun _ => 1) := by
    obtain ⟨i⟩ := ‹Nonempty V›
    refine ⟨fun _ => zero_le_one, ⟨i, zero_lt_one⟩, fun j _ => ?_⟩
    simpa using (Nat.cast_le (α := ℝ)).mpr (degree j)
  have bound : pairMass (fun _ => 1) (linked D) ≤ (g : ℝ) := by
    simpa [pairMass] using (Nat.cast_le (α := ℝ)).mpr paid
  exact_mod_cast polynomial hf (Nat.cast_pos.mpr hk) f bound

end
end LeanCH.DirectCapstone.PathPrune.Cost

namespace LeanCH.DirectCapstone
open Finset PathPrune

/-- Any weighted subgraph can detect the required cycle. The floor is only
imposed on positive weights, and need not equal the degree parameter. -/
theorem literal_CH3_of_weighted_gaps {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) {w : Fin n → ℝ} {s g : ℝ}
    (hs : 0 < s) (f : Cost.Feasible (chAdj G n) s w)
    (paid : pairMass w (Cost.linked (chAdj G n)) ≤ g)
    (few : 2 * g ^ 3 ≤ s ^ 2 * (s ^ 2 + g) * (s ^ 2 + 2 * g)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  exact few.not_gt (Cost.polynomial free hs f paid)

/-- The integer test counts both orders of each nonedge. -/
theorem literal_CH3_of_few_gaps {G : CH.Digraph} {n r g : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (paid : (Cost.linked (chAdj G n)).card ≤ g)
    (few : 2 * g ^ 3 ≤ r ^ 2 * (r ^ 2 + g) * (r ^ 2 + 2 * g)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  exact few.not_gt (Cost.count free hr (ch_minOutdeg_to_finset_card hmin) paid)

end LeanCH.DirectCapstone
