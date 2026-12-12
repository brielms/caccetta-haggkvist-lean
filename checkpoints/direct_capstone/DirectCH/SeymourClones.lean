import checkpoints.direct_capstone.DirectCH.SeymourLayers
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # Simultaneous expansion of subsets of an incoming neighborhood

Give a vertex k one copy for each subset S of its incoming neighbors.
An arc into that copy means that the original vertex at the tail belongs
to S. Thus every arc projects to an original arc. A second neighbor of
a copy can only come from a column S reached by a parent outside S.

Weighted Seymour on the copies and finite minimax produce one probability
on the original vertices for which each such S has at least its own
mass in outside parents.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads.Pressure
open Finset OAI.SeymourSecondNeighborhood
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {p : V → ℝ}

/-- Parents of at least one member of S, counted only outside S. -/
def freshParents (D : V → V → Prop) [DecidableRel D] (S : Finset V) : Finset V :=
  univ.filter fun i => i ∉ S ∧ ∃ j ∈ S, D i j

@[simp] lemma mem_freshParents {i : V} {S : Finset V} :
    i ∈ freshParents D S ↔ i ∉ S ∧ ∃ j ∈ S, D i j := by
  simp [freshParents]

/-- Expansion for every subset of each incoming neighborhood. -/
def Expanding (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) : Prop :=
  ∀ k (S : Finset V), S ⊆ inN D k → (∑ i ∈ S, p i) ≤ ∑ i ∈ freshParents D S, p i

private def payoff (D : V → V → Prop) [DecidableRel D] (i : V) (S : Finset V) : ℝ :=
  (if i ∈ freshParents D S then 1 else 0) - (if i ∈ S then 1 else 0)

/-- Apply weighted Seymour to any positive family of copies. Giving a
copy fewer parents cannot create an arc without an original projection. -/
private lemma family_test {J : Type*} [Fintype J] [Nonempty J]
    (orient : IsOriented D) (k : J → V) (S : J → Finset V)
    (sub : ∀ a, S a ⊆ inN D (k a)) (w : J → ℝ) (pos : ∀ a, 0 < w a) :
    ∃ i : V, 0 ≤ ∑ a, payoff D i (S a) * w a := by
  classical
  let R := fun a b => k a ∈ S b
  have proj {a b} (h : R a b) : D (k a) (k b) := mem_inN.mp (sub b h)
  have ro : IsOriented R := ⟨fun a h => orient.loopless (k a) (proj h),
    fun h g => orient.asymmetric (proj h) (proj g)⟩
  obtain ⟨a, good⟩ := BR.TwoSeymour.weighted_good_real R ro w pos
  refine ⟨k a, ?_⟩
  have low : secondNeighbors R a ⊆ univ.filter (fun b => k a ∈ freshParents D (S b)) := by
    intro b h
    obtain ⟨_, miss, c, ac, cb⟩ := mem_secondNeighbors.mp h
    exact mem_filter.mpr ⟨mem_univ _, mem_freshParents.mpr ⟨miss, k c, cb, proj ac⟩⟩
  have bound := good.trans (sum_le_sum_of_subset_of_nonneg low (fun b _ _ => (pos b).le))
  have exactFirst : firstNeighbors R a = univ.filter (fun b => k a ∈ S b) := by
    ext b
    simp [R]
  rw [exactFirst, sum_filter, sum_filter] at bound
  simpa only [payoff, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sub_nonneg] using bound

/-- One probability works simultaneously for all subsets of all incoming
neighborhoods. The graph may have sinks or directed triangles. -/
theorem exists_expanding [Nonempty V] (orient : IsOriented D) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ Expanding D p := by
  classical
  let J := {a : V × Finset V // a.2 ⊆ inN D a.1}
  let _ : Nonempty J := ⟨⟨(Classical.arbitrary V, ∅), empty_subset _⟩⟩
  let M := fun (i : V) (a : J) => payoff D i a.val.2
  have test (x : J → ℝ) (nn : ∀ a, 0 ≤ x a) : ∃ i, 0 ≤ ∑ a, M i a * x a := by
    let T := univ.filter fun a => 0 < x a
    have zero (a) (miss : a ∉ T) : x a = 0 := le_antisymm
      (le_of_not_gt fun h => miss (mem_filter.mpr ⟨mem_univ a, h⟩)) (nn a)
    by_cases some : T.Nonempty
    · let _ : Nonempty T := ⟨⟨some.choose, some.choose_spec⟩⟩
      obtain ⟨i, good⟩ := family_test orient (fun a : T => a.val.val.1)
        (fun a => a.val.val.2) (fun a => a.val.property) (fun a => x a.val)
        (fun a => (mem_filter.mp a.property).2)
      refine ⟨i, ?_⟩
      rw [← sum_subset (subset_univ T) (f := fun a => M i a * x a)
        (fun a _ miss => by rw [zero a miss, mul_zero]), ← sum_coe_sort]
      exact good
    refine ⟨Classical.arbitrary V, ?_⟩
    have all (a) : x a = 0 := zero a (fun h => some ⟨a, h⟩)
    simp [all]
  obtain ⟨p, nn, total, cols⟩ := (Endpoint.minimax M).mp test
  refine ⟨p, nn, total, fun k S sub => ?_⟩
  have h := cols ⟨(k, S), sub⟩
  change 0 ≤ ∑ i, p i * payoff D i S at h
  simp only [payoff, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sub_nonneg] at h
  simpa only [sum_ite_mem, univ_inter] using h

/-- A singleton expands whenever its vertex has a successor. -/
theorem Expanding.incoming_le (E : Expanding D p) (nn : ∀ i, 0 ≤ p i)
    (exit : ∀ i, ∃ j, D i j) (i : V) :
    p i ≤ incoming D p i := by
  obtain ⟨k, ik⟩ := exit i
  have h := E k {i} (singleton_subset_iff.mpr (mem_inN.mpr ik))
  rw [sum_singleton] at h
  have eq : freshParents D {i} = (inN D i).erase i := by
    ext j
    simp [mem_inN]
  rw [eq] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => nn j))

/-- For the whole incoming neighborhood the fresh parents avoid its
vertex and all its successors by three-freeness. -/
theorem Expanding.dual (E : Expanding D p) (free : IsQFree D 3)
    (nn : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) : Dual D p := by
  refine ⟨nn, total, fun k => ?_⟩
  let U := insert k (outN D k) ∪ inN D k
  have apart : Disjoint (insert k (outN D k)) (inN D k) := by
    apply disjoint_left.mpr
    intro i hi ii
    have ik := mem_inN.mp ii
    rcases mem_insert.mp hi with rfl | edge
    · exact isQFree_irrefl (by decide) free i ik
    exact isQFree_asym (by decide) free ik (mem_outN.mp edge)
  have fresh : Disjoint U (freshParents D (inN D k)) := by
    apply disjoint_left.mpr
    intro i hi ii
    obtain ⟨miss, j, hj, ij⟩ := mem_freshParents.mp ii
    have jk := mem_inN.mp hj
    rcases mem_union.mp hi with left | right
    · rcases mem_insert.mp left with rfl | edge
      · exact isQFree_asym (by decide) free jk ij
      exact isQFree_no_tri le_rfl free ij jk (mem_outN.mp edge)
    exact miss right
  have bound := sum_le_sum_of_subset_of_nonneg
    (subset_univ (U ∪ freshParents D (inN D k))) (fun i _ _ => nn i)
  rw [total, sum_union fresh, sum_union apart, sum_insert (by
    simp [mem_outN, isQFree_irrefl (by decide) free k])] at bound
  unfold loss incoming outgoing
  linarith only [bound, E k (inN D k) (Subset.refl _)]

theorem exists_expanding_dual [Nonempty V] (free : IsQFree D 3) :
    ∃ p : V → ℝ, Dual D p ∧ Expanding D p := by
  obtain ⟨p, nn, total, E⟩ := exists_expanding
    (show IsOriented D from ⟨isQFree_irrefl (by decide) free, isQFree_asym (by decide) free⟩)
  exact ⟨p, E.dual free nn total, E⟩

theorem exists_dual_incoming [Nonempty V] (free : IsQFree D 3) (exit : ∀ i, ∃ j, D i j) :
    ∃ p : V → ℝ, Dual D p ∧ ∀ i, p i ≤ incoming D p i := by
  obtain ⟨p, P, E⟩ := exists_expanding_dual free
  exact ⟨p, P, E.incoming_le P.nn exit⟩

end
end LeanCH.DirectCapstone.UnitLoads.Pressure
