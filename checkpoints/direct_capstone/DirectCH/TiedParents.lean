import checkpoints.direct_capstone.DirectCH.TiedNeighborhoods

/-! # From an incoming neighborhood to disjoint outgoing neighborhoods

Start at an active vertex i of minimum incoming mass. Take a source j
in the graph on its active parents. The two cannot share an active
successor, since that successor would force a strict inequality between
two equal indegrees.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset UnitLoads.Pressure
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} {p : V → ℝ}

def closedIn (D : V → V → Prop) [DecidableRel D] (i : V) := insert i (inN D i)

@[simp] lemma mem_closedIn {i j} : j ∈ closedIn D i ↔ j = i ∨ D j i := by
  simp [closedIn, mem_inN]

def bottom (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) : Finset V :=
  (active p).filter fun i => ∀ k ∈ active p, incoming D p i ≤ incoming D p k

@[simp] lemma mem_bottom {i} : i ∈ bottom D p ↔
    i ∈ active p ∧ ∀ k ∈ active p, incoming D p i ≤ incoming D p k := mem_filter

/-- A source is taken within the given set, with no restriction on
the vertices outside it. -/
def HasSource (D : V → V → Prop) (T : Finset V) : Prop :=
  ∃ j ∈ T, ∀ u ∈ T, ¬D u j

/-- The finite source criterion for acyclicity. -/
def AcyclicOn (D : V → V → Prop) (T : Finset V) : Prop :=
  ∀ U ⊆ T, U.Nonempty → HasSource D U

omit [Fintype V] [DecidableEq V] in
lemma Clique.acyclic {T : Finset V} (H : Clique D T) (free : IsQFree D 3) :
    AcyclicOn D T := by
  intro U sub ne
  obtain ⟨j, hj, src⟩ := (H.mono sub).source free ne
  exact ⟨j, hj, fun i hi e => asym free e (src i hi (distinct free e).symm)⟩

namespace Data
variable (C : Data D r p)
include C

lemma closed_card (i) : r ≤ (closedIn D i).card := by
  rw [closedIn, card_insert_of_notMem (by simp [mem_inN, no_self C.free])]
  exact C.inc i

lemma no_triangle {i j k} (ij : D i j) (jk : D j k) : ¬ D k i :=
  isQFree_no_tri le_rfl C.free ij jk

lemma avoids {i k} (ik : D i k) :
    Disjoint (closedIn D i) (insert k (outN D k)) := by
  refine disjoint_left.mpr fun u hu hk => ?_
  rw [mem_closedIn] at hu
  rw [mem_insert, mem_outN] at hk
  rcases hu with rfl | ui
  · exact hk.elim (distinct C.free ik) (asym C.free ik)
  rcases hk with rfl | ku
  · exact asym C.free ik ui
  exact C.no_triangle ui ik ku

/-- Two nonadjacent parents of a label have a common parent themselves. -/
lemma common_parent {i j k} (ik : D i k) (jk : D j k) (ne : i ≠ j)
    (ij : ¬D i j) (ji : ¬D j i) : ∃ u, D u i ∧ D u j := by
  by_contra bad
  have dis : Disjoint (closedIn D i) (closedIn D j) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    rcases mem_closedIn.mp hu with rfl | ui
    · exact (mem_closedIn.mp hv).elim ne ij
    rcases mem_closedIn.mp hv with rfl | uj
    · exact ji ui
    exact bad ⟨u, ui, uj⟩
  have b := card_le_univ ((closedIn D i ∪ closedIn D j) ∪ insert k (outN D k))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨C.avoids ik, C.avoids jk⟩),
    card_union_of_disjoint dis, card_insert_of_notMem (by simp [mem_outN, no_self C.free])] at b
  have := C.bound
  have := C.out k
  have := C.closed_card i
  have := C.closed_card j
  omega

/-- A vertex cannot point both to an active vertex and to all of that
vertex's active children. Its entire incoming neighborhood would then
transfer to the active vertex, where there is one slot too few. -/
lemma no_cover {i k} (hi : i ∈ active p) (ki : D k i)
    (cover : ∀ t ∈ active p, D i t → D k t) : False := by
  have sub : insert k (inN D k) ⊆ inN D i := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hk
    · exact mem_inN.mpr ki
    have xk := mem_inN.mp hk
    apply mem_inN.mpr
    by_contra xi
    obtain ⟨t, ht, it, tx⟩ := C.via_active hi
      (fun e => asym C.free ki (e ▸ xk)) (C.no_triangle xk ki) xi
    exact C.no_triangle xk (cover t ht it) tx
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp [mem_inN, no_self C.free])] at le
  have := C.inc k
  have := (C.degree hi).2
  omega

lemma parents_nonempty (k) : (parents D (active p) k).Nonempty := by
  by_contra miss
  have all (i) (hi : i ∈ active p) : D k i := by
    have no : ¬ D i k := fun e => miss ⟨i, mem_parents.mpr ⟨hi, e⟩⟩
    have ne : i ≠ k := fun eq => miss (eq ▸ C.in_nonempty hi)
    by_contra ki
    obtain ⟨t, ht, _, e⟩ := C.via_active hi ne no ki
    exact miss ⟨t, mem_parents.mpr ⟨ht, e⟩⟩
  obtain ⟨i, hi⟩ := C.nonempty
  exact C.no_cover hi (all i hi) (fun t ht _ => all t ht)

lemma bottom_nonempty : (bottom D p).Nonempty := by
  obtain ⟨i, hi, mi⟩ := exists_min_image (active p) (incoming D p) C.nonempty
  exact ⟨i, mem_bottom.mpr ⟨hi, mi⟩⟩

/-- A shared exit z would have all its active children among those of i,
which is impossible by the strict indegree comparison in `no_cover`. -/
lemma no_exit {i j z} (eq : parents D (active p) j = missing D (active p) i)
    (hz : z ∈ active p) (jz : D j z) (iz : D i z) : False := by
  apply C.no_cover hz iz
  intro t ht zt
  by_contra it
  have mem : t ∈ missing D (active p) i :=
    mem_missing.mpr ⟨ht, fun e => asym C.free iz (e ▸ zt), C.no_triangle iz zt, it⟩
  exact C.no_triangle jz zt (mem_parents.mp (eq.symm ▸ mem)).2

/-- The source among a minimum-price vertex's active parents also has
minimum incoming mass. All its active parents are nonneighbors of i. -/
lemma partner {i} (hi : i ∈ bottom D p) (cl : HasSource D (parents D (active p) i)) :
    ∃ j ∈ bottom D p, D j i ∧ parents D (active p) j = missing D (active p) i ∧
      children D (active p) i ⊆ missing D (active p) j := by
  obtain ⟨_, mi⟩ := mem_bottom.mp hi
  obtain ⟨j, hj, src⟩ := cl
  obtain ⟨js, ji⟩ := mem_parents.mp hj
  have sub : parents D (active p) j ⊆ missing D (active p) i := by
    intro u hu
    obtain ⟨us, uj⟩ := mem_parents.mp hu
    have ui : ¬ D u i := fun e => src u (mem_parents.mpr ⟨us, e⟩) uj
    exact mem_missing.mpr ⟨us, fun e => asym C.free ji (e ▸ uj), ui, C.no_triangle uj ji⟩
  have eq : parents D (active p) j = missing D (active p) i := by
    apply Subset.antisymm sub
    intro x hx
    by_contra miss
    have le := sum_le_sum_of_subset_of_nonneg (insert_subset hx sub) (fun u _ _ => C.dual.nn u)
    rw [sum_insert miss, C.in_active, C.missing_mass] at le
    linarith only [mi j js, le, mem_active.mp (mem_missing.mp hx).1]
  have same : incoming D p j = incoming D p i := by
    rw [← C.in_active, eq, C.missing_mass]
  have bj := mem_bottom.mpr (show j ∈ active p ∧ ∀ k ∈ active p,
      incoming D p j ≤ incoming D p k from ⟨js, fun k h => same.le.trans (mi k h)⟩)
  refine ⟨j, bj, ji, eq, ?_⟩
  intro z h
  obtain ⟨hz, iz⟩ := mem_children.mp h
  exact mem_missing.mpr ⟨hz, fun he => asym C.free ji (he ▸ iz),
    C.no_triangle ji iz, fun jz => C.no_exit eq hz jz iz⟩

end Data

end
end LeanCH.DirectCapstone.TiedNeighborhoods
