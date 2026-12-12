import checkpoints.direct_capstone.DirectCH.TiedRigidity
import checkpoints.direct_capstone.DirectCH.TiedOrientation

/-! # The near-regular bound with acyclic incoming neighborhoods at the ties

The uniformity forced by the minimum incoming mass argument propagates
to every head, including all vertices outside the support. Counting all
incoming loads now contradicts the assumed order.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset UnitLoads.Pressure
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} {p : V → ℝ}

namespace Data
variable (C : Data D r p)
include C

/-- A label pointing to an active vertex receives at least the common
incoming mass. Its active parents lie in two tournaments with no arcs
from the first to the second. -/
private lemma incoming_lower {f} (T : Rotation D p f) (loc : LocalTournaments D (active p)) {d : ℝ}
    (price : ∀ i ∈ active p, incoming D p i = d)
    {x k} (hx : x ∈ active p) (kx : D k x) : d ≤ incoming D p k := by
  have cl := fun i hi => (loc i hi).1
  have xm : x ∈ bottom D p := (C.all_bottom T).symm ▸ hx
  have hj := T.next xm
  have e := (T.step x xm).2.1
  have cz : Clique D (missing D (active p) x) := e ▸ cl _ (mem_bottom.mp hj).1
  let U := parents D (active p) k
  have splitU (a) (ha : a ∈ U) :
      a ∈ parents D (active p) x ∨ a ∈ missing D (active p) x := by
    obtain ⟨hs, ak⟩ := mem_parents.mp ha
    by_cases ax : D a x
    · exact .inl (mem_parents.mpr ⟨hs, ax⟩)
    exact .inr (mem_missing.mpr ⟨hs, fun h => asym C.free kx (h ▸ ak), ax,
      C.no_triangle ak kx⟩)
  have source : ∃ a ∈ U, ∀ b ∈ U, ¬D b a := by
    by_cases has : (U ∩ missing D (active p) x).Nonempty
    · obtain ⟨a, ha, hit⟩ := (cz.mono inter_subset_right).source C.free has
      obtain ⟨au, az⟩ := mem_inter.mp ha
      refine ⟨a, au, fun b bu ba => ?_⟩
      rcases splitU b bu with bp | bz
      · obtain ⟨bs, bx⟩ := mem_parents.mp bp
        obtain ⟨as', ne, ax, xa⟩ := mem_missing.mp az
        exact ((loc b bs).2 (mem_children.mpr ⟨as', ba⟩)
          (mem_children.mpr ⟨hx, bx⟩) ne).elim ax xa
      exact asym C.free ba (hit _ (mem_inter.mpr ⟨bu, bz⟩) (distinct C.free ba).symm)
    have sub : U ⊆ parents D (active p) x := fun b bu =>
      (splitU b bu).resolve_right (fun bz => has ⟨b, mem_inter.mpr ⟨bu, bz⟩⟩)
    obtain ⟨a, ha, hit⟩ := ((cl x hx).mono sub).source C.free (C.parents_nonempty k)
    exact ⟨a, ha, fun b bu ba => asym C.free ba (hit b bu (distinct C.free ba).symm)⟩
  obtain ⟨a, au, first⟩ := source
  obtain ⟨hs, ak⟩ := mem_parents.mp au
  have sub : parents D (active p) a ⊆ missing D (active p) k := by
    intro b hb
    obtain ⟨bs, ba⟩ := mem_parents.mp hb
    exact mem_missing.mpr ⟨bs, fun h => asym C.free ak (h ▸ ba),
      fun bk => first b (mem_parents.mpr ⟨bs, bk⟩) ba, C.no_triangle ba ak⟩
  rw [← price a hs, ← C.in_active, ← C.missing_mass]
  exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => C.dual.nn i)

/-- Every head receives a clique of active parents, even if it has
zero mass itself. -/
lemma all_heads {f} (T : Rotation D p f) (loc : LocalTournaments D (active p)) (t : V) :
    Clique D (parents D (active p) t) := by
  intro i hit j hjt ne
  obtain ⟨hi, it⟩ := mem_parents.mp hit
  obtain ⟨hj, jt⟩ := mem_parents.mp hjt
  by_contra bad
  obtain ⟨ij, ji⟩ := not_or.mp bad
  obtain ⟨k, ki, kj⟩ := C.common_parent it jt ne ij ji
  obtain ⟨d, lt, price⟩ := C.uniform T
  have low := C.incoming_lower T loc (fun i hi => (price i hi).1) hi ki
  let A := fun v => insert v (children D (active p) v)
  have dis : Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp hx with rfl | h
    · exact (mem_insert.mp hy).elim ne (fun e => ji (mem_children.mp e).2)
    obtain ⟨hs, ix⟩ := mem_children.mp h
    rcases mem_insert.mp hy with rfl | h
    · exact ij ix
    exact ((loc x hs).1 (mem_parents.mpr ⟨hi, ix⟩)
      (mem_parents.mpr ⟨hj, (mem_children.mp h).2⟩) ne).elim ij ji
  have avoid (v) (kv : D k v) : Disjoint (A v) (inN D k) := by
    refine disjoint_left.mpr fun u hu h => ?_
    have uk := mem_inN.mp h
    exact (mem_insert.mp hu).elim (fun e => asym C.free kv (e ▸ uk))
      (fun e => C.no_triangle kv (mem_children.mp e).2 uk)
  have le := sum_le_sum_of_subset_of_nonneg
    (subset_univ ((A i ∪ A j) ∪ inN D k)) (fun l _ _ => C.dual.nn l)
  rw [sum_union (disjoint_union_left.mpr ⟨avoid i ki, avoid j kj⟩), sum_union dis, C.dual.total] at le
  have value (v) : ∑ u ∈ A v, p u = p v + outgoing D p v := by
    unfold A
    rw [sum_insert (by simp [no_self C.free]), C.out_active]
  rw [value, value] at le
  change p i + outgoing D p i + (p j + outgoing D p j) + incoming D p k ≤ 1 at le
  linarith only [le, low, (price i hi).2.1, (price j hj).2.1,
    (price i hi).2.2, (price j hj).2.2, lt]

/-- The source of a clique of parents cannot have all of its active
children in that clique. If it did, the available outside parents
would have too little mass. -/
theorem contradiction {f} (T : Rotation D p f) : False := by
  have inc : ∀ i ∈ active p, Clique D (parents D (active p) i) := by
    rw [← C.all_bottom T]
    exact T.clique
  have loc := C.both_directions (.inr inc)
  obtain ⟨d, lt, price⟩ := C.uniform T
  have cap (k) : incoming D p k ≤ d := by
    let U := parents D (active p) k
    obtain ⟨u, hu, src⟩ := (C.all_heads T loc k).source C.free (C.parents_nonempty k)
    obtain ⟨us, uk⟩ := mem_parents.mp hu
    have sub : U ⊆ insert u (children D (active p) u) := by
      intro v hv
      by_cases vu : v = u
      · exact mem_insert.mpr (.inl vu)
      exact mem_insert.mpr (.inr (mem_children.mpr
        ⟨(mem_parents.mp hv).1, src v hv (Ne.symm vu)⟩))
    by_contra! big
    have all : children D (active p) u ⊆ U := by
      intro v hv
      by_contra miss
      have le := sum_le_sum_of_subset_of_nonneg
        (insert_subset (mem_insert_of_mem hv) sub) (fun i _ _ => C.dual.nn i)
      rw [sum_insert miss, sum_insert (by simp [no_self C.free]), C.out_active] at le
      change p v + (∑ i ∈ parents D (active p) k, p i) ≤ _ at le
      rw [C.in_active] at le
      linarith only [big, le, (price u us).2.1, (price u us).2.2,
        (price v (mem_children.mp hv).1).2.2]
    have few : missing D (active p) k ⊆ parents D (active p) u := by
      intro v hv
      obtain ⟨vs, vk, miss, off⟩ := mem_missing.mp hv
      obtain ⟨t, ts, vt, tk⟩ := C.via_active vs vk miss off
      have ut := mem_insert.mp (sub (mem_parents.mpr ⟨ts, tk⟩))
      rcases ut with rfl | h
      · exact mem_parents.mpr ⟨vs, vt⟩
      have ne : v ≠ u := fun e => miss (e ▸ uk)
      have vu := (loc t ts).1 (mem_parents.mpr ⟨vs, vt⟩)
        (mem_parents.mpr ⟨us, (mem_children.mp h).2⟩) ne
      exact mem_parents.mpr ⟨vs, vu.resolve_right fun uv =>
        miss (mem_parents.mp (all (mem_children.mpr ⟨vs, uv⟩))).2⟩
    have le := sum_le_sum_of_subset_of_nonneg few (fun i _ _ => C.dual.nn i)
    rw [C.missing_mass, C.in_active, (price u us).1] at le
    exact big.not_ge le
  have total : ∑ k, incoming D p k = (r : ℝ) := by
    have tt := sum_outN_eq_sum_inDeg_mul (revAdj D) p
    change (∑ k, incoming D p k) = ∑ i, ((outN D i).card : ℝ) * p i at tt
    rw [tt, ← mul_one (r : ℝ), ← C.dual.total, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ active p
    · rw [(C.degree hi).1]
    have h0 := le_antisymm (le_of_not_gt (mt mem_active.mpr hi)) (C.dual.nn i)
    simp [h0]
  let _ : Nonempty V := ⟨C.nonempty.choose⟩
  have h := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (fun k _ => show 3 * incoming D p k < (1 : ℝ) by linarith only [cap k, lt])
  rw [← mul_sum, total, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  exact h.not_ge (by exact_mod_cast C.bound)

end Data

/-- At every order, either of two conditions on the induced graph of
tied vertices suffices. Incoming neighborhoods may be acyclic, or
outgoing neighborhoods may be tournaments. -/
theorem order_of_tied_neighborhoods [Nonempty V] (free : IsQFree D 3) (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hi : ∀ i, r ≤ (inN D i).card + 1)
    (one : (∀ i ∈ tied D r, Clique D (children D (tied D r) i)) ∨
      (∀ i ∈ tied D r, AcyclicOn D (parents D (tied D r) i))) :
    3 * r < Fintype.card V := by
  by_contra! small
  obtain ⟨p, C⟩ := data_exists free hr ho hi small
  have src (i) (hi : i ∈ bottom D p) : HasSource D (parents D (active p) i) := by
    have hs := (mem_bottom.mp hi).1
    have ne := C.in_nonempty hs
    rcases one with out | inc
    · have loc := C.both_directions (.inl fun j hj =>
        (out j (C.exactRows hj)).mono (filter_subset_filter _ C.exactRows))
      exact (loc i hs).1.acyclic free _ (Subset.refl _) ne
    exact inc i (C.exactRows hs) _ (filter_subset_filter _ C.exactRows) ne
  obtain ⟨f, T⟩ := C.rotation src
  exact C.contradiction T

end
end LeanCH.DirectCapstone.TiedNeighborhoods

namespace LeanCH.DirectCapstone
open TiedNeighborhoods

/-- The literal ceiling bound with one unit of indegree loss, under a
condition only on the vertices attaining both degree bounds. -/
theorem literal_CH3_of_tied_neighborhoods {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (hi : ∀ i, r ≤ (inN (chAdj G n) i).card + 1)
    (one : let D := chAdj G n
           (∀ i ∈ tied D r, Clique D (children D (tied D r) i)) ∨
           (∀ i ∈ tied D r, AcyclicOn D (parents D (tied D r) i))) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk le => ch_noCycle_to_isQFree hloop bad k hk (le.trans hq)
  have h := order_of_tied_neighborhoods free hr (ch_minOutdeg_to_finset_card hmin) hi one
  rw [Fintype.card_fin] at h
  exact h.not_ge hnr

end LeanCH.DirectCapstone
