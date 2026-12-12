import checkpoints.direct_capstone.DirectCH.TiedNeighborhoods

/-! # Recover both local tournaments from one direction

Within the positive support each nonadjacent pair has two-step paths
both ways. For this argument the paths are enough to propagate the
tournament condition from outgoing to incoming neighborhoods.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset UnitLoads.Pressure
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} {p : V → ℝ}

/-- Mutual two-step paths between nonadjacent members of a set. -/
def Paths (D : V → V → Prop) (S : Finset V) : Prop :=
  ∀ ⦃s⦄, s ∈ S → ∀ ⦃k⦄, k ∈ S → s ≠ k → ¬D s k → ¬D k s → ∃ t ∈ S, D s t ∧ D t k

omit [Fintype V] in
lemma incoming_cliques {S : Finset V} (free : IsQFree D 3) (paths : Paths D S)
    (ext : ∀ i ∈ S, (missing D S i).Nonempty)
    (out : ∀ i ∈ S, Clique D (children D S i)) (i : V) (hi : i ∈ S) :
    Clique D (parents D S i) := by
  let P := parents D S i
  let Z := missing D S i
  let K := fun x => P.filter (D x)
  have apart (a) (ha : a ∈ P) (x) (hx : x ∈ Z) : ¬D a x := by
    intro ax
    obtain ⟨hs, ai⟩ := mem_parents.mp ha
    obtain ⟨xt, ne, xi, ix⟩ := mem_missing.mp hx
    exact (out a hs (mem_children.mpr ⟨xt, ax⟩) (mem_children.mpr ⟨hi, ai⟩) ne).elim xi ix
  obtain ⟨x, hx, largest⟩ := exists_max_image Z (fun x => (K x).card) (ext i hi)
  obtain ⟨xs, xne, xi, ix⟩ := mem_missing.mp hx
  have cl : Clique D (K x) := (out x xs).mono (by
    intro j hj
    exact mem_children.mpr ⟨(mem_parents.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩)
  have nonempty : (K x).Nonempty := by
    obtain ⟨a, ha, xa, ai⟩ := paths xs hi xne xi ix
    exact ⟨a, mem_filter.mpr ⟨mem_parents.mpr ⟨ha, ai⟩, xa⟩⟩
  have stable (y) (hy : y ∈ Z) (xy : D x y) : K x = K y := by
    refine eq_of_subset_of_card_le ?_ (largest y hy)
    intro a ha
    obtain ⟨ap, xa⟩ := mem_filter.mp ha
    have ay : a ≠ y := fun e => (mem_missing.mp hy).2.2.1 (e ▸ (mem_parents.mp ap).2)
    refine mem_filter.mpr ⟨ap, ?_⟩
    exact (out x xs (mem_children.mpr ⟨(mem_parents.mp ap).1, xa⟩)
      (mem_children.mpr ⟨(mem_missing.mp hy).1, xy⟩) ay).resolve_left (apart a ap y hy)
  have hits (a) (ap : a ∈ P) (miss : a ∉ K x) : ∃ b ∈ K x, D b a := by
    obtain ⟨as', ai⟩ := mem_parents.mp ap
    obtain ⟨b, bs, xb, ba⟩ := paths xs as' (fun e => xi (e ▸ ai))
      (fun xa => miss (mem_filter.mpr ⟨ap, xa⟩)) (apart a ap x hx)
    by_cases bi : D b i
    · exact ⟨b, mem_filter.mpr ⟨mem_parents.mpr ⟨bs, bi⟩, xb⟩, ba⟩
    have bz : b ∈ Z := mem_missing.mpr
      ⟨bs, fun e => xi (e ▸ xb), bi, isQFree_no_tri le_rfl free ba ai⟩
    rw [stable b bz xb] at miss
    exact (miss (mem_filter.mpr ⟨ap, ba⟩)).elim
  obtain ⟨u, hu, fst⟩ := cl.source free nonempty
  have up : u ∈ P := (mem_filter.mp hu).1
  have source (a) (ap : a ∈ P) : ¬ D a u := by
    intro au
    have ne := (distinct free au).symm
    by_cases ak : a ∈ K x
    · exact asym free au (fst a ak ne)
    obtain ⟨b, bk, ba⟩ := hits a ap ak
    by_cases e : u = b
    · exact asym free au (e ▸ ba)
    exact isQFree_no_tri le_rfl free au (fst b bk e) ba
  have all (a) (ap : a ∈ P) (ne : a ≠ u) : D u a := by
    by_contra ua
    obtain ⟨as', ai⟩ := mem_parents.mp ap
    obtain ⟨b, bs, ab, bu⟩ := paths as' (mem_parents.mp up).1 ne (source a ap) ua
    have bi : D b i := (out a as' (mem_children.mpr ⟨bs, ab⟩)
      (mem_children.mpr ⟨hi, ai⟩) (fun e => asym free (mem_parents.mp up).2 (e ▸ bu))).resolve_right
        (isQFree_no_tri le_rfl free bu (mem_parents.mp up).2)
    exact source b (mem_parents.mpr ⟨bs, bi⟩) bu
  intro a ap b bp ne
  by_cases e : a = u
  · subst a
    exact .inl (all b bp ne.symm)
  by_cases f : b = u
  · subst b
    exact .inr (all a ap ne)
  exact out u (mem_parents.mp up).1 (mem_children.mpr ⟨(mem_parents.mp ap).1, all a ap e⟩)
    (mem_children.mpr ⟨(mem_parents.mp bp).1, all b bp f⟩) ne

namespace Data
variable (C : Data D r p)
include C

lemma both_directions
    (one : (∀ i ∈ active p, Clique D (children D (active p) i)) ∨
      (∀ i ∈ active p, Clique D (parents D (active p) i))) :
    LocalTournaments D (active p) := by
  have paths : Paths D (active p) := fun _ hs _ _ ne sk ks => C.via_active hs ne sk ks
  have ext (i) (hi : i ∈ active p) : (missing D (active p) i).Nonempty := by
    have h := C.expand.incoming_le C.dual.nn (fun k => by
      obtain ⟨j, hj⟩ := card_pos.mp (C.pos.trans_le (C.out k))
      exact ⟨j, mem_outN.mp hj⟩) i
    rw [← C.missing_mass] at h
    exact nonempty_of_sum_ne_zero ((mem_active.mp hi).trans_le h).ne'
  intro i hi
  rcases one with out | inc
  · exact ⟨incoming_cliques C.free paths ext out i hi, out i hi⟩
  have paths' : Paths (revAdj D) (active p) := by
    intro s hs k hk ne sk ks
    obtain ⟨t, ht, kt, ts⟩ := paths hk hs ne.symm sk ks
    exact ⟨t, ht, ts, kt⟩
  have ext' (k) (hk : k ∈ active p) : (missing (revAdj D) (active p) k).Nonempty := by
    obtain ⟨u, h⟩ := ext k hk
    obtain ⟨hs, ne, uk, ku⟩ := mem_missing.mp h
    exact ⟨u, mem_missing.mpr ⟨hs, ne, ku, uk⟩⟩
  have out (k) (hk : k ∈ active p) : Clique (revAdj D) (children (revAdj D) (active p) k) :=
    fun _ h _ g ne => (inc k hk h g ne).symm
  have other := incoming_cliques (isQFree_revAdj C.free) paths' ext' out i hi
  exact ⟨inc i hi, fun _ h _ g ne => (other h g ne).symm⟩

end Data

end
end LeanCH.DirectCapstone.TiedNeighborhoods
