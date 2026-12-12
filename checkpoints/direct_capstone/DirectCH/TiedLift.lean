import checkpoints.direct_capstone.DirectCH.TiedGaps

/-! # Lifting the labels of the active vertices

On a near-regular equality support assume the positive vertices admit
a quotient onto a tight interval, with arbitrary internal graphs. A
gap comparison then controls all the other vertices. The input places
no condition on their incidences with the positive classes.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset UnitLoads.Pressure OAI.SeymourSecondNeighborhood
open LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r d : ℕ} {p : V → ℝ} {c : V → Label d}

/-- The class map is constrained only where the price is positive.
It can be filled arbitrarily at all the remaining vertices. -/
structure ActiveInterval (D : V → V → Prop) (p : V → ℝ) (c : V → Label d) : Prop where
  onto : ∀ a, ∃ i ∈ active p, c i = a
  join : ∀ i ∈ active p, ∀ j ∈ active p, c i ≠ c j → (D i j ↔ step (c i) (c j))

namespace ActiveInterval

def cell (p : V → ℝ) (c : V → Label d) (a : Label d) :=
  (active p).filter fun i => c i = a

def before (p : V → ℝ) (c : V → Label d) (a : Label d) :=
  (active p).filter fun i => step (c i) a

def away (p : V → ℝ) (c : V → Label d) (a : Label d) :=
  (active p).filter fun i => Far (c i) a

def hits (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (c : V → Label d) (t : V) :=
  (parents D (active p) t).image c

omit [DecidableEq V] in
lemma mem_hits {t a} :
    a ∈ hits D p c t ↔ ∃ i ∈ active p, D i t ∧ c i = a := by
  simp only [hits, Finset.mem_image, mem_parents, and_assoc]

variable (C : Data D r p) (M : ActiveInterval D p c)

omit [DecidableEq V] [DecidableRel D] in
private lemma edge {i j} (hi : i ∈ active p) (hj : j ∈ active p)
    (e : step (c i) (c j)) (M : ActiveInterval D p c) : D i j :=
  (M.join i hi j hj (distinct (Interval.free d) e)).mpr e

omit [Fintype V] in
/-- Weighted Seymour on the reversed induced subgraph. -/
lemma reverse_witness (hf : IsQFree D 3) (S : Finset V) (ne : S.Nonempty)
    (pos : ∀ i ∈ S, 0 < p i) :
    ∃ i ∈ S, ∑ x ∈ parents D S i, p x ≤ ∑ x ∈ missing D S i, p x := by
  classical
  let R := fun i j : S => D j i
  let _ : Nonempty S := ne.to_subtype
  have ori : IsOriented R := ⟨fun _ => no_self hf _, fun e h => asym hf h e⟩
  obtain ⟨i, small⟩ := BR.TwoSeymour.weighted_good_real R ori (fun j => p j)
    fun j => pos j j.property
  have a : ∑ j ∈ firstNeighbors R i, p j = ∑ x ∈ parents D S i, p x := by
    refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun j hj => mem_parents.mpr ⟨j.property, (mem_firstNeighbors (r := R)).mp hj⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    intro x hx
    obtain ⟨hs, e⟩ := mem_parents.mp hx
    exact ⟨⟨x, hs⟩, mem_firstNeighbors.mpr e, rfl⟩
  have b : secondNeighbors R i ⊆ univ.filter (fun j : S => j.val ∈ missing D S i) := by
    intro j hj
    obtain ⟨ne, miss, k, a, b⟩ := mem_secondNeighbors.mp hj
    refine mem_filter.mpr ⟨mem_univ _, mem_missing.mpr ⟨j.property, fun e => ne (Subtype.ext e),
      miss, ?_⟩⟩
    exact isQFree_no_tri le_rfl hf b a
  have e : (∑ j ∈ univ.filter (fun j : S => j.val ∈ missing D S i), p j) =
      ∑ x ∈ missing D S i, p x := by
    refine sum_bij (fun j _ => j.val) (fun _ hj => (mem_filter.mp hj).2)
      (fun _ _ _ _ e => Subtype.ext e) ?_ (fun _ _ => rfl)
    exact fun x hx => ⟨⟨x, (mem_missing.mp hx).1⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  refine ⟨i, i.property, ?_⟩
  rw [← a, ← e]
  exact small.trans (sum_le_sum_of_subset_of_nonneg b (fun j _ _ => (pos j j.property).le))

include C in
lemma reverse_inside (S : Finset V) (ne : S.Nonempty) (sub : S ⊆ active p) :
    ∃ i ∈ S, ∑ x ∈ parents D S i, p x ≤ ∑ x ∈ missing D S i, p x :=
  reverse_witness C.free S ne fun _ h => mem_active.mp (sub h)

include C M

omit M in
/-- The total active mass in the predecessor classes pays for the
classes at nonadjacent labels. No equality of class masses is assumed. -/
theorem class_mass_on {T : Finset V} (sub : active p ⊆ T)
    (join : ∀ i ∈ T, ∀ j ∈ T, c i ≠ c j → (D i j ↔ step (c i) (c j)))
    (a : Label d) (seen : ∃ u ∈ T, c u = a) :
    ∑ x ∈ away p c a, p x ≤ ∑ x ∈ before p c a, p x := by
  let S := cell p c a
  obtain ⟨i, act, eq, le⟩ : ∃ i ∈ T, c i = a ∧
      (∑ x ∈ parents D S i, p x) ≤ ∑ x ∈ missing D S i, p x := by
    by_cases ne : S.Nonempty
    · obtain ⟨i, hi, le⟩ := reverse_inside C S ne (filter_subset _ _)
      exact ⟨i, sub (mem_filter.mp hi).1, (mem_filter.mp hi).2, le⟩
    obtain ⟨u, hu, h⟩ := seen
    exact ⟨u, hu, h, by simp [parents, missing, not_nonempty_iff_eq_empty.mp ne]⟩
  have e (x) (hx : x ∈ active p) (ne : c x ≠ a) :
      (D x i ↔ step (c x) a) ∧ (D i x ↔ step a (c x)) := by
    rw [← eq] at ne ⊢
    exact ⟨join x (sub hx) i act ne, join i act x (sub hx) ne.symm⟩
  have p1 : parents D (active p) i = before p c a ∪ parents D S i := by
    ext x
    simp only [mem_parents, before, S, cell, mem_union, mem_filter]
    by_cases hx : x ∈ active p
    · by_cases ne : c x = a
      · simp [hx, ne, no_self (Interval.free d)]
      simp [hx, ne, (e _ hx ne).1]
    simp [hx]
  have away_iff (x) : x ∈ away p c a ↔ x ∈ active p ∧ Far (c x) a := mem_filter
  have p2 : missing D (active p) i = away p c a ∪ missing D S i := by
    ext x
    simp only [mem_missing, away_iff, S, cell, mem_union, mem_filter, Far]
    by_cases hx : x ∈ active p
    · by_cases same : c x = a
      · simp [hx, same]
      have ne : x ≠ i := fun g => same (g ▸ eq)
      simp [hx, same, ne, (e _ hx same).1, (e _ hx same).2]
    simp [hx]
  have d1 : Disjoint (before p c a) (parents D S i) := by
    refine disjoint_left.mpr fun x hx gx => ?_
    have ca : c x = a := (mem_filter.mp (mem_parents.mp gx).1).2
    exact no_self (Interval.free d) a (ca ▸ (mem_filter.mp hx).2)
  have d2 : Disjoint (away p c a) (missing D S i) :=
    disjoint_left.mpr fun x hx gx =>
      (mem_filter.mp hx).2.1 (mem_filter.mp (mem_missing.mp gx).1).2
  have bal := (C.missing_mass i).trans (C.in_active i).symm
  rw [p1, p2, sum_union d1, sum_union d2] at bal
  linarith only [bal, le]

theorem class_mass (a : Label d) :
    ∑ x ∈ away p c a, p x ≤ ∑ x ∈ before p c a, p x :=
  class_mass_on C (Subset.refl (active p)) M.join a (M.onto a)

/-- If all active parents of t are parents of an active u, with
t outside the support, then t would cover u's active outgoing row. -/
theorem no_common_head {t} (off : t ∉ active p) (b : Label d)
    (cover : ∀ a ∈ hits D p c t, step a b) : False := by
  obtain ⟨u, hu, lab⟩ := M.onto b
  have inc (i) (hi : i ∈ active p) (e : D i t) : D i u := by
    apply edge hi hu _ M
    rw [lab]
    exact cover _ (mem_hits.mpr ⟨i, hi, e, rfl⟩)
  have tu : D t u := by
    by_contra no
    obtain ⟨i, hi, e, out⟩ := C.via_active (k := t) hu (fun h => off (h ▸ hu))
      (fun h => no_self C.free _ (inc _ hu h)) no
    exact asym C.free e (inc i hi out)
  refine C.no_cover hu tu fun j hj uj => ?_
  by_contra tj
  obtain ⟨i, hi, e, out⟩ := C.via_active (k := t) hj (fun h => off (h ▸ hj))
    (C.no_triangle tu uj) tj
  exact C.no_triangle uj e (inc i hi out)

omit C M [DecidableEq V] in
private lemma gap_root {t : V} {a b : Label d} (h : Far a b)
    (holds : ∀ z ∈ hits D p c t, Gap a b z ∨ Gap b a z)
    (block : ∀ z : Label d, (∀ j ∈ hits D p c t, step j z) → False) :
    ∃ x, Gap a b x ∧ x ∈ hits D p c t ∧ ∀ z ∈ hits D p c t, ¬step z x := by
  classical
  let T := (hits D p c t).filter (Gap a b)
  have ne : T.Nonempty := by
    by_contra no
    apply block (b + 1)
    intro z hz
    exact ((holds z hz).resolve_left fun g => no ⟨z, mem_filter.mpr ⟨hz, g⟩⟩).to_next h.symm
  obtain ⟨x, hx, src⟩ := (gap_clique (U := T) (a := a) (b := b)
    (fun _ hz => (mem_filter.mp hz).2)).source (Interval.free d) ne
  have g : Gap a b x := (mem_filter.mp hx).2
  refine ⟨x, g, (mem_filter.mp hx).1, fun z hz zx => ?_⟩
  rcases holds z hz with f | f
  · exact asym (Interval.free d) zx
      (src z (mem_filter.mpr ⟨hz, f⟩) (distinct (Interval.free d) zx).symm)
  exact (g.cross h f).2.2 zx

private lemma before_missing {t} {a} (ha : a ∈ hits D p c t)
    (no : ∀ z ∈ hits D p c t, ¬step z a) :
    before p c a ⊆ missing D (active p) t := by
  obtain ⟨j, hj, jt, eq⟩ := mem_hits.mp ha
  intro i hi
  obtain ⟨ai, e⟩ := mem_filter.mp hi
  change step (c i) a at e
  have ij := edge ai hj (show step (c i) (c j) by rw [eq]; exact e) M
  exact mem_missing.mpr ⟨ai, fun g => asym C.free jt (g ▸ ij),
    fun it => no _ (mem_hits.mpr ⟨i, ai, it, rfl⟩) e, C.no_triangle ij jt⟩

/-- No vertex outside the support can point into two classes at
nonadjacent labels. Each occupied gap would require a disjoint set
of active nonneighbors. The two requirements exceed the entire mass
of the active parents. -/
theorem outside_pair {t u v} (off : t ∉ active p) (hu : u ∈ active p) (hv : v ∈ active p)
    (tu : D t u) (tv : D t v) (far : Far (c u) (c v)) : False := by
  have miss (i : V) (hi : i ∈ active p) (ti : D t i) (a) (ha : a ∈ hits D p c t) :
      ¬ step (c i) a := by
    obtain ⟨k, hk, kt, eq⟩ := mem_hits.mp ha
    subst a
    exact fun e => C.no_triangle kt ti (edge hi hk e M)
  have both (a) (ha : a ∈ hits D p c t) :=
    split_gaps far (miss u hu tu a ha) (miss v hv tv a ha)
  have block (z : Label d) := no_common_head C M off z
  obtain ⟨x, gx, hx, sx⟩ := gap_root far both block
  obtain ⟨y, gy, hy, sy⟩ := gap_root far.symm (fun z hz => (both z hz).symm) block
  have xy := gx.cross far gy
  have left : Disjoint (before p c x) (before p c y) := disjoint_left.mpr fun i h k =>
    xy.no_parent (mem_filter.mp h).2 (mem_filter.mp k).2
  have right : Disjoint (away p c x) (away p c y) := disjoint_left.mpr fun i h k =>
    xy.disjoint (mem_filter.mp h).2.symm (mem_filter.mp k).2.symm
  have pre := sum_le_sum_of_subset_of_nonneg
    (union_subset (before_missing C M hx sx) (before_missing C M hy sy))
    (f := p) (fun i _ _ => C.dual.nn i)
  rw [sum_union left, C.missing_mass] at pre
  have cover : insert u (parents D (active p) t) ⊆ away p c x ∪ away p c y := by
    intro i hi
    rcases mem_insert.mp hi with rfl | it
    · exact mem_union_right _ (mem_filter.mpr ⟨hu, (gy.far far.symm)⟩)
    obtain ⟨act, e⟩ := mem_parents.mp it
    rcases both (c i) (mem_hits.mpr ⟨i, act, e, rfl⟩) with a | b
    · exact mem_union_right _ (mem_filter.mpr ⟨act, a.cross far gy⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨act, b.cross far.symm gx⟩)
  have post := sum_le_sum_of_subset_of_nonneg cover (f := p) (fun i _ _ => C.dual.nn i)
  rw [sum_union right, sum_insert (show u ∉ parents D (active p) t from
    fun h => asym C.free tu (mem_parents.mp h).2), C.in_active] at post
  linarith only [pre, post, class_mass C M x, class_mass C M y, mem_active.mp hu]

/-- All active parents of any one head have labels in a tournament. -/
theorem parents_clique (t : V) : Clique step (hits D p c t) := by
  intro a ha b hb ne
  by_contra h
  have far : Far a b := ⟨ne, fun e => h (.inl e), fun e => h (.inr e)⟩
  obtain ⟨i, hi, it, rfl⟩ := mem_hits.mp ha
  obtain ⟨j, hj, jt, rfl⟩ := mem_hits.mp hb
  obtain ⟨k, ki, kj⟩ := C.common_parent it jt (fun e => ne (congrArg c e))
    (fun e => far.2.1 ((M.join i hi j hj ne).mp e))
    (fun e => far.2.2 ((M.join j hj i hi ne.symm).mp e))
  by_cases hk : k ∈ active p
  swap
  · exact outside_pair C M hk hi hj ki kj far
  have ni : c k ≠ c i := by
    intro eq
    have e := (M.join k hk j hj (eq.symm ▸ ne)).mp kj
    exact far.2.1 (eq ▸ e)
  have nj : c k ≠ c j := by
    intro eq
    have e := (M.join k hk i hi (eq.symm ▸ ne.symm)).mp ki
    exact far.2.2 (eq ▸ e)
  exact far.no_parent ((M.join k hk i hi ni).mp ki) ((M.join k hk j hj nj).mp kj)

/-- Two extremal incoming classes and all the strict outgoing classes
suffice to determine the allowed direction of every edge. -/
structure Placed (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (c : V → Label d)
    (t : V) (b : Label d) : Prop where
  fixed : t ∈ active p → c t = b
  last : t ∉ active p → b ∈ hits D p c t
  first : start b ∈ hits D p c t
  send : ∀ u ∈ active p, step b (c u) → D t u

theorem place (hd : 0 < d) (t : V) : ∃ b, Placed D p c t b := by
  by_cases on : t ∈ active p
  · refine ⟨c t, fun _ => rfl, fun miss => (miss on).elim, ?_,
      fun u hu e => edge on hu e M⟩
    obtain ⟨i, hi, eq⟩ := M.onto (start (c t))
    exact mem_hits.mpr ⟨i, hi, edge hi on (by rw [eq]; exact start_step hd _) M, eq⟩
  have ne : (hits D p c t).Nonempty := (C.parents_nonempty t).image _
  obtain ⟨b, hb, stop⟩ := clique_end ne (parents_clique C M t)
  refine ⟨b, fun h => (on h).elim, fun _ => hb, ?_, ?_⟩
  · by_contra miss
    exact no_common_head C M on (b + 1) (fun a ha =>
      Interval.to_next hd (stop a ha) (fun e => miss (e ▸ ha)))
  intro i hi e
  have absent : c i ∉ hits D p c t := by
    intro g
    exact (stop _ g).elim (distinct (Interval.free d) e).symm (asym (Interval.free d) e)
  by_contra ti
  obtain ⟨j, hj, ij, jt⟩ := C.via_active (k := t) hi (fun h => on (h ▸ hi))
    (fun it => absent (mem_hits.mpr ⟨i, hi, it, rfl⟩)) ti
  have hit : c j ∈ hits D p c t := mem_hits.mpr ⟨j, hj, jt, rfl⟩
  have ij' := (M.join i hi j hj (fun h => absent (h.symm ▸ hit))).mp ij
  exact (stop _ hit).elim (fun h => asym (Interval.free d) e (h ▸ ij'))
    (isQFree_no_tri le_rfl (Interval.free d) e ij')

omit M in
theorem placed_arc {t u : V} {a b : Label d} (ht : Placed D p c t a)
    (hu : Placed D p c u b) (tu : D t u) : a = b ∨ step a b := by
  by_cases eq : a = b
  · exact Or.inl eq
  right
  by_contra no
  have avoid (g) (hit : g ∈ hits D p c t) : ¬step b g := by
    obtain ⟨i, hi, it, e⟩ := mem_hits.mp hit
    subst g
    exact fun h => C.no_triangle it tu (hu.send _ hi h)
  have rev : ¬step b a := by
    by_cases on : t ∈ active p
    · intro h
      rw [← ht.fixed on] at h
      exact asym C.free tu (hu.send t on h)
    exact avoid _ (ht.last on)
  exact avoid _ ht.first (Far.to_start ⟨eq, no, rev⟩)

/-- The whole graph projects onto the same interval graph, allowing
arbitrary internal arcs and any subset of the allowed crossing arcs. -/
theorem project (hd : 0 < d) : ∃ f : V → Label d, Function.Surjective f ∧
    (∀ t ∈ active p, f t = c t) ∧ ∀ i j, D i j → f i = f j ∨ step (f i) (f j) := by
  choose f hf using place C M hd
  refine ⟨f, fun a => ?_, fun t ht => ((hf t).fixed ht).symm,
    fun i j h => placed_arc C (hf i) (hf j) h⟩
  obtain ⟨i, hi, eq⟩ := M.onto a
  exact ⟨i, ((hf i).fixed hi).symm.trans eq⟩

end ActiveInterval
end
end LeanCH.DirectCapstone.TiedNeighborhoods
