import checkpoints.graph_classes_20261130.NoOutFork

namespace LeanCH.BR.DominanceCycle
open Finset BRq2 BRq3 BRsub WeightedSD OutFork Closure.ShortestCycleWeights

/-- Moving to y retains every other outgoing head in the support. -/
def distinguished (D : CH.Digraph) (V : Finset ℕ) : CH.Digraph :=
  fun x y => D x y && decide (∀ z ∈ V, z ≠ y → D x z = true → D y z = true)

private theorem edge_spec {D V x y} (edge : distinguished D V x y = true) :
    D x y = true ∧ ∀ z ∈ V, z ≠ y → D x z = true → D y z = true := by
  simpa [distinguished] using edge

private def Reach (E : CH.Digraph) (V : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ k, Walk E V x y k

private theorem reach_trans {E V x y z} (p : Reach E V x y) (t : Reach E V y z) :
    Reach E V x z := by
  obtain ⟨_,h⟩ := p
  obtain ⟨_,j⟩ := t
  exact ⟨_,h.append j⟩

private noncomputable def component (E : CH.Digraph) (V : Finset ℕ) (a : ℕ) : Finset ℕ := by
  classical
  exact V.filter fun z => Reach E V a z ∧ Reach E V z a

private theorem mem_component {E V a z} :
    z ∈ component E V a ↔ z ∈ V ∧ Reach E V a z ∧ Reach E V z a := by
  classical
  exact mem_filter

/-- All intermediate vertices of a walk lie in the component if its
start is reachable from the root and its end can return there. -/
private theorem restrict_walk {E V a x y k} (p : Walk E V x y k)
    (front : Reach E V a x) (back : Reach E V y a) :
    Walk E (component E V a) x y k := by
  classical
  induction p with
  | refl => exact .refl _
  | @step x z y k zv arc tail ih =>
    have az : Reach E V a z := reach_trans front ⟨1,.step zv arc (.refl _)⟩
    have za : Reach E V z a := reach_trans ⟨k,tail⟩ back
    exact .step (mem_component.mpr ⟨zv,az,za⟩) arc (ih az back)

/-- A head outside the set of visited vertices is retained along the entire walk. -/
private theorem exterior_head {D V S u v z k} (p : Walk (distinguished D V) S u v k)
    (zv : z ∈ V) (outside : z ∉ S) (start : D u z = true) : D v z = true := by
  induction p with
  | refl => exact start
  | @step a b c k bs arc _ ih =>
    exact ih ((edge_spec arc).2 z zv (fun eq => outside (eq ▸ bs)) start)

/-- When one of two heads is reached, the first visit to either one
forces an arc between them. -/
private theorem compare_heads {D V S u v z k} (p : Walk (distinguished D V) S u v k)
    (vv : v ∈ V) (zv : z ∈ V) (ne : v ≠ z) (uv : D u v = true) (uz : D u z = true) :
    D v z = true ∨ D z v = true := by
  induction p with
  | refl => exact Or.inl uz
  | @step a b c k _ arc _ ih =>
    have retain := (edge_spec arc).2
    by_cases bv : b = c
    · subst b
      exact Or.inl (retain z zv ne.symm uz)
    by_cases bz : b = z
    · subst b
      exact Or.inr (retain c vv ne uv)
    exact ih vv ne (retain c vv (Ne.symm bv) uv) (retain z zv (Ne.symm bz) uz)

/-- A positive closed walk of distinguished arcs supplies a nontrivial
out-uniform component. Its induced digraph has no out-fork. -/
theorem closed_walk_component {q D V a k} (free : QFree D V q) (hq : 1 ≤ q)
    (positive : 0 < k) (closed : Walk (distinguished D V) V a a k) :
    ∃ S ⊆ V, 2 ≤ S.card ∧ OutUniform D V S ∧ NoOutFork D S := by
  classical
  let E := distinguished D V
  let S := component E V a
  have spec {x} : x ∈ S ↔ x ∈ V ∧ Reach E V a x ∧ Reach E V x a := mem_component
  have sub : S ⊆ V := filter_subset _ _
  have paths {x y} (xs : x ∈ S) (ys : y ∈ S) : ∃ j, Walk E S x y j := by
    have px := spec.mp xs
    have py := spec.mp ys
    obtain ⟨j,p⟩ := reach_trans px.2.2 py.2.1
    exact ⟨j,restrict_walk p px.2.1 py.2.2⟩
  have size : 2 ≤ S.card := by
    cases closed with
    | refl => omega
    | @step a b _ k bv edge tail =>
      have ab : a ≠ b := by
        rintro rfl
        exact loopfree free hq bv (edge_spec edge).1
      have av : a ∈ V := (tail.end_mem_or).resolve_left ab
      have aa : Reach E V a a := ⟨0,.refl _⟩
      exact one_lt_card.mpr ⟨a,spec.mpr ⟨av,aa,aa⟩,b,
        spec.mpr ⟨bv,⟨1,.step bv edge (.refl _)⟩,⟨k,tail⟩⟩,ab⟩
  refine ⟨S,sub,size,?_,?_⟩
  · intro x xs y ys z zv outside
    obtain ⟨_,forward⟩ := paths xs ys
    obtain ⟨_,backward⟩ := paths ys xs
    exact Bool.eq_iff_iff.mpr ⟨exterior_head forward zv outside,exterior_head backward zv outside⟩
  · intro x xs y ys z zs ne xy xz
    obtain ⟨_,p⟩ := paths xs ys
    exact compare_heads p (sub ys) (sub zs) ne xy xz

/-- Supplier on the actual strict model. The cutoff for the derived graph
is arbitrary, including cutoffs larger than the original q. -/
theorem model_acyclic {q budget} (X : Model q budget) (hq : 3 ≤ q) (cutoff : ℕ) :
    QFree (distinguished X.D X.V) X.V cutoff := by
  intro a k pos _ closed
  obtain ⟨S,sub,size,outside,inside⟩ := closed_walk_component X.free (by omega) pos closed
  by_cases full : S = X.V
  · exact OutFork.strict_model_has_outFork X hq (full ▸ inside)
  · exact X.prime S sub size full ⟨outside,outUniform_inUniform X.free X.sat sub outside⟩

#print axioms closed_walk_component
#print axioms model_acyclic

/-- From any marked vertex, follow retained-head moves to a row where
each successor misses a different head of that same row. -/
theorem model_terminal_from {q budget} (X : Model q budget) (hq : 3 ≤ q)
    {a : ℕ} (av : a ∈ X.V) : ∃ t ∈ X.V,
    (∃ k < X.V.card, Walk (distinguished X.D X.V) X.V a t k) ∧
    ∀ y ∈ outN X.D X.V t, ∃ z ∈ outN X.D X.V t, z ≠ y ∧ X.D y z ≠ true := by
  obtain ⟨t,tv,sink,path⟩ := BRq2.reach_sink_of_card (model_acyclic X hq X.V.card) le_rfl av
  refine ⟨t,tv,path,?_⟩
  intro y ym
  obtain ⟨yv,ty⟩ := mem_outN.mp ym
  by_contra! none
  apply sink y yv
  have retain : ∀ z ∈ X.V, z ≠ y → X.D t z = true → X.D y z = true :=
    fun z zv ne tz => none z (mem_outN.mpr ⟨zv,tz⟩) ne
  exact Bool.and_eq_true_iff.mpr ⟨ty,decide_eq_true_eq.mpr retain⟩

#print axioms model_terminal_from

/-- At this actual row, none of its successors covers all its other heads. -/
theorem model_terminal {q budget} (X : Model q budget) (hq : 3 ≤ q) :
    ∃ t ∈ X.V, ∀ y ∈ outN X.D X.V t, ∃ z ∈ outN X.D X.V t, z ≠ y ∧ X.D y z = false := by
  obtain ⟨a,av⟩ := X.live
  obtain ⟨t,tv,_,miss⟩ := model_terminal_from X hq av
  refine ⟨t,tv,?_⟩
  intro y ym
  obtain ⟨z,zm,ne,arc⟩ := miss y ym
  exact ⟨z,zm,ne,Bool.eq_false_iff.mpr arc⟩

#print axioms model_terminal

end LeanCH.BR.DominanceCycle
