import checkpoints.direct_capstone.DirectCH.ContactBlock

/-! # Existence of an interval block on a strong set

Use the reverse contact projection on the induced graph. In each
class, a weighted Seymour witness compares the mass of the allowed
exterior targets to that of the far classes. Equality round the cycle
forces every class to have the same mass. A vertex missing one entire
allowed class would lose that mass as well as its own positive weight.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {S : Finset V} {d : ℕ} {g : V → Label d}

omit [DecidableRel D] in
private lemma strong_rev_cell
    (strong : ∀ T : Finset V, T.Nonempty → T ⊂ S → ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ D i j) :
    StronglyConnected (revAdj (fun i j : S => D i j)) := by
  classical
  intro x y
  let G := revAdj (fun i j : S => D i j)
  let T := S.filter fun i => ∃ hi : i ∈ S, ∃ n, hasWalk G n ⟨i, hi⟩ y
  have ne : T.Nonempty := ⟨y, mem_filter.mpr ⟨y.property, y.property, 0, rfl⟩⟩
  have eq : S ⊆ T := by
    by_contra miss
    obtain ⟨i, hi, j, hj, off, e⟩ := strong T ne ⟨filter_subset _ _, miss⟩
    obtain ⟨_, h, n, walk⟩ := mem_filter.mp hi
    exact off (mem_filter.mpr ⟨hj, hj, n+1, ⟨i, h⟩, e, walk⟩)
  obtain ⟨_, _, n, walk⟩ := mem_filter.mp (eq x.property)
  exact ⟨n, walk⟩

private lemma induced_base
    (base : ∀ i ∈ S, (∑ j ∈ missing D S i, w j) ≤ ∑ j ∈ children D S i, w j) :
    Base (fun i j : S => D i j) (fun i => w i) := by
  intro i
  let G (x y : S) := D x y
  have out : (∑ j ∈ outN G i, w j) = ∑ j ∈ children D S i, w j := by
    rw [outN, children, sum_filter, sum_filter, sum_coe_sort S (fun j => if D i j then w j else 0)]
  have miss : (∑ j ∈ holes G i, w j) = ∑ j ∈ missing D S i, w j := by
    rw [holes, missing, sum_filter, sum_filter, ← sum_coe_sort S (fun j =>
      if j ≠ i.val ∧ ¬D j i ∧ ¬D i j then w j else 0)]
    refine sum_congr rfl fun j _ => ?_
    exact if_congr (by simp only [G, ne_eq, Subtype.ext_iff, and_comm]) rfl rfl
  exact miss.trans_le ((base i i.property).trans_eq out.symm)

/-- A projection of the reverse relation, on the original vertex
type and constrained only on the prescribed set. -/
theorem block_projection (many : 2 ≤ S.card) (hf : IsQFree D 3)
    (strong : ∀ T : Finset V, T.Nonempty → T ⊂ S → ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ D i j)
    (pos : ∀ i ∈ S, 0 < w i)
    (base : ∀ i ∈ S, (∑ j ∈ missing D S i, w j) ≤ ∑ j ∈ children D S i, w j) :
    ∃ (d : ℕ) (g : V → Label d), 0 < d ∧ (∀ a, (cell S g a).Nonempty) ∧
      ∀ x ∈ S, ∀ y ∈ S, D x y → g x ≠ g y → step (g y) (g x) := by
  let G (i j : S) := D i j
  have size : 2 ≤ Fintype.card S := by rwa [Fintype.card_coe]
  let _ : Nonempty S := (card_pos.mp (lt_of_lt_of_le (by decide) many)).to_subtype
  obtain ⟨p, q, C⟩ := coupled_reverse (D := G) (isQFree_subtype hf (fun i => i ∈ S))
    (w := fun i => w i) (fun i => pos i i.property) (induced_base base)
  have T := tree_of_smaller C (classified _)
  obtain ⟨d, f, P⟩ := T.projection C size (strong_rev_cell strong) (root C)
  let g (i : V) := if hi : i ∈ S then f ⟨i, hi⟩ else 0
  have keep (i : V) (hi : i ∈ S) : g i = f ⟨i, hi⟩ := dite_eq_left hi
  refine ⟨d, g, P.hd, fun a => ?_, fun x hx y hy e ne => ?_⟩
  · obtain ⟨i, hi⟩ := P.onto a
    exact ⟨i, mem_filter.mpr ⟨i.property, (keep i i.property).trans hi⟩⟩
  rw [keep x hx, keep y hy] at ne ⊢
  exact P.send (x := ⟨y, hy⟩) (y := ⟨x, hx⟩) e ne.symm

private def band (S : Finset V) (g : V → Label d) (a : Label d) :=
  S.filter fun j => step (g j) a

omit [DecidableEq V] in
private lemma band_sep (S : Finset V) (g : V → Label d) (a : Label d) :
    Disjoint (cell S g a) (band S g a) := by
  refine disjoint_left.mpr fun j hj h => ?_
  have e : step (g j) a := (mem_filter.mp h).2
  rw [(mem_filter.mp hj).2] at e
  exact no_self (Interval.free d) _ e

section ProjectedRows
variable (hd : 0 < d)
    (send : ∀ x ∈ S, ∀ y ∈ S, D x y → g x ≠ g y → step (g y) (g x))
    (pos : ∀ i ∈ S, 0 < w i)
    (base : ∀ i ∈ S, (∑ j ∈ missing D S i, w j) ≤ ∑ j ∈ children D S i, w j)

include send in
private lemma upper_set {a : Label d} {i} (hi : i ∈ cell S g a) :
    children D S i ⊆ children D (cell S g a) i ∪ band S g a := by
  intro j hj
  obtain ⟨sj, ij⟩ := mem_children.mp hj
  obtain ⟨si, eq⟩ := mem_filter.mp hi
  by_cases h : g j = a
  · exact mem_union_left _ (mem_children.mpr ⟨mem_filter.mpr ⟨sj, h⟩, ij⟩)
  have e := send i si j sj ij (by rw [eq]; exact Ne.symm h)
  rw [eq] at e
  exact mem_union_right _ (mem_filter.mpr ⟨sj, e⟩)

include hd send pos base

private lemma lower_window {a : Label d} {i} (hi : i ∈ cell S g a) :
    (∑ j ∈ missing D (cell S g a) i, w j) + (∑ j ∈ band S g (start a), w j) ≤
      ∑ j ∈ children D S i, w j := by
  obtain ⟨si, eq⟩ := mem_filter.mp hi
  have sep : Disjoint (cell S g a) (band S g (start a)) := by
    refine disjoint_left.mpr fun j hj h => ?_
    exact ((before_start hd a (g j)).mp (mem_filter.mp h).2).1 (mem_filter.mp hj).2
  have sub : missing D (cell S g a) i ∪ band S g (start a) ⊆ missing D S i := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · obtain ⟨mem, rest⟩ := mem_missing.mp h
      exact mem_missing.mpr ⟨(mem_filter.mp mem).1, rest⟩
    obtain ⟨sj, stepj⟩ := mem_filter.mp h
    have far := (before_start hd a (g j)).mp stepj
    rw [← eq] at far
    exact mem_missing.mpr ⟨sj, fun e => far.1 (congrArg g e),
      fun e => far.2.2 (send j sj i si e far.1),
      fun e => far.2.1 (send i si j sj e far.1.symm)⟩
  rw [← sum_union (sep.mono_left (show missing D (cell S g a) i ⊆ cell S g a from filter_subset _ _))]
  exact (sum_le_sum_of_subset_of_nonneg sub
    (fun j hj _ => (pos j (mem_missing.mp hj).1).le)).trans (base i si)

private lemma constant_band (hf : IsQFree D 3) (onto : ∀ a, (cell S g a).Nonempty) :
    ∀ a b, (∑ j ∈ band S g a, w j) = ∑ j ∈ band S g b, w j := by
  refine IntervalOn.window_constant hd (fun a => ∑ j ∈ band S g a, w j) fun a => ?_
  obtain ⟨i, hi, le⟩ := ActiveInterval.reverse_witness (p := w) (isQFree_revAdj hf)
    _ (onto a) (fun j hj => pos j (mem_filter.mp hj).1)
  rw [show missing (revAdj D) (cell S g a) i = missing D (cell S g a) i by
    ext j; simp [revAdj, and_comm]] at le
  change (∑ j ∈ children D (cell S g a) i, w j) ≤ _ at le
  have high := sum_le_sum_of_subset_of_nonneg (f := w) (upper_set send hi) (by
    intro j hj _
    rcases mem_union.mp hj with h | h
    · exact (pos j (mem_filter.mp (mem_children.mp h).1).1).le
    exact (pos j (mem_filter.mp h).1).le)
  rw [sum_union ((band_sep S g a).mono_left
    (show children D (cell S g a) i ⊆ cell S g a from filter_subset _ _))] at high
  linarith only [high, le, lower_window hd send pos base hi]

end ProjectedRows

private lemma flip (a b : Label d) : step a b ↔ step (-b) (-a) := by
  have f (x y : Label d) : step x y ↔ 0 < offset x y ∧ offset x y ≤ d := by
    rw [offset_step x, offset_zero.mpr (rfl : x = x)]
    omega
  rw [f, f]
  simp only [offset, neg_sub_neg]

/-- An equal-mass block exists on any nontrivial strong set carrying
a positive weighting with the weak outgoing inequalities. -/
theorem exists_block (many : 2 ≤ S.card) (hf : IsQFree D 3)
    (strong : ∀ T : Finset V, T.Nonempty → T ⊂ S → ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ D i j)
    (pos : ∀ i ∈ S, 0 < w i)
    (base : ∀ i ∈ S, (∑ j ∈ missing D S i, w j) ≤ ∑ j ∈ children D S i, w j) :
    ∃ (d : ℕ) (f : V → Label d) (m : ℝ), Block D w S f m := by
  obtain ⟨d, g, hd, onto, send⟩ := block_projection many hf strong pos base
  let f (i : V) := -g i
  have changeCell (a : Label d) : cell S f a = cell S g (-a) := by
    ext i
    simp only [cell, mem_filter, f, neg_eq_iff_eq_neg]
  have eq := constant_band hd send pos base hf onto
  have total (a : Label d) :
      (∑ j ∈ cell S g a, w j) + (∑ j ∈ band S g a, w j) +
        (∑ j ∈ band S g (start a), w j) +
        (∑ j ∈ band S g (start (start a)), w j) = ∑ j ∈ S, w j := by
    simp only [cell, band, sum_filter, ← sum_add_distrib, before_twice hd, before_start hd]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : g j = a
    · simp [e, Far, no_self (Interval.free d)]
    by_cases k : step (g j) a
    · simp [e, k, Far, asym (Interval.free d) k]
    by_cases h : step a (g j) <;> simp [e, k, h, Far]
  have mass (a : Label d) : (∑ j ∈ cell S g a, w j) = ∑ j ∈ cell S g 0, w j := by
    linarith only [total a, total 0, eq a 0, eq (start a) (start 0),
      eq (start (start a)) (start (start 0))]
  refine ⟨d, f, _, hd, sum_pos (fun j hj => pos j (mem_filter.mp hj).1) (onto 0), pos,
    fun a => by rw [changeCell]; exact onto _, fun a => by rw [changeCell]; exact mass _,
    fun x hx y hy xy ne => (flip _ _).mp (send x hx y hy xy
      (fun e => ne (congrArg Neg.neg e))), ?_⟩
  intro x hx b e
  rw [changeCell]
  have good : step (-b) (g x) := by
    have h := (flip _ _).mp e
    simpa only [f, neg_neg] using h
  by_contra! none
  let U := cell S g (g x) ∪ band S g (g x)
  have own : x ∈ cell S g (g x) := mem_filter.mpr ⟨hx, rfl⟩
  have int : cell S g (-b) ⊆ band S g (g x) := by
    intro j hj
    obtain ⟨sj, h⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨sj, by rw [h]; exact good⟩
  have sep : Disjoint (insert x (children D S x)) (cell S g (-b)) := by
    refine disjoint_left.mpr fun j h hj => ?_
    rcases mem_insert.mp h with rfl | hit
    · exact disjoint_left.mp (band_sep S g (g j)) own (int hj)
    exact none j hj (mem_children.mp hit).2
  have stay : insert x (children D S x) ∪ cell S g (-b) ⊆ U :=
    union_subset (insert_subset (mem_union_left _ own)
      ((upper_set send own).trans (union_subset_union (filter_subset _ _) (Subset.refl _))))
      (int.trans subset_union_right)
  have sub : U ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have high := sum_le_sum_of_subset_of_nonneg (f := w) stay (fun j hj _ => (pos j (sub hj)).le)
  rw [sum_union sep, sum_insert (fun h => no_self hf x (mem_children.mp h).2),
    mass, show U = cell S g (g x) ∪ band S g (g x) from rfl, sum_union (band_sep S g (g x)),
    mass (g x)] at high
  have low := lower_window hd send pos base own
  have nn := sum_nonneg (s := missing D (cell S g (g x)) x) (f := w) fun j hj =>
    (pos j (mem_filter.mp (mem_missing.mp hj).1).1).le
  rw [eq (start (g x)) (g x)] at low
  rw [add_comm (∑ j ∈ cell S g 0, w j)] at high
  have ub : w x + (∑ j ∈ children D S x, w j) ≤ ∑ j ∈ band S g (g x), w j :=
    le_of_add_le_add_right high
  exact (lt_add_of_pos_left _ (pos x hx)).not_ge (ub.trans ((le_add_of_nonneg_left nn).trans low))

end
end LeanCH.DirectCapstone.Contact
