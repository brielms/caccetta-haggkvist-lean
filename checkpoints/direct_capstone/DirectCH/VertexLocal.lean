import checkpoints.direct_capstone.DirectCH.VertexPivot

/-! # A replacement from one nonedge and an optional omitted parent -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {u v y d : V → ℝ}
    {i j a : V} {t : ℝ}

/-- Taking a = i makes no omission in a loopless graph. -/
def parents (D : V → V → Prop) [DecidableRel D] (i j a : V) :=
  insert j ((inN D i).erase a)

/-- At the first zero it suffices to cover the intermediates from i to j.
If j itself disappears, none of them need to be covered. -/
def Local (D : V → V → Prop) [DecidableRel D] (u v : V → ℝ) : Prop :=
  ∃ i j a, i ≠ j ∧ ¬ D i j ∧ ¬ D j i ∧
    1 < 3 * (∑ k ∈ parents D i j a, v k) ∧
    ∃ (d : V → ℝ) (t : ℝ), Response D (parents D i j a) d ∧
      0 < t ∧ (∀ k, 0 ≤ remain u d t k) ∧ (∃ k, remain u d t k = 0) ∧
      (remain u d t j = 0 ∨
        3 * (∑ k ∈ outN D i ∩ inN D j, remain u d t k) ≤ t + 2 * remain u d t i)

private theorem cover (hf : IsQFree D 3) (ne : i ≠ j) (miss : ¬D i j)
    (nn : ∀ k, 0 ≤ y k) (tp : 0 < t) (eq : load D y i = 1)
    (sub : need D y ⊆ parents D i j a)
    (low : y j = 0 ∨ 3 * (∑ k ∈ outN D i ∩ inN D j, y k) ≤ t + 2 * y i) :
    1 ≤ t + 3 * ∑ k ∈ room D y, y k := by
  let X := insert i (outN D i)
  let Z := if y j = 0 then ∅ else outN D i ∩ inN D j
  have xi : i ∉ outN D i := fun e => isQFree_irrefl (by decide) hf i (mem_outN.mp e)
  have bound : 3 * (∑ k ∈ Z, y k) ≤ t + 2 * y i := by
    unfold Z
    split
    · simp only [sum_empty,mul_zero]
      linarith only [tp,nn i]
    next h => exact low.resolve_left h
  have avoid (k) (h : k ∈ X) (off : k ∉ Z) (p : 0 < y k) : k ∈ room D y := by
    have alt (l) (hl : l ∈ need D y) : l = j ∨ D l i := by
      rcases mem_insert.mp (sub hl) with e | e
      · exact .inl e
      exact .inr (mem_inN.mp (mem_erase.mp e).2)
    refine mem_filter.mpr ⟨mem_univ _,p,?_,?_⟩
    · intro hk
      rcases alt k hk with rfl | ki
      · exact (mem_insert.mp h).elim (Ne.symm ne) (fun e => miss (mem_outN.mp e))
      rcases mem_insert.mp h with rfl | ik
      · exact isQFree_irrefl (by decide) hf _ ki
      exact isQFree_asym (by decide) hf (mem_outN.mp ik) ki
    intro l hl e
    rcases alt l hl with rfl | li
    · have live := (mem_filter.mp hl).2.1
      apply off
      rw [show Z = outN D i ∩ inN D l from ite_eq_right live.ne']
      exact mem_inter.mpr ⟨(mem_insert.mp h).resolve_left (by rintro rfl; exact miss e),
        mem_inN.mpr e⟩
    rcases mem_insert.mp h with rfl | ik
    · exact isQFree_asym (by decide) hf e li
    exact isQFree_no_tri le_rfl hf (mem_outN.mp ik) e li
  have incl : X.filter (fun k => 0 < y k) ⊆ room D y ∪ Z := by
    intro k hk
    obtain ⟨h,p⟩ := mem_filter.mp hk
    exact mem_union.mpr (or_iff_not_imp_right.mpr fun off => avoid k h off p)
  have price : (∑ k ∈ X.filter (fun k => 0 < y k), y k) = y i + ∑ k ∈ outN D i, y k := by
    rw [sum_subset (filter_subset _ _) (fun k h no =>
      le_antisymm (le_of_not_gt fun p => no (mem_filter.mpr ⟨h,p⟩)) (nn k))]
    exact sum_insert xi
  have cost := sum_le_sum_of_subset_of_nonneg incl (fun k _ _ => nn k)
  rw [price] at cost
  have paid : (∑ k ∈ room D y ∪ Z, y k) + (∑ k ∈ room D y ∩ Z, y k) =
      (∑ k ∈ room D y, y k) + ∑ k ∈ Z, y k := sum_union_inter
  have overlap := sum_nonneg (s := room D y ∩ Z) (fun k _ => nn k)
  unfold load at eq
  linarith only [cost,paid,overlap,bound,eq]

theorem Local.pivot (p : Local D u v) (hf : IsQFree D 3)
    (flat : ∀ k, load D u k = 1) : Pivot D u v := by
  obtain ⟨i,j,a,ne,miss,_,hi,d,t,h,tp,nn,z,b⟩ := p
  refine ⟨parents D i j a,d,t,h,hi,tp,nn,z,?_⟩
  have scale (k) : load D (remain u d t) k = 1 - t * (if k ∈ parents D i j a then 3 else 0) := by
    rw [← h k, ← flat k]
    simp only [load,remain,sum_sub_distrib,← mul_sum]
    ring
  have off : i ∉ parents D i j a := fun e => (mem_insert.mp e).elim ne
    (fun g => isQFree_irrefl (by decide) hf _ (mem_inN.mp (mem_erase.mp g).2))
  refine cover (a := a) hf ne miss nn tp (by rw [scale,ite_eq_right off]; ring) ?_ b
  intro k hk
  by_contra no
  have bad := (mem_filter.mp hk).2.2
  rw [scale,ite_eq_right no,mul_zero,sub_zero] at bad
  exact lt_irrefl _ bad

end
end LeanCH.DirectCapstone.VertexExchange

namespace LeanCH.DirectCapstone
open VertexExchange TiedNeighborhoods

/-- There are at most m³ candidate triples in each orientation.
For each qualifying triple the response and its first zero are unique. -/
theorem literal_CH3_of_nonedge_pivot
    (test : ∀ m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → Prime D →
      ∀ u v, FlatPair D u v →
        Local D u v ∨ Local (revAdj D) v u ∨
        (∃ p, SharedPayment.Law p ∧ 0 ≤ SharedPayment.margin D p u) ∨
        (∃ p, SharedPayment.Law p ∧ 0 ≤ SharedPayment.margin (revAdj D) p v)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_vertex_pivot
  intro m hm D _ hf sat prime u v pair
  rcases test m hm D hf sat prime u v pair with p | p | p | p
  · exact .inl (.inl (p.pivot hf pair.1.2))
  · exact .inr (.inl (p.pivot (isQFree_revAdj hf) pair.2.1.2))
  · exact .inl (.inr p)
  exact .inr (.inr p)

end LeanCH.DirectCapstone
