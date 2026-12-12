import checkpoints.direct_capstone.DirectCH.SeymourCuts

/-! # The two simultaneous laws from one weak inequality

Orient D so that the positive base price p gives at least as much
mass to parents as to missing neighbors. The auxiliary construction on the reverse graph gives w balancing
outgoing and missing mass. For i in its support, every set of missing
targets whose intermediaries all have zero w-mass has twice its p-mass
available at the intermediaries.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.SeymourCuts
open Finset UnitLoads.Pressure TiedNeighborhoods SeymourDeletion
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {p w : V → ℝ}

structure Coupled (D : V → V → Prop) [DecidableRel D] (p w : V → ℝ) : Prop where
  free : IsQFree D 3
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  nn : ∀ i, 0 ≤ w i
  unit : ∑ i, w i = 1
  base : ∀ i, (∑ j ∈ holes D i, p j) ≤ ∑ j ∈ inN D i, p j
  left : ∀ i, 0 < w i → (∑ j ∈ inN D i, p j) = ∑ j ∈ holes D i, p j
  right : ∀ i, (∑ j ∈ outN D i, w j) = ∑ j ∈ holes D i, w j
  expand : Expanding (revAdj D) w
  supp : Supports (revAdj D) p w

lemma mass (hf : IsQFree D 3) (p : V → ℝ) (i : V) :
    (∑ j ∈ inN D i, p j) + (∑ j ∈ outN D i, p j) +
      (∑ j ∈ holes D i, p j) + p i = ∑ j, p j := by
  have eq : holes D i = missing D univ i := by ext j; simp [holes, and_comm]
  simpa only [eq, parents, children, inN, outN, mem_univ, ↓reduceIte] using
    split (S := univ) hf p i

/-- Use positivity of p to force equality in every row of the second
law, including rows outside its support. -/
theorem coupled_of_support (hf : IsQFree D 3) (pos : ∀ i, 0 < p i)
    (total : ∑ i, p i = 1)
    (left : ∀ i, (∑ j ∈ holes D i, p j) ≤ ∑ j ∈ inN D i, p j)
    (nn : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1) (supp : Supports (revAdj D) p w) :
    Coupled D p w := by
  have base : Base (revAdj D) p := by
    intro i
    rw [show holes (revAdj D) i = holes D i by ext j; simp [holes, revAdj, and_comm]]
    exact left i
  have ex := supp.expanding (isQFree_revAdj hf) pos base
  have q (i) := (ex.dual (isQFree_revAdj hf) nn unit).slack i
  have col (j : V) : (∑ i, p i * score D i j) =
      (∑ k ∈ inN D j, p k) - ∑ k ∈ holes D j, p k := by
    have h := score_load (revAdj D) p j
    rw [total] at h
    simp only [score_rev, mul_comm] at h
    refine h.trans ?_
    change p j + 2 * (∑ k ∈ inN D j, p k) + (∑ k ∈ outN D j, p k) - 1 = _
    linarith only [mass hf p j, total]
  have nonpos (i) : (∑ j, score D i j * w j) ≤ 0 := by
    rw [score_load, unit]
    have h : 0 ≤ 1 - (w i + (∑ j ∈ inN D i, w j) + 2 * ∑ j ∈ outN D i, w j) := q i
    linarith only [h]
  have eq : (∑ i, p i * (∑ j, score D i j * w j)) =
      ∑ j, ((∑ k ∈ inN D j, p k) - ∑ k ∈ holes D j, p k) * w j := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, col]
  have upper (i) (_ : i ∈ univ) := mul_nonpos_of_nonneg_of_nonpos (pos i).le (nonpos i)
  have lower (j) (_ : j ∈ univ) := mul_nonneg (sub_nonneg.mpr (left j)) (nn j)
  have zero := le_antisymm (sum_nonpos upper) (eq.symm ▸ sum_nonneg lower)
  refine ⟨hf, pos, total, nn, unit, left, ?_, ?_, ex, supp⟩
  · intro j hj
    have h := (sum_eq_zero_iff_of_nonneg lower).mp (eq.symm.trans zero) j (mem_univ j)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hj.ne')
  intro i
  have le := (sum_eq_zero_iff_of_nonpos upper).mp zero i (mem_univ _)
  have e := (mul_eq_zero.mp le).resolve_left (pos i).ne'
  rw [score_load] at e
  linarith only [mass hf w i, e]

theorem weak_coupled [Nonempty V] (hf : IsQFree D 3) (pos : ∀ i, 0 < p i)
    (total : ∑ i, p i = 1)
    (left : ∀ i, (∑ j ∈ holes D i, p j) ≤ ∑ j ∈ inN D i, p j) :
    ∃ w, Coupled D p w := by
  have base : Base (revAdj D) p := by
    intro i
    rw [show holes (revAdj D) i = holes D i by ext j; simp [holes, revAdj, and_comm]]
    exact left i
  obtain ⟨w, nn, unit, supp⟩ := supporting (isQFree_revAdj hf) pos base
  exact ⟨w, coupled_of_support hf pos total left nn unit supp⟩

theorem coupled [Nonempty V] (hf : IsQFree D 3) (pos : ∀ i, 0 < p i)
    (total : ∑ i, p i = 1)
    (left : ∀ i, p i + outgoing D p i + 2 * incoming D p i = 1) :
    ∃ w, Coupled D p w := by
  refine weak_coupled hf pos total fun i => ?_
  have h := left i
  unfold outgoing incoming at h
  linarith only [mass hf p i, total, h]

namespace Coupled

variable (C : Coupled D p w)
include C

/-- For an active i, charge twice the price of Z to its eligible
intermediate vertices U. It suffices that all of U have zero w-price. -/
theorem twice {i} (active : 0 < w i) (Z U : Finset V) (miss : Z ⊆ holes D i)
    (invisible : ∀ j ∈ U, w j = 0)
    (cover : ∀ j, D i j → ∀ z ∈ Z, D j z → j ∈ U) :
    2 * (∑ z ∈ Z, p z) ≤ ∑ j ∈ U, p j := by
  classical
  by_contra! bad
  let X := inN D i ∪ Z
  let L := insert i (outN D i \ U)
  let B := (holes D i \ Z) ∪ U
  have all (j : V) : j ∈ X ∨ j ∈ L ∨ j ∈ B := by
    by_cases g : D j i
    · exact Or.inl (mem_union_left _ (mem_inN.mpr g))
    by_cases z : j ∈ Z
    · exact Or.inl (mem_union_right _ z)
    by_cases u : j ∈ U
    · exact Or.inr (Or.inr (mem_union_right _ u))
    by_cases e : j = i
    · exact Or.inr (Or.inl (mem_insert.mpr (.inl e)))
    by_cases a : D i j
    · exact Or.inr (Or.inl (mem_insert.mpr (.inr (mem_sdiff.mpr ⟨mem_outN.mpr a, u⟩))))
    exact Or.inr (Or.inr (mem_union_left _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, e, a, g⟩, z⟩)))
  have dis : Disjoint X L := by
    refine disjoint_left.mpr fun j hx hl => ?_
    rcases mem_insert.mp hl with rfl | h
    · rcases mem_union.mp hx with e | z
      · exact no_self C.free _ (mem_inN.mp e)
      exact (mem_filter.mp (miss z)).2.1 rfl
    have e := mem_outN.mp (mem_sdiff.mp h).1
    rcases mem_union.mp hx with f | z
    · exact asym C.free e (mem_inN.mp f)
    exact (mem_filter.mp (miss z)).2.2.1 e
  have no (u) (hu : u ∈ X) (v) (hv : v ∈ L) : ¬ revAdj D u v := by
    intro back
    change D v u at back
    rcases mem_insert.mp hv with rfl | d
    · rcases mem_union.mp hu with e | z
      · exact asym C.free back (mem_inN.mp e)
      exact (mem_filter.mp (miss z)).2.2.1 back
    have a := mem_outN.mp (mem_sdiff.mp d).1
    rcases mem_union.mp hu with e | z
    · exact isQFree_no_tri le_rfl C.free a back (mem_inN.mp e)
    exact (mem_sdiff.mp d).2 (cover v a u z back)
  have pay : (∑ k ∈ B, p k) < ∑ k ∈ X, p k := by
    have sep : Disjoint (inN D i) Z := disjoint_left.mpr fun k a b =>
      (mem_filter.mp (miss b)).2.2.2 (mem_inN.mp a)
    have le : (∑ k ∈ B, p k) ≤ (∑ k ∈ holes D i \ Z, p k) + ∑ k ∈ U, p k :=
      (le_add_of_nonneg_right (sum_nonneg (s := (holes D i \ Z) ∩ U)
        (f := p) fun k _ => (C.pos k).le)).trans_eq sum_union_inter
    refine lt_of_le_of_lt le ?_
    rw [show X = inN D i ∪ Z from rfl, sum_union sep, C.left i active]
    linarith only [bad, sum_sdiff miss (f := p)]
  have sub : exits (revAdj D) X ⊆ B := by
    intro j hj
    obtain ⟨h, x, hx, a⟩ := mem_exits.mp hj
    exact ((all j).resolve_left h).resolve_left fun l => no x hx j l a
  have cut : Cut (revAdj D) p X L := ⟨dis, no, lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (C.pos j).le)) pay⟩
  have zero : ∑ j ∈ U, w j = 0 := sum_eq_zero invisible
  have rem : (∑ j ∈ outN D i \ U, w j) = ∑ j ∈ outN D i, w j :=
    sum_subset sdiff_subset (fun j hj miss => invisible _ (Classical.byContradiction
      (fun g => miss (mem_sdiff.mpr ⟨hj, g⟩))))
  have le : (∑ j ∈ B, w j) ≤ (∑ j ∈ holes D i \ Z, w j) + ∑ j ∈ U, w j :=
    (le_add_of_nonneg_right (sum_nonneg (s := (holes D i \ Z) ∩ U)
      (f := w) fun k _ => C.nn k)).trans_eq sum_union_inter
  have payw := (C.supp.opposite C.nn cut all).trans le
  have e : i ∉ outN D i \ U := fun h => no_self C.free _ (mem_outN.mp (mem_sdiff.mp h).1)
  rw [show L = insert i (outN D i \ U) from rfl, sum_insert e, rem, C.right, zero] at payw
  linarith only [payw, active, sum_le_sum_of_subset_of_nonneg
    (sdiff_subset (s := holes D i) (t := Z)) (fun k _ _ => C.nn k)]

end Coupled
end
end LeanCH.DirectCapstone.SeymourCuts
