import checkpoints.direct_capstone.DirectCH.FocusBounds
import checkpoints.direct_capstone.DirectCH.WheelThree

/-! # A minimum outdegree forces expansion on every set of at least that size -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Focus
open Finset Separation Adaptive
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ}

/-- A set of at least r vertices cannot miss a large disjoint target.
No regularity or indegree assumption is needed. -/
theorem rectangle [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (order : Fintype.card V ≤ 3 * r) (rows : ∀ i, r ≤ (outN D i).card)
    {A B : Finset V} (large : r ≤ A.card) (dis : Disjoint A B)
    (no : ∀ i ∈ A, ∀ j ∈ B, ¬ D i j) :
    1267 * r + 400 * B.card < 600 * Fintype.card V := by
  classical
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq large
  let C := univ \ (S ∪ B)
  have sb := dis.mono_left sub
  have count : C.card + (r + B.card) = Fintype.card V := by
    rw [← card, ← card_union_of_disjoint sb, ← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  have select (i) : ∃ T : Finset V, T ⊆ outN D i ∧ T.card = r :=
    exists_subset_card_eq (rows i)
  choose T inside size using select
  let E i j := j ∈ T i
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (j ∈ T i))
  let w : V → ℝ := fun _ => 1 / r
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have exterior (i j) (e : E i j) : D i j := mem_outN.mp (inside i e)
  have reg (i) : outN E i = T i := by ext j; simp [outN,E]
  have measure (U : Finset V) : mass w U = (U.card : ℝ) / r := by
    simp [mass,w,div_eq_mul_inv]
  have F : Uniform E w := by
    refine ⟨isQFree_mono exterior hf, fun _ => one_div_pos.mpr rp,fun i => ?_⟩
    rw [reg,measure,size,div_self rp.ne']
  have P : Pool E w S C := by
    refine ⟨by rw [measure,card,div_self rp.ne'],?_,?_⟩
    · exact disjoint_left.mpr fun i hi hc => (mem_sdiff.mp hc).2 (mem_union_left _ hi)
    intro i hi j hj
    obtain ⟨ij,x⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim x
      (fun bj => no i (sub hi) j bj (exterior i j (mem_outN.mp ij)))⟩
  have tot : (∑ i, w i) = (Fintype.card V : ℝ) / r := by
    simpa only [card_univ,mass] using measure univ
  have lo : (∑ i, w i) ≤ 3 := by
    rw [tot,div_le_iff₀ rp]
    exact_mod_cast order
  have a := P.expansion F lo
  rw [tot,measure] at a
  unfold base at a
  field_simp at a
  have ct : (C.card : ℝ) + (r + (B.card : ℝ)) = Fintype.card V := by exact_mod_cast count
  have e : 1267 * (r : ℝ) + 400 * (B.card : ℝ) < 600 * (Fintype.card V : ℝ) := by
    linarith only [ct,a]
  exact_mod_cast e

theorem indegree [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (order : Fintype.card V ≤ 3 * r) (rows : ∀ i, r ≤ (outN D i).card) (i : V) :
    1267 * r + 400 * ((inN D i).card + 1) < 600 * Fintype.card V := by
  have irr := isQFree_irrefl (by decide : 1 ≤ 3) hf i
  have eq : (insert i (inN D i)).card = (inN D i).card + 1 :=
    card_insert_of_notMem fun h => irr (mem_inN.mp h)
  rw [← eq]
  apply rectangle hf hr order rows (rows i)
  · refine disjoint_left.mpr fun j h g => ?_
    have ij := mem_outN.mp h
    rcases mem_insert.mp g with e | e
    · exact irr (e ▸ ij)
    exact isQFree_asym (by decide) hf ij (mem_inN.mp e)
  intro j h k g jk
  have ij := mem_outN.mp h
  rcases mem_insert.mp g with e | e
  · exact isQFree_asym (by decide) hf ij (e ▸ jk)
  exact isQFree_no_tri le_rfl hf ij jk (mem_inN.mp e)

end
end LeanCH.DirectCapstone.PathPrune.Focus

namespace LeanCH.DirectCapstone
open Finset

theorem literal_CH3_of_missed_rectangle {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (size : n ≤ 3 * r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {A B : Finset (Fin n)} (large : r ≤ A.card) (dis : Disjoint A B)
    (no : ∀ i ∈ A, ∀ j ∈ B, ¬ chAdj G n i j)
    (wide : 600 * n ≤ 1267 * r + 400 * B.card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ hf rows
  have a := PathPrune.Focus.rectangle hf hr (by simpa using size) rows large dis no
  rw [Fintype.card_fin] at a
  exact a.not_ge wide

theorem literal_CH3_of_one_indegree {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (size : n ≤ 3 * r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (i : Fin n)
    (high : 600 * n ≤ 1267 * r + 400 * ((inN (chAdj G n) i).card + 1)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ hf rows
  have a := PathPrune.Focus.indegree hf hr (by simpa using size) rows i
  rw [Fintype.card_fin] at a
  exact a.not_ge high

end LeanCH.DirectCapstone
