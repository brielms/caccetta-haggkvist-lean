import checkpoints.direct_capstone.DirectCH.CubicFrame

/-! # Near completeness outside a selected set -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset Cost
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

private lemma uniform_floor {α ρ : ℝ} (bl : 342 / 1000 ≤ α) (bh : α ≤ 343 / 1000)
    (root : cubic α = 0) (hf : IsQFree D 3) (pos : ∀ i, 0 < w i)
    (total : (∑ i, w i) ≤ 1) (np : 0 ≤ ρ)
    (floor : ∀ i, α * (∑ j, w j) - ρ ≤ ∑ j ∈ outN D i, w j) :
    pairMass w (arrows D) ≤ α * (∑ i, w i) ^ 2 + ρ := by
  let f := α * (∑ j, w j) - ρ
  let c := 1 - α
  have ha : 0 < α := by linarith
  have hc : 0 ≤ c := by unfold c; linarith
  have nn (i) := (pos i).le
  let b (i) := (∑ j ∈ outN D i, w j) - f
  have budgeted (i : V) (U : Finset V) (su : U ⊆ outN D i) :
      c * (∑ j ∈ U, w j) ≤ (∑ k ∈ reached D i U, w k) + b i := by
    rcases U.eq_empty_or_nonempty with rfl | ne
    · have hb : 0 ≤ b i := sub_nonneg.mpr (floor i)
      simpa [reached] using hb
    obtain ⟨j, hj, small⟩ := child_row hf nn ha.le (by linarith) root.ge U ne
    unfold b c f
    linarith only [small, mul_pos ha (pos j), floor j, leave_mass hf nn su hj]
  have main := ratio hf nn hc budgeted
  have cost : budget w b = pairMass w (arrows D) - f * ∑ i, w i := by
    rw [arc_rows, budget]
    simp only [b, mul_sub, sum_sub_distrib, ← sum_mul, mul_comm f]
  rw [cost] at main

  have bound : 1 ≤ c + c ^ 2 := by
    have lo : 65 / 100 ≤ c := by unfold c; linarith
    nlinarith
  by_contra! bad
  have step := mul_lt_mul_of_pos_left bad (show 0 < c + c ^ 2 by linarith)
  have e : 2 * c * α + (1 + c ^ 2) * 2 * α = 1 + c ^ 2 := by
    unfold c
    unfold cubic at root
    linarith only [root]
  have base := mul_le_mul_of_nonneg_left (pair_square hf w).le
    (show 0 ≤ 1 + c ^ 2 by positivity)
  have js : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold f at main
  linarith only [main, base, step, mul_le_mul_of_nonneg_right total np,
    mul_le_mul_of_nonneg_right bound np, congrArg (fun x => x * (∑ i, w i) ^ 2) e,
    mul_nonneg (show 0 ≤ 1 + c ^ 2 by positivity) js]

theorem area (F : Frame D w b δ d) (sel : Selected F T) : Area F T := by
  intro a
  let S := T a
  let C := extSet D T a
  let r := mass w S
  have ns : 0 ≤ r := sum_nonneg fun i _ => F.nn i
  have ts : r ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => F.nn i)).trans F.total.le
  have ce : mass w C ≤ d - r + ((1 - b) * r + δ ^ 6) := by
    have dis : Disjoint (outN D a \ S) (reached D a S) := by
      apply disjoint_left.mpr
      intro i hi h
      exact (mem_gaps.mp (reach_mem.mp h).1).2.1 (mem_outN.mp (mem_sdiff.mp hi).1)
    change (∑ j ∈ (outN D a \ S) ∪ reached D a S, w j) ≤ _
    rw [sum_union dis]
    have sd := sum_sdiff (f := w) (show S ⊆ outN D a from sel.sub a)
    rw [eq_sub_iff_add_eq.mpr sd]
    exact add_le_add (sub_le_sub (F.reg a).le (le_refl r)) (sel.upper a)
  have row (i) (hi : i ∈ S) :
      d + mass w (C \ outN D i) ≤ mass w (outN D i ∩ S) + mass w C := by
    have sub : outN D i \ S ⊆ C := by
      intro j hj
      obtain ⟨ij, nj⟩ := mem_sdiff.mp hj
      by_cases aj : j ∈ outN D a
      · exact mem_union_left _ (mem_sdiff.mpr ⟨aj, nj⟩)
      have x := mem_outN.mp (sel.sub a hi)
      have y := mem_outN.mp ij
      refine mem_union_right _ (reach_mem.mpr ⟨mem_gaps.mpr ⟨?_, fun h => aj
        (mem_outN.mpr h), isQFree_no_tri le_rfl F.free x y⟩, i, hi, y⟩)
      intro eq
      subst j
      exact isQFree_asym (by decide) F.free x y
    have inc : outN D i \ S ⊆ C ∩ outN D i :=
      fun j h => mem_inter.mpr ⟨sub h, (mem_sdiff.mp h).1⟩
    have bnd := sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => F.nn j)
    have eq := F.reg i
    unfold mass at eq ⊢
    linarith only [eq, bnd, sum_inter_add_sum_sdiff (outN D i) S w,
      sum_inter_add_sum_sdiff C (outN D i) w]
  let R := fun i j : S => D i.1 j.1
  have child (i : S) : (∑ k ∈ outN R i, w k.1) = ∑ k ∈ outN D i.1 ∩ S, w k := by
    refine sum_bij (fun k _ => k.1) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_ (fun _ _ => rfl)
    · intro k hk
      have e := mem_outN.mp hk
      exact mem_inter.mpr ⟨mem_outN.mpr e, k.2⟩
    intro k hk
    obtain ⟨ik, kt⟩ := mem_inter.mp hk
    have e := mem_outN.mp ik
    exact ⟨⟨k, kt⟩, mem_outN.mpr e, rfl⟩

  have free : IsQFree R 3 := isQFree_subtype F.free (· ∈ S)
  have q : 0 ≤ δ ^ 6 := by positivity
  have up := uniform_floor (w := fun j : S => w j) F.blo F.bhi F.root free
    (fun i => F.pos i) (by rw [sum_coe_sort S w]; exact ts) q (by
      intro i
      rw [child i, sum_coe_sort S w]
      have miss : 0 ≤ mass w (C \ outN D i) := sum_nonneg fun j _ => F.nn j
      change b * r - δ ^ 6 ≤ mass w (outN D i ∩ S)
      linarith only [miss, ce, row i i.property])
  rw [arc_rows, sum_coe_sort S w] at up
  simp_rw [child] at up
  rw [sum_coe_sort S (fun i => w i * ∑ j ∈ outN D i ∩ S, w j)] at up
  have tot := sum_le_sum (s := S) (fun i hi => mul_le_mul_of_nonneg_left (row i hi) (F.nn i))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at tot
  change (∑ i ∈ S, w i * mass w (C \ outN D i)) ≤ _
  change (∑ i ∈ S, w i * mass w (outN D i ∩ S)) ≤ b * r ^ 2 + δ ^ 6 at up
  change r * d + _ ≤ _ + r * mass w C at tot
  linarith only [up, tot, mul_le_mul_of_nonneg_left ce ns, mul_le_mul_of_nonneg_right ts q, q]

end
end LeanCH.DirectCapstone.PathPrune.Separation
