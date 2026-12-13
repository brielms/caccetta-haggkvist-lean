import checkpoints.direct_capstone.DirectCH.RectangleLiteral

/-! # Charging every newly comparable incoming neighborhood after deletion -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Rectify
open Finset UnitLoads
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {q : ℕ} {U : Finset V}

/-- Give each old head j a set of retained parents. A common
successor in the retained graph pays the diagonal charge. Every
additional common successor pays the same charge. -/
theorem project (low : Below q (Fintype.card V)) (hf : IsQFree D q)
    (ne : U.Nonempty) (lt : U.card < Fintype.card V)
    (S : V → Finset V)
    (dest : ∀ j, ∃ k ∈ U, S j ⊆ inN D k) (x : V → ℝ) (nn : ∀ j, 0 ≤ x j) :
    ∃ i ∈ U, (∑ j ∈ univ.filter (fun j => S j ⊆ inN D i), x j) +
      (q : ℝ) * (∑ j ∈ univ.filter (fun j => i ∈ S j), x j) ≤ ∑ j, x j := by
  classical
  let _ : Nonempty U := ne.to_subtype
  let G (a b : U) := D b a
  have fg : IsQFree G q := isQFree_revAdj (isQFree_subtype hf (fun a => a ∈ U))
  have P := low U (by simpa using lt) G fg
  let A (j : V) := univ.filter fun i : U => S j ⊆ inN D i.val
  let B (j : V) := univ.filter fun i : U => i.val ∈ S j
  have hit (j) : (A j).Nonempty := by
    obtain ⟨k, hk, cap⟩ := dest j
    exact ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, cap⟩⟩
  have edge (j) (a) (ha : a ∈ A j) (b) (hb : b ∈ B j) : G a b :=
    show D b.val a.val from mem_inN.mp ((mem_filter.mp ha).2 (mem_filter.mp hb).2)
  by_contra! bad
  apply P.blocks A B hit edge x nn
  intro i
  have t := sub_pos.mpr (bad i.val i.property)
  rw [← total_gain] at t
  have same (j : V) : gain q (A j) (B j) i =
      gain q (univ.filter (fun j => S j ⊆ inN D i.val))
        (univ.filter (fun j => i.val ∈ S j)) j := by
    simp [gain, A, B]
  simp only [same, mul_comm (x _)]
  exact t

/-- All additional heads whose remaining parents already feed i. -/
def extras (D : V → V → Prop) [DecidableRel D] (a i : V) : Finset V :=
  univ.filter fun j => j ≠ a ∧ j ≠ i ∧ (inN D j).erase a ⊆ inN D i

/-- Whichever recipient b is chosen, a parent of the
deleted head misses b. The entire mass of the new inclusions is
paid for within the loss at that single parent. -/
theorem expose (low : Below q (Fintype.card V)) (hf : IsQFree D q)
    (x : V → ℝ) (nn : ∀ j, 0 ≤ x j)
    (strict : ∀ i, (∑ j, x j) < x i + (q : ℝ) * ∑ j ∈ outN D i, x j)
    (a b : V) (diff : b ≠ a) :
    ∃ i, i ≠ a ∧ D i a ∧ ¬D i b ∧
      (∑ j ∈ extras D a i, x j) +
        (x i + (q : ℝ) * (∑ j ∈ outN D i, x j) - ∑ j, x j) ≤ q * x a := by
  let U := univ.erase a
  let S (j : V) := (inN D j).erase a ∩ inN D (if j = a then b else j)
  have dest (j) : ∃ k ∈ U, S j ⊆ inN D k := by
    refine ⟨if j = a then b else j, mem_erase.mpr ⟨?_, mem_univ _⟩, inter_subset_right⟩
    split
    · exact diff
    · assumption
  obtain ⟨i, hi, cap⟩ := project low hf (U := U) ⟨b, mem_erase.mpr ⟨diff, mem_univ _⟩⟩
    (card_lt_univ_of_notMem (notMem_erase a univ)) S dest x nn
  have ia := (mem_erase.mp hi).1
  have single : i ∈ univ.filter (fun j => S j ⊆ inN D i) :=
    mem_filter.mpr ⟨mem_univ _, fun k hk => mem_of_mem_erase (mem_inter.mp hk).1⟩
  have lost : ¬outN D i ⊆ univ.filter (fun j => i ∈ S j) := by
    intro all
    have h := add_le_add (single_le_sum (fun j _ => nn j) single)
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg all (fun j _ _ => nn j))
        (Nat.cast_nonneg q))
    exact (strict i).not_ge (h.trans cap)
  have stay : (outN D i).erase a ⊆ univ.filter (fun j => i ∈ S j) := by
    intro j hj
    obtain ⟨ja, edge⟩ := mem_erase.mp hj
    simp [S, ia, ja, mem_inN, mem_outN.mp edge]
  have arc : D i a := by
    by_contra no
    exact lost fun j hj => stay (mem_erase.mpr
      ⟨fun e => no (e ▸ mem_outN.mp hj), hj⟩)
  have miss : ¬D i b := by
    intro ib
    apply lost
    intro j hj
    by_cases e : j = a
    · subst j
      simp [S, ia, mem_inN, arc, ib]
    exact stay (mem_erase.mpr ⟨e, hj⟩)
  have sub : insert i (extras D a i) ⊆ univ.filter (fun j => S j ⊆ inN D i) := by
    refine insert_subset single ?_
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, inter_subset_left.trans (mem_filter.mp hj).2.2.2⟩
  have h := (add_le_add (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nn j))
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg stay (fun j _ _ => nn j))
      (Nat.cast_nonneg q))).trans cap
  rw [sum_insert (by simp [extras]), sum_erase_eq_sub (mem_outN.mpr arc)] at h
  exact ⟨i, ia, arc, miss, by linarith only [h]⟩

/-- On every first shifted failure the conclusion holds with unit
slack on the row sums of the inverse. -/
theorem unit_exposure (F : ShiftFirst D q) (a b : V) (diff : b ≠ a) :
    let w := fun i => ∑ t, shiftInverse D q i t
    ∃ i, i ≠ a ∧ D i a ∧ ¬D i b ∧
      (∑ j ∈ extras D a i, w j) + 1 ≤ q * w a := by
  intro w
  let _ : Nonempty V := ⟨a⟩
  have nn (j) : 0 ≤ w j := sum_nonneg fun t _ => F.inverse_nonneg j t
  have strict (j) : (∑ i, w i) < w j + q * ∑ k ∈ outN D j, w k := by
    have h : w j + q * (∑ k ∈ outN D j, w k) - ∑ i, w i = 1 := F.row_sum j
    exact sub_pos.mp (h.symm ▸ zero_lt_one)
  obtain ⟨i, ne, edge, miss, cap⟩ := expose (shifted_children F) F.free w nn strict a b diff
  have h : w i + q * (∑ k ∈ outN D i, w k) - ∑ j, w j = 1 := F.row_sum i
  rw [h] at cap
  exact ⟨i, ne, edge, miss, cap⟩

end
end LeanCH.DirectCapstone.Rectify
