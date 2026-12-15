import checkpoints.direct_capstone.DirectCH.GapOrders

/-! # A literal cycle test from the list of local minimum degree bounds -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


variable {m : ℕ} {e : V → ℕ}

/-- Row i is allowed its own bound on the minimum outdegree in every
nonempty induced subgraph of that outgoing neighborhood. -/
def Local (D : V → V → Prop) [DecidableRel D] (e : V → ℕ) : Prop :=
  ∀ i, ∀ T ⊆ outN D i, T.Nonempty → ∃ j ∈ T, (outN D j ∩ T).card ≤ e i

/-- Trimming works even when the original rows have different sizes. -/
theorem Local.trim (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (loc : Local D e) :
    ∃ E : V → V → Prop, ∃ _ : DecidableRel E, IsQFree E 3 ∧
      (∀ i, (outN E i).card = r) ∧ RowCaps E e := by
  choose F sub size using fun i => exists_subset_card_eq (deg i)
  let E i j := j ∈ F i
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (j ∈ F i))
  have row (i) : outN E i = F i := by ext; simp [outN,E]
  have inc (i) : outN E i ⊆ outN D i := (row i).subset.trans (sub i)
  have free : IsQFree E 3 := isQFree_mono
    (fun i j a => mem_outN.mp (inc i (mem_outN.mpr a))) hf
  have reg (i) : (outN E i).card = r := by rw [row,size]
  refine ⟨E,_,free,reg,?_⟩
  intro i T st
  rcases T.eq_empty_or_nonempty with emp | ne
  · simp [emp]
  obtain ⟨j,hj,low⟩ := loc i T (st.trans (inc i)) ne
  have a := leave_mass free (fun _ => zero_le_one) st hj
  simp only [sum_const,nsmul_eq_mul,mul_one,reg] at a
  have le := (card_le_card (inter_subset_inter (inc j) (Subset.refl T))).trans low
  have aux : (T.card : ℝ) ≤ (reached E i T).card + (e i : ℝ) := by
    linarith only [a,show ((outN E j ∩ T).card : ℝ) ≤ e i by exact_mod_cast le]
  exact_mod_cast aux

/-- The two tests can use a common relative bound or a better one
coming from small integer absolute shortfalls. -/
def Paid (n r : ℕ) (e : V → ℕ) : Prop :=
  1000000 * n * n + 342699 * (∑ i, e i) < 1000000 * n * (1 + 3 * r) ∨
  ∃ m ≤ 15, (∀ i, e i ≤ m) ∧
    (3 * m + 1) * n * n + m * (∑ i, e i) < (3 * m + 1) * n * (1 + 3 * r)

theorem RowCaps.exclude (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (caps : RowCaps D e) (good : Paid (Fintype.card V) r e) : False := by
  rcases good with h | ⟨m,sm,up,h⟩
  · exact h.not_ge (mean hf reg caps (by decide) (common hf reg))
  exact h.not_ge (mean hf reg caps (by omega) (capped hf reg caps up sm))

omit [DecidableEq V] in
theorem three [Nonempty V] (size : Fintype.card V ≤ 3 * r) :
    Paid (Fintype.card V) r (fun _ : V => 3) := by
  refine Or.inr ⟨3,by decide,fun _ => le_rfl,?_⟩
  rw [sum_const,card_univ,smul_eq_mul]
  have big := Nat.mul_le_mul_left (Fintype.card V) size
  linarith only [big,Fintype.card_pos (α := V)]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall

namespace LeanCH.DirectCapstone
open Finset SquareLift.Shortfall

/-- An arbitrary selection of r exits per vertex is sufficient. -/
theorem literal_CH3_of_gap_caps {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    {e : Fin n → ℕ} (caps : RowCaps D e) (good : Paid n r e) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ free _
  exact caps.exclude (isQFree_mono sub free) reg (by simpa using good)

theorem literal_CH3_of_local_degree_list {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {e : Fin n → ℕ} (loc : Local (chAdj G n) e) (good : Paid n r e) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ free rows
  obtain ⟨E,_,hf,reg,caps⟩ := loc.trim free rows
  exact caps.exclude hf reg (by simpa using good)

theorem literal_CH3_of_local_three {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (loc : ∀ i, ∀ T ⊆ outN (chAdj G n) i, T.Nonempty →
      ∃ j ∈ T, (outN (chAdj G n) j ∩ T).card ≤ 3) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply literal_CH3_of_local_degree_list hn hr loop deg (e := fun _ => 3) loc
  simpa using three (V := Fin n) (r := r) (by simpa using size)

end LeanCH.DirectCapstone
