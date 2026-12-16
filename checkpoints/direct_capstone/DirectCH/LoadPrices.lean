import checkpoints.direct_capstone.DirectCH.LoadCut

/-! # Charging only the shortfall at the local minimum -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D] {S : Finset V} {w : V → ℝ}

def low (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) (i : V) :=
  (insert i (S.filter (D i))).inf' (insert_nonempty ..) (score D w S)

omit [Fintype V] in
private theorem low_local (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) :
    Local D w S (low D w S) := by
  intro i _ j hj link
  apply inf'_le
  exact mem_insert.mpr (link.imp Eq.symm (fun g => mem_filter.mpr ⟨hj,g⟩))

omit [Fintype V] in
private theorem low_top {m : V → ℝ} (rows : Local D w S m) (i : V) (hi : i ∈ S) :
    m i ≤ low D w S i := by
  apply le_inf'
  intro j hj
  rcases mem_insert.mp hj with eq | h
  · subst j
    exact rows i hi i hi (.inl rfl)
  exact rows i hi j (mem_filter.mp h).1 (.inr (mem_filter.mp h).2)

def due (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V)
    (p : V → V) (h : V → ℝ) (i : V) := max 0 (low D w S i - h (p i))

/-- The group labels can be any vertices. They need not be successors.
The price and the partition can both depend on the current subset. -/
def Paid (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) : Prop :=
  ∃ (p : V → V) (e : V → Finset V) (h : V → ℝ), Safe D S p e ∧
    (∀ a, group S p a ⊂ S) ∧
    (∀ i ∈ S, due D w S p h i ≤ charge w e i) ∧
    (∑ a, (h a) ^ 2) + dot w S (due D w S p h) ≤ Q D w S

theorem Paid.average (ok : Paid D w S) (hf : IsQFree D 3) (wp : ∀ i, 0 < w i)
    (ih : ∀ U ⊂ S, Average D w U) : Average D w S := by
  obtain ⟨p,e,h,safe,proper,fit,cost⟩ := ok
  have spend : dot w S (due D w S p h) ≤ dot w S (charge w e) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (fit i hi) (wp i).le
  have price (i) (_ : i ∈ S) : low D w S i ≤ h (p i) + due D w S p h i :=
    by linarith only [show low D w S i - h (p i) ≤ due D w S p h i from le_max_right ..]
  have s := safe.accounts hf (fun i => (wp i).le) (low_local D w S)
    (fun a => ih _ (proper a)) spend price (le_sub_iff_add_le.mpr cost)
  intro m rows
  have le : dot w S m ≤ dot w S (low D w S) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (low_top rows i hi) (wp i).le
  exact (add_le_add le_rfl le).trans s.average

/-- Only strongly connected induced subgraphs without a structural proof need prices. -/
theorem average_of_prices (hf : IsQFree D 3) (wp : ∀ i, 0 < w i)
    (rule : ∀ U : Finset V, U.Nonempty → Across D U →
      ¬Built D U → Paid D w U) (S : Finset V) : Average D w S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases b : Built D S
    · exact (b.bounds hf wp).1
    have ne := nonempty_iff_ne_empty.mpr (show S ≠ ∅ from fun e => b (e ▸ Built.empty))
    by_cases cross : Across D S
    · exact (rule S ne cross b).average hf wp ih
    exact average_cut wp cross ih

end
end LeanCH.DirectCapstone.LoadCollision

namespace LeanCH.DirectCapstone
open Finset LoadCollision

/-- Only the counting measure occurs in this remaining sufficient condition. -/
theorem literal_CH3_of_load_prices
    (rule : ∀ n, ∀ (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 3 → ∀ U : Finset (Fin n), U.Nonempty → Across D U →
        ¬Built D U → Paid D 1 U) : CaccettaHaggkvistFixedQ 3 := by
  intro n r G hn hr size loop deg
  by_contra bad
  have hf : IsQFree (chAdj G n) 3 := ch_noCycle_to_isQFree loop bad
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have avg := average_of_prices hf (w := 1) (fun _ => zero_lt_one)
    (rule n _ hf) univ
  have lo (i : Fin n) (_ : i ∈ univ) : 1 + 3 * (r : ℝ) ≤ score (chAdj G n) 1 univ i := by
    have eq : score (chAdj G n) 1 univ i = 1 + 3 * ((outN (chAdj G n) i).card : ℝ) := by
      simp [score, outN]
    rw [eq]
    gcongr
    exact ch_minOutdeg_to_finset_card deg i
  have le := avg.bound (fun _ => zero_lt_one) univ_nonempty lo
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at le
  have h : 1 + 3 * r ≤ n := by exact_mod_cast le
  omega

end LeanCH.DirectCapstone
