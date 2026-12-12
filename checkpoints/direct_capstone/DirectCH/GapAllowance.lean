import checkpoints.direct_capstone.DirectCH.GapMultiplier

/-! # Charging the excess outgoing weight on the reverse graph

At a minimum, the two prices add to give a particularly simple
incoming load. Apply the cubic theorem to just the positively priced
parents. The extra outgoing weight at the root is then subtracted
from the cost of covering the parents.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h z p : V → ℝ}

variable {a : ℝ} {T : Finset V}

lemma rev_gaps (D : V → V → Prop) [DecidableRel D] :
    gaps (revAdj D) = gaps D := by
  ext ⟨i, j⟩
  simp only [mem_gaps, revAdj, and_comm]

def exitsAt (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  ∑ j ∈ outN D i, w j

def allowance (D : V → V → Prop) [DecidableRel D] (w h : V → ℝ) (a : ℝ) (i : V) :=
  a * chargeAt D w i + chargeAt D h i + 1 - exitsAt D w i - w i

theorem Dual.combined (P : Dual D w h) (hf : IsQFree D 3) (i : V) :
    (∑ j ∈ outN (revAdj D) i, (w j + h j)) =
      (∑ j, w j) - exitsAt D w i - w i := by
  have eq : rowSet (gaps D) i = SeymourCuts.holes D i := by
    ext j
    simp [row_mem, SeymourCuts.holes, ne_comm]
  rw [sum_add_distrib, show outN (revAdj D) i = inN D i from rfl, P.bill,
    chargeAt, eq, exitsAt]
  linarith only [SeymourCuts.mass hf w i]

theorem Dual.reverse_subset (P : Dual D w h) (hf : IsQFree D 3)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) (j : V)
    (st : T ⊆ outN (revAdj D) j) (ne : T.Nonempty) (hp : ∀ i ∈ T, 0 < h i) :
    (1 - a) * (∑ i ∈ T, h i) + exitsAt D w j + w j - 1 ≤
      ∑ k ∈ reached (revAdj D) j T, (w k + h k) := by
  have pn (k : V) : 0 ≤ w k + h k := add_nonneg (P.pos k).le (P.nn k)
  have free := isQFree_revAdj hf
  obtain ⟨i, hi, low⟩ := child_row free pn ha.le lt sg T ne
  have leave := leave_mass free pn st hi
  have active : exitsAt D w i = 1 := P.active i (hp i hi)
  rw [P.combined hf i, P.combined hf j, active] at leave
  have self : w i ≤ ∑ k ∈ T, w k :=
    single_le_sum (fun k _ => (P.pos k).le) hi
  rw [sum_add_distrib (s := T)] at leave low
  linarith only [leave, low, mul_nonneg ha.le (hp i hi).le,
    mul_le_mul_of_nonneg_left self (sub_nonneg.mpr lt.le)]

private lemma reach_price (D : V → V → Prop) [DecidableRel D] {z : V → ℝ}
    (nn : ∀ k, 0 ≤ z k) (j : V) (T : Finset V) :
    (∑ k ∈ reached (revAdj D) j T, z k) ≤ chargeAt D z j := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => nn k)
  intro k hk
  exact row_mem.mpr ((rev_gaps D) ▸ (reach_mem.mp hk).1)

private lemma active_part (P : Dual D w h) (hf : IsQFree D 3)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) (j : V)
    (st : T ⊆ outN (revAdj D) j) (some : ∃ i ∈ T, 0 < h i) :
    (∑ i ∈ T, h i) ≤ (∑ k ∈ reached (revAdj D) j T, w k) + allowance D w h a j := by
  let U := T.filter fun i => 0 < h i
  have sub : U ⊆ T := filter_subset _ _
  obtain ⟨i, hi, ip⟩ := some
  have eq : (∑ k ∈ U, h k) = ∑ k ∈ T, h k := by
    refine sum_subset sub fun k hk miss => ?_
    exact le_antisymm (le_of_not_gt fun pos => miss (mem_filter.mpr ⟨hk, pos⟩)) (P.nn k)
  have cut := P.reverse_subset hf ha lt sg j (sub.trans st)
    ⟨i, mem_filter.mpr ⟨hi, ip⟩⟩ (fun k hk => (mem_filter.mp hk).2)
  rw [eq, sum_add_distrib] at cut
  have reach : reached (revAdj D) j U ⊆ reached (revAdj D) j T := by
    intro k hk
    obtain ⟨g, l, hl, a⟩ := reach_mem.mp hk
    exact reach_mem.mpr ⟨g, l, sub hl, a⟩
  have cost := sum_le_sum_of_subset_of_nonneg (f := w) reach (fun k _ _ => (P.pos k).le)
  have full := sum_le_sum_of_subset_of_nonneg (f := h) st (fun k _ _ => P.nn k)
  rw [show outN (revAdj D) j = inN D j from rfl, P.bill] at full
  unfold allowance
  linarith only [cut, cost, mul_le_mul_of_nonneg_left full ha.le, reach_price D P.nn j U]

theorem Dual.reverse_cover (P : Dual D w h) (hf : IsQFree D 3)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) (j : V)
    (paid : 0 < chargeAt D w j) (T : Finset V) (st : T ⊆ outN (revAdj D) j) :
    (∑ i ∈ T, h i) ≤ (∑ k ∈ reached (revAdj D) j T, w k) + allowance D w h a j := by
  by_cases some : ∃ i ∈ T, 0 < h i
  · exact active_part P hf ha lt sg j st some
  have eq : (∑ i ∈ outN (revAdj D) j, h i) = chargeAt D w j := P.bill j
  have yes : ∃ i ∈ outN (revAdj D) j, 0 < h i := by
    by_contra! no
    exact paid.not_ge (eq.ge.trans (sum_nonpos no))
  have b := active_part P hf ha lt sg j (Subset.refl _) yes
  have up := reach_price D (fun i => (P.pos i).le) j (outN (revAdj D) j)
  have low : 0 ≤ ∑ k ∈ reached (revAdj D) j T, w k := sum_nonneg fun k _ => (P.pos k).le
  push Not at some
  linarith only [eq, b, up, low, sum_nonpos some]

end
end LeanCH.DirectCapstone.PathPrune.Cost
