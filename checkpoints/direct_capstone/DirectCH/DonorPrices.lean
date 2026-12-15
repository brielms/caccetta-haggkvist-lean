import checkpoints.direct_capstone.DirectCH.RankedReturns

/-! # Restoring one deletion with transfers from its predecessors -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Donor
open UnitLoads
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {x u : V} {z t w : V → ℝ}

/-- A column can spend its remaining capacity on restored arcs. -/
def slack (D : V → V → Prop) [DecidableRel D] (z : V → ℝ) (j : V) :=
  1 - z j - 3 * ∑ i ∈ inN D j, z i

/-- Zero-extend a child price. It may pay extra arcs in a completion too. -/
structure Child (D : V → V → Prop) [DecidableRel D] (x : V) (z : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ z i
  mass : ∑ i, z i = 1
  zero : z x = 0
  pays : ∀ j, j ≠ x → 0 ≤ slack D z j

def need (D : V → V → Prop) [DecidableRel D] (x : V) (z : V → ℝ) :=
  max 0 (-slack D z x / 2)

/-- Donors at i may send an amount t i to x. A successor of x
costs nothing for a donor already pointing to that successor. -/
structure Plan (D : V → V → Prop) [DecidableRel D] (x : V) (z t : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ t i
  only_in : ∀ i, ¬ D i x → t i = 0
  enough : need D x z ≤ ∑ i, t i
  escapes : ∀ j, D x j → 3 * (∑ i, if D i j then 0 else t i) ≤ slack D z j

def move (x : V) (z t : V → ℝ) (j : V) :=
  z j - t j + if j = x then ∑ i, t i else 0

theorem move_mass (x : V) (z t : V → ℝ) : ∑ i, move x z t i = ∑ i, z i := by
  simp [move,sum_add_distrib,sum_sub_distrib]

lemma move_slack (D : V → V → Prop) [DecidableRel D] (x j : V) (z t : V → ℝ) :
    slack D (move x z t) j = slack D z j + t j - (if j = x then ∑ i, t i else 0) +
      3 * ((∑ i ∈ inN D j, t i) - if D x j then ∑ i, t i else 0) := by
  simp only [slack,move,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_inN]
  ring

omit [Fintype V] [DecidableRel D] [DecidableEq V] in
private lemma nodigon (hf : IsQFree D 3) (edge : D x u) : ¬D u x :=
  fun e => hf 2 (by decide) (by decide) x ⟨u,edge,x,e,rfl⟩

/-- Exact feasibility, including when the resulting price is signed. -/
theorem plan_iff (hf : IsQFree D 3) (c : Child D x z) (nn : ∀ i, 0 ≤ t i)
    (donors : ∀ i, ¬ D i x → t i = 0) :
    Plan D x z t ↔ ∀ j, 0 ≤ slack D (move x z t) j := by
  have irr := isQFree_irrefl (by decide : 1 ≤ 3) hf x
  have self : slack D (move x z t) x = slack D z x + 2 * ∑ i, t i := by
    have all : (∑ i ∈ inN D x, t i) = ∑ i, t i :=
      sum_subset (subset_univ _) (fun i _ miss => donors i (mt mem_inN.mpr miss))
    rw [move_slack,all,donors _ irr,ite_eq_left rfl,ite_eq_right irr]
    ring
  have away (j : V) (edge : D x j) :
      slack D (move x z t) j = slack D z j - 3 * ∑ i, if D i j then 0 else t i := by
    have diff : (∑ i, if D i j then 0 else t i) =
        (∑ i, t i) - ∑ i ∈ inN D j, t i := by
      rw [inN,sum_filter,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by split <;> simp
    have ne : j ≠ x := by rintro rfl; exact irr edge
    rw [move_slack,donors _ (nodigon hf edge),ite_eq_right ne,ite_eq_left edge,diff]
    ring
  constructor
  · intro p j
    by_cases h : j = x
    · subst j
      have le := (le_max_right _ _).trans p.enough
      rw [self]
      linarith only [le]
    by_cases edge : D x j
    · rw [away j edge]
      exact sub_nonneg.mpr (p.escapes j edge)
    rw [move_slack,ite_eq_right h,ite_eq_right edge,sub_zero,sub_zero]
    exact add_nonneg (add_nonneg (c.pays j h) (nn j))
      (mul_nonneg (by norm_num) (sum_nonneg fun i _ => nn i))
  intro pay
  refine ⟨nn,donors,max_le (sum_nonneg fun i _ => nn i) ?_,fun j hj => ?_⟩
  · linarith only [pay x,self]
  exact sub_nonneg.mp (by rw [← away j hj]; exact pay j)

/-- With the extra bounds t ≤ z this is an ordinary probability
certificate, valid against every test weight. -/
theorem Plan.certificate (p : Plan D x z t) (hf : IsQFree D 3) (c : Child D x z)
    (cap : ∀ i, t i ≤ z i) :
    (∀ i, 0 ≤ move x z t i) ∧ ∑ i, move x z t i = 1 ∧
      ∀ j, 0 ≤ slack D (move x z t) j := by
  refine ⟨fun i => add_nonneg (sub_nonneg.mpr (cap i)) ?_,(move_mass x z t).trans c.mass,
    (plan_iff hf c p.nn p.only_in).mp p⟩
  split
  · exact sum_nonneg fun i _ => p.nn i
  exact le_rfl

omit [DecidableEq V] in
lemma test_slack (D : V → V → Prop) [DecidableRel D] (z w : V → ℝ) :
    (∑ j, slack D z j * w j) =
      (∑ j, w j) - ∑ i, z i * (w i + 3 * ∑ j ∈ outN D i, w j) := by
  have flip : (∑ j, (∑ i ∈ inN D j, z i) * w j) =
      ∑ i, z i * ∑ j ∈ outN D i, w j := by
    simp only [inN,outN,sum_filter,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp
  simp only [slack,sub_mul,one_mul,mul_assoc,sum_sub_distrib,← mul_sum,mul_add,
    mul_left_comm (z _) (3 : ℝ),sum_add_distrib,flip]
  ring

omit [DecidableEq V] in
theorem weighted {p : V → ℝ} (nn : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (pay : ∀ j, 0 ≤ slack D p j) (nw : ∀ i, 0 ≤ w i) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  have le := sum_nonneg (s := univ) fun j _ => mul_nonneg (pay j) (nw j)
  rw [test_slack,sub_nonneg] at le
  by_contra! no
  obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, p i ≠ 0 by rw [mass]; norm_num)
  have lt := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (no i).le (nn i))
    ⟨i,hi,mul_lt_mul_of_pos_left (no i) ((nn i).lt_of_ne ne.symm)⟩
  rw [← sum_mul,mass,one_mul] at lt
  exact lt.not_ge le

/-- At a donor, the full amount sent survives as column slack. -/
theorem Plan.reserve (p : Plan D x z t) (hf : IsQFree D 3) (c : Child D x z) (j : V) :
    t j ≤ slack D (move x z t) j := by
  by_cases edge : D j x
  · have ne : j ≠ x := by
      rintro rfl
      exact isQFree_irrefl (by decide : 1 ≤ 3) hf _ edge
    rw [move_slack,ite_eq_right ne,ite_eq_right (nodigon hf edge),sub_zero,sub_zero]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (c.pays j ne))
      (mul_nonneg (by norm_num) (sum_nonneg fun i _ => p.nn i))
  rw [p.only_in j edge]
  exact (plan_iff hf c p.nn p.only_in).mp p j

/-- For a flat test weight the donor caps disappear. Each lost unit
of donor mass has exactly the same row load as its replacement. -/
theorem Plan.discount (p : Plan D x z t) (hf : IsQFree D 3) (c : Child D x z)
    (nw : ∀ i, 0 ≤ w i) {b : ℝ}
    (eq : ∀ i, w i + 3 * (∑ j ∈ outN D i, w j) = b) :
    (∑ i, t i * w i) ≤ (∑ i, w i) - b := by
  have le := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_right
    (p.reserve hf c j) (nw j)
  rw [test_slack] at le
  simpa only [eq,← sum_mul,move_mass,c.mass,one_mul] using le

theorem Plan.flat (p : Plan D x z t) (hf : IsQFree D 3) (c : Child D x z)
    (nw : ∀ i, 0 ≤ w i) {b : ℝ}
    (eq : ∀ i, w i + 3 * (∑ j ∈ outN D i, w j) = b) : b ≤ ∑ i, w i :=
  sub_nonneg.mp ((sum_nonneg fun i _ => mul_nonneg (p.nn i) (nw i)).trans
    (p.discount hf c nw eq))

/-- Positive equalizers in both directions convert even a signed
restoration into a nonnegative law for all vertex weights. -/
theorem Plan.all_weights [Nonempty V] (p : Plan D x z t) (hf : IsQFree D 3) (c : Child D x z)
    (f : Ranked.Flat D) (g : Ranked.Flat (revAdj D)) (nw : ∀ i, 0 ≤ w i) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  obtain ⟨a,pa,b,rows⟩ := f
  obtain ⟨v,pv,d,cols⟩ := g
  let s := ∑ i, v i
  have pos : 0 < s := sum_pos (fun i _ => pv i) univ_nonempty
  let y (i : V) := v i / s
  have nn (i : V) : 0 ≤ y i := div_nonneg (pv i).le pos.le
  have one : ∑ i, y i = 1 := by rw [show (∑ i, y i) = s / s from (sum_div _ _ _).symm,
    div_self pos.ne']
  have const (j : V) : slack D y j = 1 - d/s := by
    have h := cols j
    change v j + 3 * (∑ i ∈ inN D j, v i) = d at h
    rw [← h,slack]
    simp only [y,← sum_div]
    ring
  have gap := test_slack D y a
  simp only [const,rows,← mul_sum,← sum_mul,one,one_mul] at gap
  have ap : 0 < ∑ i, a i := sum_pos (fun i _ => pa i) univ_nonempty
  have bound := p.flat hf c (fun i => (pa i).le) rows
  have ok : 0 ≤ 1 - d/s := nonneg_of_mul_nonneg_left
    (gap.ge.trans' (sub_nonneg.mpr bound)) ap
  exact weighted nn one (fun j => (const j).symm ▸ ok) nw

end Donor

end
end LeanCH.DirectCapstone.SquareLift
