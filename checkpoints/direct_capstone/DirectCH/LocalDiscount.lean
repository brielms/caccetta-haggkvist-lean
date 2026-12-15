import checkpoints.direct_capstone.DirectCH.DiscountExit

/-! # Computing reserves from the graph and the proposed vertex discounts -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Concessions
open PathPrune PathPrune.Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {u w x y : V → ℝ} {s t : V → V → ℝ}


/-- Taking the protected set empty recovers a direct sufficient test. -/
theorem Fits.simple (f : Fits D u w x) (nn : ∀ i k, 0 ≤ s i k) (cap : ∀ i k, s i k ≤ 1)
    (sp : ∀ i, ∀ T ⊆ outN D i, ∀ k ∈ reached D i T,
      (∑ j ∈ T, (w - x) j) ≤ (1 - s i k) * ∑ l ∈ reached D i T, u l) :
    Plan D u w x s := by
  refine ⟨f,nn,cap,fun i k _ => ⟨∅,empty_subset _,by simp [reach_mem],?_⟩⟩
  intro T sub hit
  have zero : reached D i ∅ = ∅ := by ext; simp [reach_mem]
  simpa only [sdiff_empty,inter_empty,SquareRate.cost,reach_eq,zero,sum_empty,sub_zero]
    using sp i T sub k hit

/-- At each gap use the actual reciprocal of the cheapest first arc
that reaches it. The resulting reserve does not depend on price ties. -/
def reserve (D : V → V → Prop) [DecidableRel D] (u w x : V → ℝ) (i k : V) : ℝ :=
  if e : ∃ h, Law D u (w - x) h ∧ ∀ i, ∀ j ∈ outN D i, 1 ≤ h i j then
    1 - quote D e.choose i k else 0

theorem Fits.plan_of_law (f : Fits D u w x) {h : V → V → ℝ}
    (H : Law D u (w - x) h) (one : ∀ i, ∀ j ∈ outN D i, 1 ≤ h i j) :
    Plan D u w x (fun i k => 1 - quote D h i k) := by
  refine ⟨f,?_,?_,?_⟩
  · intro i k
    apply sub_nonneg.mpr
    rcases quote_cases D h i k with e | ⟨j,ij,_,e⟩
    · exact e.trans_le zero_le_one
    rw [e,div_le_iff₀ (H.pos i j ij),one_mul]
    exact one i j ij
  · intro i k
    apply sub_le_self
    rcases quote_cases D h i k with e | ⟨j,ij,_,e⟩
    · exact e.ge
    rw [e]
    exact one_div_nonneg.mpr (H.pos i j ij).le
  intro i k ik
  simp only [sub_sub_cancel]
  rcases quote_cases D h i k with e | ⟨a,ia,_,e⟩
  · have no : ∀ T ⊆ outN D i, k ∉ reached D i T := by
      intro T sub hit
      obtain ⟨_,j,hj,jk⟩ := reach_mem.mp hit
      exact (one_div_pos.mpr (H.pos i j (sub hj))).not_ge ((low_quote (sub hj) jk).trans_eq e)
    exact ⟨∅,empty_subset _,no _ (empty_subset _),fun T sub hit => (no T sub hit).elim⟩
  let P := (outN D i).filter fun j => h i j < h i a
  have sub : P ⊆ outN D i := filter_subset _ _
  have off : k ∉ reached D i P := by
    intro hit
    obtain ⟨_,j,hj,jk⟩ := reach_mem.mp hit
    exact (one_div_lt_one_div_of_lt (H.pos i j (sub hj)) (mem_filter.mp hj).2).not_ge
      ((low_quote (sub hj) jk).trans_eq e)
  refine ⟨P,sub,off,?_⟩
  intro T st _
  have row := H.front i
  rw [arcs_row] at row
  have sm := cost_submodular D (gaps D) (fun j => (H.pw j).le) i
  have exactP : (∑ j ∈ P, (w - x) j * h i j) = SquareRate.cost D (gaps D) u i P :=
    row.suffix H.pv (by simp [SquareRate.cost,targets]) sm (h i a)
  have cap := row.dominated H.pv sm (union_subset st sub)
  rw [← sum_sdiff (show P ⊆ T ∪ P from subset_union_right),exactP,
    show (T ∪ P) \ P = T \ P by ext; simp; tauto] at cap
  have base : (∑ j ∈ T \ P, (w - x) j) * h i a ≤ ∑ j ∈ T \ P, (w - x) j * h i j := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (H.pv j).le
    exact le_of_not_gt fun lt =>
      (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨st (mem_sdiff.mp hj).1,lt⟩)
  rw [e,one_div,inv_mul_eq_div,le_div_iff₀ (H.pos i a ia)]
  linarith only [base,cap,sm T P]

theorem Fits.plan (pu : ∀ i, 0 < u i) (f : Fits D u w x) :
    Plan D u w x (reserve D u w x) := by
  have e := f.realize pu
  have eq : reserve D u w x = fun i k => 1 - quote D e.choose i k := by
    funext i k; rw [reserve,dite_eq_left e]
  rw [eq]
  exact f.plan_of_law e.choose_spec.1 e.choose_spec.2

theorem Plan.le_reserve (pu : ∀ i, 0 < u i) (p : Plan D u w x s) (i k)
    (ik : k ∈ rowSet (gaps D) i) : s i k ≤ reserve D u w x i k := by
  have e := p.fits.realize pu
  rw [reserve,dite_eq_left e]
  exact p.le_price e.choose_spec.1 i k ik

theorem best_credit (pu : ∀ i, 0 < u i) (p : Plan D u w x s) (q : Plan D u w y t) :
    bill D u w x y (reserve D u w x) (reserve D u w y) ≤ bill D u w x y s t := by
  unfold bill
  refine sub_le_sub ?_ le_rfl
  apply sub_le_sub le_rfl
  unfold pairing
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (pu i).le
  apply sum_le_sum
  intro k hk
  have rev := row_mem.mpr (Cost.gap_symm D _ _ (row_mem.mp hk))
  exact mul_le_mul_of_nonneg_left (mul_le_mul (p.le_reserve pu i k hk) (q.le_reserve pu k i rev)
    (q.nn k i) ((p.nn i k).trans (p.le_reserve pu i k hk))) (pu k).le

/-- Only the two vertex functions need to be chosen. -/
theorem meets_iff (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (b : ℝ)
    (pu : ∀ i, 0 < u i) :
    Meets D u w b ↔ ∃ x y, Fits D u w x ∧ Fits D u w y ∧
      bill D u w x y (reserve D u w x) (reserve D u w y) < 2 * (∑ i, w i) + b := by
  constructor
  · rintro ⟨x,y,s,t,p,q,lt⟩
    exact ⟨x,y,p.fits,q.fits,(best_credit pu p q).trans_lt lt⟩
  rintro ⟨x,y,p,q,lt⟩
  exact ⟨x,y,_,_,p.plan pu,q.plan pu,lt⟩

end Concessions

end
end LeanCH.DirectCapstone.SquareLift
