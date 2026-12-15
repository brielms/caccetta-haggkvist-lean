import checkpoints.direct_capstone.DirectCH.EchoLiteral

/-! # Two independently priced families of length-two paths -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Concessions
open PathPrune PathPrune.Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {u w x y : V → ℝ} {s t h : V → V → ℝ}

def Fits (D : V → V → Prop) [DecidableRel D] (u w x : V → ℝ) : Prop :=
  (∀ i, 0 < w i - x i) ∧ ∀ i, ∀ T ⊆ outN D i,
    (∑ j ∈ T, (w j - x j)) ≤ ∑ l ∈ reached D i T, u l

/-- The reserve at k may first set aside a group P of heads that
does not reach k. Charge only new demand against new capacity. -/
structure Plan (D : V → V → Prop) [DecidableRel D] (u w x : V → ℝ) (s : V → V → ℝ) : Prop where
  fits : Fits D u w x
  nn : ∀ i k, 0 ≤ s i k
  cap : ∀ i k, s i k ≤ 1
  spare : ∀ i, ∀ k ∈ rowSet (gaps D) i, ∃ P ⊆ outN D i, k ∉ reached D i P ∧
    ∀ T ⊆ outN D i, k ∈ reached D i T →
      (∑ j ∈ T \ P, (w - x) j) ≤ (1 - s i k) *
        (SquareRate.cost D (gaps D) u i T - SquareRate.cost D (gaps D) u i (T ∩ P))

theorem Fits.realize (p : Fits D u w x) (pu : ∀ i, 0 < u i) :
    ∃ h, Law D u (w - x) h ∧ ∀ i, ∀ j ∈ outN D i, 1 ≤ h i j := by
  have pv : ∀ i, 0 < (w - x) i := p.1
  obtain ⟨h,H⟩ := prices D (arrows D) (gaps D) pv (fun i => (pu i).le)
  suffices one : ∀ i, ∀ j ∈ outN D i, 1 ≤ h i j from
    ⟨h,⟨pu,pv,H,fun i j hj => zero_lt_one.trans_le (one i j hj)⟩,one⟩
  intro i j ij
  obtain ⟨T,sub,jn,b⟩ := (H i).witness j (by rw [arcs_row]; exact ij)
  rw [arcs_row] at sub
  have e := b T (Subset.refl _)
  rw [sdiff_self,SquareRate.cost,SquareRate.cost,reach_eq,reach_eq] at e
  have zero : reached D i ∅ = ∅ := by ext; simp [reach_mem]
  simp only [show (⊥ : Finset V) = ∅ from rfl,zero,sum_empty,sub_zero] at e
  apply (mul_le_mul_iff_left₀ (sum_pos (s := T) (fun l _ => pv l) ⟨j,jn⟩)).mp
  rw [one_mul]
  exact (p.2 i T sub).trans e

theorem Plan.le_price (p : Plan D u w x s) (H : Law D u (w - x) h)
    (i) (k) (ik : k ∈ rowSet (gaps D) i) : s i k ≤ 1 - quote D h i k := by
  rcases quote_cases D h i k with e | ⟨j,ij,jk,e⟩
  · simpa only [e,sub_zero] using p.cap i k
  obtain ⟨T,sub,jn,b⟩ := (H.front i).witness j (by rw [arcs_row]; exact ij)
  rw [arcs_row] at sub
  obtain ⟨P,_,off,sp⟩ := p.spare i k ik
  have jp : j ∉ P := fun hj => off (reach_mem.mpr ⟨row_mem.mp ik,j,hj,jk⟩)
  have tp := sum_pos (s := T \ P) (fun l _ => H.pv l) ⟨j,mem_sdiff.mpr ⟨jn,jp⟩⟩
  have pay := sp T sub (reach_mem.mpr ⟨row_mem.mp ik,j,jn,jk⟩)
  have d := b (T \ P) sdiff_subset
  rw [show T \ (T \ P) = T ∩ P by ext; simp] at d
  have costle := pay.trans (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (p.cap i k)))
  have small : 1 ≤ (1 - s i k) * h i j := by
    apply (mul_le_mul_iff_left₀ tp).mp
    rw [one_mul,mul_assoc]
    exact costle
  rw [e,le_sub_comm]
  exact (div_le_iff₀ (H.pos i j ij)).mpr small

theorem Plan.realize (p : Plan D u w x s) (pu : ∀ i, 0 < u i) :
    ∃ h, Law D u (w - x) h ∧ ∀ i, ∀ k ∈ rowSet (gaps D) i, s i k ≤ 1 - quote D h i k := by
  obtain ⟨h,H,_⟩ := p.fits.realize pu
  exact ⟨h,H,p.le_price H⟩

/-- All terms here are explicit in the two plans. No choice of the
canonical coverage prices occurs in the bound. -/
theorem comparison (hf : IsQFree D 3) (pu : ∀ i, 0 < u i)
    (p : Plan D u w x s) (q : Plan D u w y t) :
    pairing D u u (fun i k => s i k * t k i) +
      crossMass u (w - x) (arrows D) + crossMass u (w - y) (arrows D) ≤
      pairMass u (gaps D) + crossMass (w - x) (w - y) (diagonals D) := by
  obtain ⟨h,H,hs⟩ := p.realize pu
  obtain ⟨g,G,gt⟩ := q.realize pu
  have lo : pairing D u u (fun i k => s i k * t k i) ≤
      pairing D u u (fun i k => (1 - quote D h i k) * (1 - quote D g k i)) := by
    unfold pairing
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (pu i).le
    apply sum_le_sum
    intro k hk
    have rev := row_mem.mpr (Cost.gap_symm D _ _ (row_mem.mp hk))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hs i k hk) (gt k i rev) (q.nn k i) ((p.nn i k).trans (hs i k hk))) (pu k).le
  exact (add_le_add_left (add_le_add_left lo _) _).trans
    (mixed_product hf pu H.pv pu G.pv H.front G.front H.pos G.pos)

end Concessions

end
end LeanCH.DirectCapstone.SquareLift
