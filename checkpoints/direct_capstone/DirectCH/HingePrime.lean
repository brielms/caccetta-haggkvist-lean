import checkpoints.direct_capstone.DirectCH.HingeCover
import checkpoints.direct_capstone.DirectCH.TiedPrime

/-! # A first failure of the hinge at three is prime -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


open TiedNeighborhoods

theorem equiv {U : Type*} [Fintype U] [DecidableEq U] {H : U → U → Prop} [DecidableRel H]
    (e : U ≃ V) (edges : ∀ i j, H i j ↔ D (e i) (e j)) (ok : QuadHinge 3 H) :
    QuadHinge 3 D := by
  intro w t nn nt le
  have tot : ∑ i, w (e i) = ∑ j, w j := e.sum_comp w
  have z := ok (fun i => w (e i)) t (fun i => nn _) nt (le.trans_eq tot.symm)
  have gap : nonEdgeQuad H (fun i => w (e i)) = nonEdgeQuad D w := by
    unfold nonEdgeQuad
    refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
    simp only [edges,ne_eq,e.injective.eq_iff]
  have tail : (∑ i, quadHingeTerm t (inLoad H (fun j => w (e j)) i) (w (e i))) =
      ∑ i, quadHingeTerm t (inLoad D w i) (w i) := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    congr 1
    rw [inLoad,inLoad,inN,inN,sum_filter,sum_filter]
    refine Fintype.sum_equiv e _ _ fun j => ?_
    simp only [edges]
  rwa [gap,tail] at z

theorem Children.prime (child : Children D) (hf : IsQFree D 2) (bad : ¬QuadHinge 3 D) :
    Prime D := by
  classical
  intro S large small a ha out inc
  let R := insert a Sᶜ
  let v : R := ⟨a,mem_insert_self ..⟩
  let T := {j : R // j ≠ v}
  have off (i : T) : i.val.val ∉ S := by
    rcases mem_insert.mp i.val.property with h|h
    · exact (i.property (Subtype.ext h)).elim
    exact mem_compl.mp h
  let f : T ⊕ S → V := Sum.elim (fun i => i.val.val) Subtype.val
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext eq))
    · exact (off i ((show i.val.val = j.val from eq).symm ▸ j.property)).elim
    · exact (off j ((show i.val = j.val from eq) ▸ i.property)).elim
    exact congrArg Sum.inr (Subtype.ext eq)
  have onto : Function.Surjective f := by
    intro i
    by_cases h : i ∈ S
    · exact ⟨.inr ⟨i,h⟩,rfl⟩
    have ne : i ≠ a := by rintro rfl; contradiction
    exact ⟨.inl ⟨⟨i,mem_insert_of_mem (mem_compl.mpr h)⟩,fun e => ne (congrArg Subtype.val e)⟩,rfl⟩
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  have rs : Fintype.card R < Fintype.card V := by
    rw [Fintype.card_coe,show R = insert a Sᶜ from rfl,card_insert_of_notMem (by simpa),card_compl]
    omega
  have z := quadHinge_subst (by decide : 2 ≤ 3) (isQFree_subtype hf (· ∈ R)) v
    (isQFree_subtype hf (· ∈ S)) (@child (· ∈ R) (Finset.Subtype.fintype R) rs)
    (@child (· ∈ S) (Finset.Subtype.fintype S) (by simpa using small))
  apply bad
  refine equiv e ?_ z
  rintro (i|i) (j|j)
  · exact Iff.rfl
  · exact (inc _ (off i) _ j.property).symm
  · exact (out _ i.property _ (off j)).symm
  exact Iff.rfl

end
end LeanCH.DirectCapstone.HingePair
