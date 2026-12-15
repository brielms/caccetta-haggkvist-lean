import checkpoints.direct_capstone.DirectCH.GapColumnGame
import checkpoints.direct_capstone.DirectCH.IntegralRows

/-! # Adaptive weights with local control of the omitted successors -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.GapPotential
open Finset
open scoped Classical
noncomputable section

open UnitLoads.Pressure SeymourCuts TiedNeighborhoods ResidualFlow Q3ClosureCore

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} {α h d : V → ℝ} {c : ℝ}

variable {U : Type} [Fintype U] {f : U → V → ℝ} {q : U → ℝ}

def SmallOmissions (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∀ i, 0 < w i → (outN D i \ active w).card ≤ 47

omit [DecidableEq V] in
private theorem represented (nn : ∀ a i, 0 ≤ f a i) (nq : ∀ a, 0 ≤ q a)
    {i : V} (pos : 0 < mixture f q i) :
    ∃ a, 0 < f a i ∧ active (f a) ⊆ active (mixture f q) := by
  have some : ∃ a, 0 < q a * f a i := by
    by_contra! no
    exact pos.not_ge (sum_nonpos fun a _ => no a)
  obtain ⟨a,ha⟩ := some
  have pa : 0 < q a := (nq a).lt_of_ne fun z => by rw [← z,zero_mul] at ha; exact lt_irrefl _ ha
  refine ⟨a,pos_of_mul_pos_right ha pa.le,?_⟩
  intro j hj
  apply mem_active.mpr
  exact lt_of_lt_of_le (mul_pos pa (mem_active.mp hj))
    (single_le_sum (f := fun u => q u * f u j)
      (fun u _ => mul_nonneg (nq u) (nn u j)) (mem_univ a))

theorem mixture_below (nn : ∀ a i, 0 ≤ f a i) (nq : ∀ a, 0 ≤ q a)
    (localTest : ∀ a, Contact.Below D (fun _ => 1) (active (f a)) univ) :
    Contact.Below D (fun _ => 1) (active (mixture f q)) univ := by
  intro i hi T ne incl
  obtain ⟨a,p,sub⟩ := represented nn nq (mem_active.mp hi)
  exact localTest a i (mem_active.mpr p) T ne
    (incl.trans (sdiff_subset_sdiff (Subset.refl _) sub))

omit [Fintype V] in
theorem transfer {T : Finset V}
    (le : ∃ i : T, 3 * (outN (fun j k : T => D j.val k.val) i).card + 1 ≤ Fintype.card T) :
    ∃ i ∈ T, (1 : ℝ) + 3 * (∑ _j ∈ children D T i, (1 : ℝ)) ≤ ∑ _j ∈ T, (1 : ℝ) := by
  obtain ⟨a,bound⟩ := le
  have same : (outN (fun j k : T => D j.val k.val) a).image Subtype.val = children D T a.val := by
    ext y
    simp only [mem_image,mem_outN,children,mem_filter]
    exact ⟨fun ⟨x,hx,hxy⟩ => hxy ▸ ⟨x.property,hx⟩,fun hy => ⟨⟨y,hy.1⟩,hy.2,rfl⟩⟩
  refine ⟨a.val,a.property,?_⟩
  rw [Fintype.card_coe] at bound
  rw [← same]
  simp only [sum_const,nsmul_eq_mul,mul_one,card_image_of_injective _ Subtype.val_injective]
  rw [add_comm]
  exact_mod_cast bound

theorem SmallOmissions.below (hf : IsQFree D 3) (small : SmallOmissions D h) :
    Contact.Below D (fun _ => 1) (active h) univ := by
  intro i hi T ne incl
  have le : Fintype.card T ≤ 47 := by
    rw [Fintype.card_coe]
    have same : children D univ i = outN D i := rfl
    rw [same] at incl
    exact (card_le_card incl).trans (small i (mem_active.mp hi))
  let _ : Nonempty T := ne.to_subtype
  let E (x y : T) := D x y
  let _ : DecidableRel E := fun x y => inferInstanceAs (Decidable (D x.val y.val))
  obtain ⟨a,_,low⟩ := exists_min_image univ (fun x => (outN E x).card) univ_nonempty
  have bound := SquareLift.RowRatio.through_forty_seven (D := E) (isQFree_subtype hf (· ∈ T))
    (fun x => low x (mem_univ _)) le
  exact transfer ⟨a,bound⟩

end
end LeanCH.DirectCapstone.GapPotential
