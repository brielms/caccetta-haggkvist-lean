import checkpoints.direct_capstone.DirectCH.PathDegree
import checkpoints.direct_capstone.DirectCH.ArcPivot

/-! # The least strict density violation has a weak degree bound on every proper subset -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone
namespace Masked
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

def Dense (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ i, Fintype.card V < 3 * (outN D i).card

def Failure (m : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (_ : DecidableEq X)
    (E : X → X → Prop) (_ : DecidableRel E), Fintype.card X = m ∧ IsQFree E 3 ∧ Dense E

/-- Strict inequality suffices even if the original order is exactly three
times the minimum outdegree. Each vertex acquires a directed square. -/
theorem strict_of_failure (bad : ¬CaccettaHaggkvistFixedQ 3) : ∃ m, Failure m := by
  unfold CaccettaHaggkvistFixedQ at bad
  push Not at bad
  obtain ⟨n,r,G,hn,_,size,loop,minOut,no⟩ := bad
  let X := (v : Fin n) × Fin 1 × Fin (3 * 1 + 1)
  let H := chAdj G n
  have hf : IsQFree H 3 := ch_noCycle_to_isQFree loop no
  have deg : ∀ x, r ≤ (outN H x).card := ch_minOutdeg_to_finset_card minOut
  let E := circBlowup H (fun _ => 1) 1
  let _ : Nonempty X := ⟨⟨⟨0,hn⟩,0,0⟩⟩
  refine ⟨Fintype.card X,X,inferInstance,inferInstance,inferInstance,E,inferInstance,rfl,
    isQFree_circBlowup hf _ _,?_⟩
  intro v
  have c : Fintype.card X = n * 4 := by simp [X,Fintype.card_sigma]
  have d := deg v.1
  rw [c,outN_card_circBlowup (isQFree_irrefl (by decide) hf)]
  simp only [sum_const,smul_eq_mul,mul_one]
  omega

def Thin (D : V → V → Prop) [DecidableRel D] (U : Finset V) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ⊆ U →
    ∃ v ∈ S, 3 * (outN D v ∩ S).card ≤ S.card

def Proper (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ U : Finset V, U ≠ univ → Thin D U

theorem proper_of_least (free : IsQFree D 3) (least : ∀ m < Fintype.card V, ¬Failure m) :
    Proper D := by
  intro U miss S ne sub
  by_contra! high
  let E (i j : S) := D i.val j.val
  have lt : S.card < Fintype.card V :=
    lt_of_le_of_lt (card_le_card sub) (by
      rw [← card_univ]; exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,miss⟩))
  let _ : Nonempty S := ne.to_subtype
  apply least _ lt
  refine ⟨S,inferInstance,inferInstance,inferInstance,E,inferInstance,Fintype.card_coe S,
    isQFree_subtype free (· ∈ S),?_⟩
  intro x
  have eq : (outN E x).image (fun y => y.val) = outN D x.val ∩ S := by
    ext y
    simp only [mem_image,mem_inter,mem_outN]
    constructor
    · rintro ⟨z,h,rfl⟩
      exact ⟨h,z.property⟩
    exact fun h => ⟨⟨y,h.2⟩,h.1,rfl⟩
  have h := high x.val x.property
  rwa [← eq,card_image_of_injective _ Subtype.val_injective,← Fintype.card_coe] at h

structure Seed (D : V → V → Prop) [DecidableRel D] (r : ℕ) : Prop where
  free : IsQFree D 3
  regular : ∀ i, (outN D i).card = r
  strict : Fintype.card V < 3 * r
  large : 3 ≤ r
  proper : Proper D

theorem obtain_seed (bad : ¬CaccettaHaggkvistFixedQ 3) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (_ : DecidableEq V)
      (D : V → V → Prop) (_ : DecidableRel D) (r : ℕ), Seed D r := by
  have ex := strict_of_failure bad
  obtain ⟨V,_,_,_,H,_,size,free,deg⟩ := Nat.find_spec ex
  let r := Fintype.card V / 3 + 1
  have d (i) : r ≤ (outN H i).card := by have := deg i; unfold r; omega
  have big := PathPrune.order_342702 free d
  obtain ⟨D,_,hf,hreg⟩ := CH3SmallR.exists_outReg_sub H free d
  refine ⟨V,inferInstance,inferInstance,inferInstance,D,inferInstance,r,hf,hreg,
    by unfold r; omega,by unfold r at *; omega,proper_of_least hf ?_⟩
  rw [size]
  exact fun m h => Nat.find_min ex h

end Masked

end
end LeanCH.DirectCapstone.SquareLift
