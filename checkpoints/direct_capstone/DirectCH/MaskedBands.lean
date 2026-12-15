import checkpoints.direct_capstone.DirectCH.MaskedPrice

/-! # Two separated ranges for the number of common successors -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Masked
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r : ℕ}

/-- Delete one vertex and use the weak bound on the remainder. -/
lemma Seed.near [Nonempty V] (s : Seed D r) : 3 * r ≤ Fintype.card V + 2 := by
  let x := Classical.arbitrary V
  have n := card_le_univ (outN D x)
  rw [s.regular] at n
  have size : (univ.erase x).card + 1 = Fintype.card V := by
    rw [card_erase_add_one (mem_univ _),card_univ]
  have ne : (univ.erase x).Nonempty := card_pos.mp (by have := s.large; omega)
  obtain ⟨v,_,le⟩ := s.proper _ (fun h => notMem_erase x univ
    (show x ∈ univ.erase x by rw [h]; exact mem_univ _)) _ ne (Subset.refl _)
  have sub : outN D v ⊆ insert x (outN D v ∩ univ.erase x) := by
    intro y hy
    by_cases e : y = x
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_inter.mpr ⟨hy,mem_erase.mpr ⟨e,mem_univ _⟩⟩))
  have h := (card_le_card sub).trans (card_insert_le _ _)
  rw [s.regular] at h
  omega

theorem across_common (D : V → V → Prop) [DecidableRel D] (i : Fin 4) (a b : V) :
    (outN (lift D) (i,a) ∩ outN (lift D) (i + 1,b)).card = ((outN D b).erase a).card := by
  have hne : ∀ t : Fin 4, t ≠ t + 1 ∧ t ≠ t + 1 + 1 := by decide
  have eq : outN (lift D) (i,a) ∩ outN (lift D) (i + 1,b) =
      ((outN D b).erase a).image (Prod.mk (i + 1)) := by
    ext ⟨j,x⟩
    simp only [mem_inter,mem_outN,lift,mem_image,mem_erase]
    constructor
    · rintro ⟨(⟨rfl,_⟩|⟨rfl,e⟩),(⟨h,d⟩|⟨h,_⟩)⟩
      · exact absurd h.symm (hne _).1
      · exact absurd h.symm (hne _).2
      · exact ⟨x,⟨Ne.symm e,d⟩,rfl⟩
      exact absurd h.symm (hne _).1
    rintro ⟨y,⟨ne,hy⟩,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨.inr ⟨rfl,Ne.symm ne⟩,.inl ⟨rfl,hy⟩⟩
  rw [eq,card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]

theorem within_common (D : V → V → Prop) [DecidableRel D] (i : Fin 4) (a b : V) :
    Fintype.card V ≤ (outN (lift D) (i,a) ∩ outN (lift D) (i,b)).card + 2 := by
  let T := (univ.erase a).erase b
  have sub : T.image (Prod.mk (i + 1)) ⊆ outN (lift D) (i,a) ∩ outN (lift D) (i,b) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨xb,h⟩ := mem_erase.mp hx
    exact mem_inter.mpr ⟨mem_outN.mpr (.inr ⟨rfl,Ne.symm (mem_erase.mp h).1⟩),
      mem_outN.mpr (.inr ⟨rfl,Ne.symm xb⟩)⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)] at count
  have l : (univ.erase a).card ≤ T.card + 1 := by
    by_cases h : b ∈ univ.erase a
    · exact (card_erase_add_one h).ge
    simp [T,h]
  have h := card_erase_add_one (mem_univ a)
  rw [card_univ] at h
  omega

end Masked

end
end LeanCH.DirectCapstone.SquareLift
