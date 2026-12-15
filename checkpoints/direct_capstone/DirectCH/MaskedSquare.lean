import checkpoints.direct_capstone.DirectCH.StrictOrder

/-! # Omitting equal labels from consecutive joins of a directed square -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone
namespace Masked
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

def lift (D : V → V → Prop) (p q : Fin 4 × V) : Prop :=
  (p.1 = q.1 ∧ D p.2 q.2) ∨ (p.1 + 1 = q.1 ∧ p.2 ≠ q.2)

instance (D : V → V → Prop) [DecidableRel D] : DecidableRel (lift D) :=
  fun _ _ => by unfold lift; infer_instance

omit [DecidableEq V] [DecidableRel D] in
lemma free (h : IsQFree D 3) : IsQFree (lift D) 3 := by
  let e := Fintype.equivFin V
  let f := Equiv.prodCongr (Equiv.refl (Fin 4)) e
  have ok := isQFree_transport f.symm (isQFree_c4Blowup (isQFree_transport e h))
  refine isQFree_mono ?_ ok
  rintro ⟨i,a⟩ ⟨j,b⟩ (⟨rfl,ab⟩|⟨ij,_⟩)
  · left
    simpa [f] using ab
  exact .inr ij

theorem degree (D : V → V → Prop) [DecidableRel D] (i : Fin 4) (a : V) :
    (outN (lift D) (i,a)).card + 1 = (outN D a).card + Fintype.card V := by
  let A := (outN D a).image (Prod.mk i)
  let B := (univ.erase a).image (Prod.mk (i+1))
  have eq : outN (lift D) (i,a) = A ∪ B := by
    ext ⟨j,b⟩
    simp [A,B,mem_outN,lift,eq_comm (a := a), and_comm]
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨q,_,eq⟩ := mem_image.mp hy
    have h : i + 1 ≠ i := (by decide : ∀ x : Fin 4, x + 1 ≠ x) i
    exact h (Prod.mk.inj eq).1
  have inj (j : Fin 4) : Function.Injective (Prod.mk j : V → Fin 4 × V) :=
    fun _ _ e => (Prod.mk.inj e).2
  rw [eq,card_union_of_disjoint dis,card_image_of_injective _ (inj i),
    card_image_of_injective _ (inj (i+1)),add_assoc,card_erase_add_one (mem_univ _),card_univ]

/-- Project a slice of an arbitrary test set to the original labels. -/
def layer (S : Finset (Fin 4 × V)) (j : Fin 4) : Finset V :=
  univ.filter fun b => (j, b) ∈ S

lemma low_slice (base : Proper D) (S : Finset (Fin 4 × V)) (j : Fin 4)
    (some : (layer S j).Nonempty) (miss : layer S j ≠ univ)
    (last : ∀ b, (j + 1, b) ∉ S) :
    ∃ v ∈ S, 3 * (outN (lift D) v ∩ S).card ≤ S.card := by
  obtain ⟨b,hb,le⟩ := base _ miss _ some (Subset.refl _)
  refine ⟨(j, b),(mem_filter.mp hb).2,?_⟩
  have eq : outN (lift D) (j, b) ∩ S =
      (outN D b ∩ layer S j).image (Prod.mk j) := by
    ext ⟨l,x⟩
    simp only [mem_inter,mem_outN,lift,mem_image,layer,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨(⟨rfl,h⟩|⟨rfl,_⟩),hx⟩
      · exact ⟨x,⟨h,hx⟩,rfl⟩
      exact absurd hx (last x)
    rintro ⟨a,⟨h,ha⟩,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨.inl ⟨rfl,h⟩,ha⟩
  have inj : Function.Injective (Prod.mk j : V → Fin 4 × V) := fun _ _ e => (Prod.mk.inj e).2
  rw [eq,card_image_of_injective _ inj]
  apply le.trans
  rw [← card_image_of_injective (layer S j) inj]
  exact card_le_card (image_subset_iff.mpr fun x hx => (mem_filter.mp hx).2)

theorem local_pair (base : Proper D) (a : V) (i : Fin 4) (W : Finset (Fin 4 × V))
    (mask : ∀ j b, (j, b) ∈ W → (j = i ∨ j = i + 1) ∧ b ≠ a) :
    Thin (lift D) W := by
  intro S ne sub
  have m (j b) (h : (j, b) ∈ S) := mask j b (sub h)
  have gap (j) : layer S j ≠ univ := fun e =>
    (m j a (mem_filter.mp (show a ∈ layer S j from e.symm ▸ mem_univ _)).2).2 rfl
  by_cases h : (layer S (i + 1)).Nonempty
  · apply low_slice base S _ h (gap _)
    intro b hb
    have next : ∀ t : Fin 4, ¬ (t + 1 + 1 = t ∨ t + 1 + 1 = t + 1) := by decide
    exact next i (m _ b hb).1
  have last (b) (hb : (i + 1, b) ∈ S) := h ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  refine low_slice base S i ?_ (gap _) last
  obtain ⟨⟨j,b⟩,hb⟩ := ne
  rcases (m j b hb).1 with rfl|rfl
  · exact ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  exact absurd hb (last b)

theorem local_both (hf : IsQFree D 3) (base : Proper D) (p : Fin 4 × V) :
    Thin (lift D) (outN (lift D) p) ∧ Thin (lift D) (inN (lift D) p) := by
  obtain ⟨i,a⟩ := p
  constructor
  · apply local_pair base a i
    intro j b h
    rcases mem_outN.mp h with ⟨h,d⟩|⟨h,d⟩
    · exact ⟨.inl h.symm,fun e => isQFree_irrefl (by decide) hf a (e ▸ d)⟩
    exact ⟨.inr h.symm,Ne.symm d⟩
  apply local_pair base a (i - 1)
  intro j b h
  rcases mem_inN.mp h with ⟨h,d⟩|⟨h,d⟩
  · exact ⟨.inr (by simpa using (show j = i from h)),
      fun e => isQFree_irrefl (by decide) hf a (e ▸ d)⟩
  exact ⟨.inl (eq_sub_iff_add_eq.mpr h),d⟩

end Masked

end
end LeanCH.DirectCapstone.SquareLift
