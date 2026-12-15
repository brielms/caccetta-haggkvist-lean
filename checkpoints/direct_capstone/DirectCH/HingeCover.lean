import checkpoints.direct_capstone.DirectCH.HingeSigned
import checkpoints.direct_capstone.DirectCH.Obstructions

/-! # Reducing CH(3) to support-dependent certificates on completed strong digraphs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


theorem Obstruction.live (a : Obstruction D x y c) (hf : IsQFree D 2)
    (child : ∀ i : V, QuadHinge 3 (fun u v : {j : V // j ≠ i} => D u v)) :
    ∀ i, 0 < x i + y i := by
  intro i
  have nn (j) : 0 ≤ (x + y) j := add_nonneg (a.nx j) (a.ny j)
  by_contra! no
  have z : (x + y) i = 0 := le_antisymm no (nn i)
  have h := quadHinge_support_mono i (child i) nn z
    (sum_nonneg (s := univ) fun j _ => a.nx j)
    (sum_le_sum fun j _ => le_add_of_nonneg_right (a.ny j))
  exact (show 0 ≤ quadHingeObj 3 D (x + y) (∑ j, x j) from sub_nonneg.mpr h).not_gt
    (by rw [a.negative hf]; exact neg_neg_of_pos a.pos)

theorem of_deletions (d : SignedCover D) (hf : IsQFree D 2)
    (child : ∀ i : V, QuadHinge 3 (fun u v : {j : V // j ≠ i} => D u v)) :
    QuadHinge 3 D := by
  by_contra bad
  obtain ⟨_,_,_,a⟩ := exists_obstruction hf bad
  exact d.exclude a (a.live hf child)

def Children (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (S : V → Prop) [Fintype (Subtype S)], Fintype.card (Subtype S) < Fintype.card V →
    QuadHinge 3 (fun i j : Subtype S => D i j)

theorem Children.deletions (child : Children D) (i : V) :
    QuadHinge 3 (fun a b : {j : V // j ≠ i} => D a b) := by
  have : Nonempty V := ⟨i⟩
  have pos := Fintype.card_pos (α := V)
  apply @child (fun j => j ≠ i) inferInstance
  rw [show Fintype.card {j : V // j ≠ i} = Fintype.card V - 1 by simp]
  omega

theorem of_strong_steps (n : ℕ)
    (supply : ∀ (U : Type) [Fintype U] [DecidableEq U],
      2 ≤ Fintype.card U → Fintype.card U ≤ n →
      ∀ H : U → U → Prop, ∀ [DecidableRel H], IsQFree H 3 →
      StronglyConnected H → ShortReturnComplete H 3 → Children H → QuadHinge 3 H)
    (U : Type) [Fintype U] [DecidableEq U] (le : Fintype.card U ≤ n)
    (H : U → U → Prop) [DecidableRel H] (free : IsQFree H 3) : QuadHinge 3 H := by
  classical
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hm : 2 ≤ Fintype.card U
    · obtain ⟨F, sub, hf, complete⟩ := exists_shortReturnComplete H free
      apply quadHinge_mono (by decide : 2 ≤ 3) sub
      have hf2 : IsQFree F 2 := fun k hk lk => hf k hk (by omega)
      have smaller (S : U → Prop) [Fintype (Subtype S)]
          (lt : Fintype.card (Subtype S) < Fintype.card U) :
          QuadHinge 3 (fun i j : Subtype S => F i j) := by
        apply ih (Fintype.card (Subtype S)) (lt_of_lt_of_le lt le) _ _ le_rfl _
          (isQFree_subtype hf S)
        intro W _ _ hw bound
        exact supply W hw (bound.trans (lt.le.trans le))
      by_cases strong : StronglyConnected F
      · exact supply U hm le F hf strong complete smaller
      unfold StronglyConnected at strong
      push Not at strong
      obtain ⟨a, b, miss⟩ := strong
      let S : U → Prop := fun j => ¬ ∃ k, hasWalk F k a j
      have sa : ¬ S a := fun no => no ⟨0,rfl⟩
      have sb : S b := fun ⟨k,w⟩ => miss k w
      have proper (P : U → Prop) [DecidablePred P] (i : U) (hi : ¬ P i) :
          Fintype.card (Subtype P) < Fintype.card U :=
        Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          (fun onto => by obtain ⟨⟨_,p⟩,rfl⟩ := onto i; exact hi p)
      refine quadHinge_oneWayCut (by decide) hf2 S ?_ (smaller S (proper S a sa))
        (smaller _ (proper (fun j => ¬ S j) b (not_not.mpr sb)))
      intro u v hu hv edge
      obtain ⟨k,w⟩ := not_not.mp hu
      exact hv ⟨k + 1, hasWalk_append w (show hasWalk F 1 u v from ⟨v,edge,rfl⟩)⟩
    have : Subsingleton U := ⟨Fintype.card_le_one_iff.mp (by omega : Fintype.card U ≤ 1)⟩
    exact quadHinge_of_subsingleton (by decide) (fun k hk lk => free k hk (by omega))

theorem of_strong_covers (n : ℕ)
    (supply : ∀ (U : Type) [Fintype U] [DecidableEq U],
      2 ≤ Fintype.card U → Fintype.card U ≤ n →
      ∀ H : U → U → Prop, ∀ [DecidableRel H], IsQFree H 3 →
      StronglyConnected H → ShortReturnComplete H 3 → SignedCover H)
    (U : Type) [Fintype U] [DecidableEq U] (le : Fintype.card U ≤ n)
    (H : U → U → Prop) [DecidableRel H] (free : IsQFree H 3) : QuadHinge 3 H := by
  refine of_strong_steps n ?_ U le H free
  intro W _ _ hm small F _ hf strong complete child
  exact of_deletions (supply W hm small F hf strong complete)
    (fun k hk lk => hf k hk (by omega)) child.deletions

end
end LeanCH.DirectCapstone.HingePair

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_signed_hinge_covers
    (supply : ∀ (U : Type) [Fintype U] [DecidableEq U], 2 ≤ Fintype.card U →
      ∀ H : U → U → Prop, ∀ [DecidableRel H], IsQFree H 3 →
      StronglyConnected H → ShortReturnComplete H 3 → HingePair.SignedCover H) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH_fixedQ_of_quadHinge le_rfl
  intro m _ D _ hf
  exact HingePair.of_strong_covers m (fun W _ _ hw _ => supply W hw)
    (Fin m) (by simp) D hf

end LeanCH.DirectCapstone
