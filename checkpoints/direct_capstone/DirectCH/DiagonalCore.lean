import checkpoints.direct_capstone.DirectCH.DiagonalThree
import checkpoints.direct_capstone.DirectCH.WheelThree

/-! # A subgraph obstruction to three-fold Seymour -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D P H : V → V → Prop} {k i : ℕ}


theorem degree_two [Nontrivial V] (free : IsQFree D 3) (drop : Drop D 3) (x : V) :
    2 ≤ (outImage D {x}).card := by
  have ne (a : V) : ({a} : Finset V) ≠ univ := by
    obtain ⟨b,hb⟩ := exists_ne a
    intro e
    exact hb (mem_singleton.mp (show b ∈ ({a} : Finset V) by rw [e]; exact mem_univ _))
  have live (a : V) : ∃ b, D a b := by
    by_contra! no
    have e : closedOut D {a} = {a} := by
      ext y; simp [closedOut,outImage,no]
    have h := drop _ (singleton_nonempty a) (ne a)
    rw [e] at h
    exact lt_irrefl _ h
  obtain ⟨a,xa⟩ := live x
  obtain ⟨b,ab⟩ := live a
  obtain ⟨c,bc⟩ := live b
  have ax : a ≠ x := by rintro rfl; exact isQFree_irrefl (by decide) free _ xa
  have bx : b ≠ x := by rintro rfl; exact isQFree_asym (by decide) free xa ab
  have cx : c ≠ x := by rintro rfl; exact isQFree_no_tri le_rfl free xa ab bc
  have ba : b ≠ a := by rintro rfl; exact isQFree_irrefl (by decide) free _ ab
  have ca : c ≠ a := by rintro rfl; exact isQFree_asym (by decide) free ab bc
  have cb : c ≠ b := by rintro rfl; exact isQFree_irrefl (by decide) free _ bc
  have sub : ({c,b,a,x} : Finset V) ⊆ closedReachLe D 3 {x} := by
    intro y hy
    rw [mem_closedReachLe_singleton_iff]
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact .inr ⟨3,by decide,le_rfl,a,xa,b,ab,y,bc,rfl⟩
    · exact .inr ⟨2,by decide,by decide,a,xa,y,ab,rfl⟩
    · exact .inr ⟨1,le_rfl,by decide,y,xa,rfl⟩
    exact .inl rfl
  have count := card_le_card sub
  simp [ax,bx,cx,ba,ca,cb] at count
  have h := drop _ (singleton_nonempty x) (ne x)
  have eq := psiQ_step_identity D (by decide : 2 ≤ 3) {x}
  have s : closedOut D {x} ⊆ closedReachLe D 3 {x} := by
    rw [← closedReachLe_one]
    exact closedReachLe_mono_radius D (by decide) _
  have f := card_sdiff_add_card_eq_card s
  have g := card_sdiff_add_card_eq_card (show ({x} : Finset V) ⊆ closedOut D {x} from subset_union_left)
  have m : (closedOut D {x}).card ≤ 1 + (outImage D {x}).card := by
    simpa only [card_singleton,closedOut] using card_union_le ({x} : Finset V) (outImage D {x})
  rw [card_singleton] at g
  omega

/-- A bad subgraph has to survive every choice of a diagonal cover. -/
def Test {m : ℕ} (D : Fin m → Fin m → Prop) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ E : Fin n → Fin n → Prop, IsQFree E 3 →
    ∀ f : Fin n ↪ Fin m, (∀ x y, E x y → D (f x) (f y)) →
    (∀ x, 2 ≤ (outImage E {x}).card) →
    ∃ B, Cover E 3 B ∧ (∑ x, pays E B x) < 3 * n

theorem three_fold {m : ℕ} (hm : 1 ≤ m) {D : Fin m → Fin m → Prop}
    (hf : IsQFree D 3) (test : Test D) : KFoldSeymour 3 D := by
  apply kFoldSeymour_of_noDrop_subgraphs (by decide) (by decide) m hm D hf
  intro n hn E he f sub drop
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun a =>
    absurd (congrArg Fin.val a) (by simp)⟩⟩
  obtain ⟨B,hit,small⟩ := test n hn E he f sub (degree_two he drop)
  have big := square_bound he hit drop
  rw [Fintype.card_fin] at big
  exact small.not_ge big

end
end LeanCH.DirectCapstone.DiagonalRepair

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_diagonal_repair {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (test : DiagonalRepair.Test (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  obtain ⟨v,hv⟩ := DiagonalRepair.three_fold hn hf test
  have lt := Finset.card_lt_univ_of_notMem (not_mem_reachLe_self_of_isQFree hf v)
  rw [Fintype.card_fin] at lt
  rw [outImage_singleton_eq_outN] at hv
  have a := deg v
  omega

end LeanCH.DirectCapstone
