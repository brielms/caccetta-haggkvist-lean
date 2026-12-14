import checkpoints.direct_capstone.DirectCH.DiagonalRows

/-! # The last residual may lose its root but its expansion is still oriented -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D P H : V → V → Prop} {k i : ℕ}


def raw (D H : V → V → Prop) (i : ℕ) (x : V) :=
  closedReachLe D i (multiResidualSet D H i x)

theorem raw_oriented (hk : 3 ≤ k) (ext : ClosedExt D (k - 1) H) :
    OrientedRows (raw D H i) := by
  intro x y xy yx
  unfold raw at xy yx
  rw [closedReachLe_biUnion_singleton] at xy yx
  obtain ⟨b,hb,by'⟩ := mem_biUnion.mp xy
  obtain ⟨a,ha,ax⟩ := mem_biUnion.mp yx
  have eq := ext.oriented a b (mem_multiResidualSet.mp hb a ax) (mem_multiResidualSet.mp ha b by')
  subst b
  exact (residual_return_eq ext (by omega) hb ax).symm.trans
    (residual_return_eq ext (by omega) ha by')

def Drop (D : V → V → Prop) (k : ℕ) :=
  ∀ X : Finset V, X.Nonempty → X ≠ univ → psiQ D k (closedOut D X) < psiQ D k X

private lemma parent [Nontrivial V] (drop : Drop D k) (v : V) : ∃ u, D u v := by
  let X := (univ : Finset V).erase v
  have off : v ∉ X := notMem_erase _ _
  obtain ⟨x,hx⟩ := exists_ne v
  have ne : X.Nonempty := ⟨x,mem_erase.mpr ⟨hx,mem_univ _⟩⟩
  have small := drop X ne (fun e => off (e.symm ▸ mem_univ _))
  by_contra! none
  have eq : closedOut D X = X := by
    refine Subset.antisymm ?_ subset_union_left
    intro u hu
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    rcases mem_union.mp hu with h | h
    · exact off h
    obtain ⟨_,a,_,e⟩ := mem_filter.mp h
    exact none a e
  rw [eq] at small
  exact (lt_irrefl _ small)

lemma add_steps (D : V → V → Prop) (j : ℕ) (X : Finset V) :
    closedOut D (closedReachLe D j X) = closedReachLe D (j + 1) X := by
  induction j generalizing X with
  | zero =>
    rw [closedReachLe_one]
    congr 1
    ext x
    rw [mem_closedReachLe_iff]
    exact ⟨fun h => h.elim id (by rintro ⟨_,_,_,_,_,_⟩; omega), Or.inl⟩
  | succ j ih => rw [← closedReachLe_closedOut D j X, ih, closedReachLe_closedOut]

theorem steps [Nontrivial V] (hk : 3 ≤ k) (free : IsQFree D (k - 1))
    (ext : ClosedExt D (k - 1) H) (drop : Drop D k) (hi : i ≤ k - 1)
    (v : V) (ne : (multiResidualSet D H i v).Nonempty) :
    psiQ D k (raw D H i v) + i ≤ psiQ D k (multiResidualSet D H i v) := by
  let R := multiResidualSet D H i v
  obtain ⟨u,uv⟩ := parent drop v
  have proper (j : ℕ) (lt : j < i) : closedReachLe D j R ≠ univ := by
    intro eq
    have walk : ∃ b ∈ R, ∃ l, 1 ≤ l ∧ l ≤ j + 1 ∧ hasWalk D l b v := by
      have m : u ∈ closedReachLe D j R := eq.symm ▸ mem_univ _
      rcases mem_closedReachLe_iff.mp m with h | ⟨b,hb,l,hl,le,w⟩
      · exact ⟨u,h,1,le_rfl,by omega,v,uv,rfl⟩
      exact ⟨b,hb,l+1,by omega,by omega,hasWalk_trans w (show hasWalk D 1 u v from ⟨v,uv,rfl⟩)⟩
    obtain ⟨b,hb,l,hl,le,w⟩ := walk
    have r := residual_return_eq ext (by omega) hb (mem_closedReachLe_singleton_iff.mpr
      (.inr ⟨l,hl,by omega,w⟩))
    subst b
    exact free l hl (by omega) v w
  suffices ∀ j ≤ i, psiQ D k (closedReachLe D j R) + j ≤ psiQ D k R from this i le_rfl
  intro j
  induction j with
  | zero =>
    have e : closedReachLe D 0 R = R := by
      ext x
      rw [mem_closedReachLe_iff]
      exact ⟨fun h => h.elim id (by rintro ⟨_,_,_,_,_,_⟩; omega), Or.inl⟩
    simp [e]
  | succ j ih =>
    intro hj
    have a := drop _ (ne.mono (show R ⊆ closedReachLe D j R from subset_union_left)) (proper j hj)
    rw [add_steps] at a
    have b := ih (by omega)
    omega

end
end LeanCH.DirectCapstone.DiagonalRepair
