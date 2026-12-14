import checkpoints.direct_capstone.DirectCH.DiagonalOptimum

/-! # Forcing all but one side of the conflicting long walks -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D P H : V → V → Prop} {k i : ℕ}


/-- Protect every short direction, and every last-layer direction ending off B. -/
def protect (D : V → V → Prop) (k : ℕ) (B : Finset V) (x y : V) :=
  y ∈ closedReachLe D (k - 2) {x} ∨
    y ∈ closedReachLe D (k - 1) {x} ∧ y ∉ B

def Cover (D : V → V → Prop) (k : ℕ) (B : Finset V) :=
  ∀ x y, hasWalk D (k - 1) x y → hasWalk D (k - 1) y x → x ∈ B ∨ y ∈ B

variable {B : Finset V}

theorem protect_ext (hk : 3 ≤ k) (free : IsQFree D (2 * k - 3)) (hit : Cover D k B) :
    ClosedExt D (k - 1) (protect D k B) := by
  have long (x y : V) (xy : protect D k B x y) (ne : x ≠ y) :
      ∃ l, 1 ≤ l ∧ l ≤ k - 1 ∧ hasWalk D l x y ∧ (l = k - 1 → y ∉ B) := by
    rcases xy with h|⟨h,no⟩
    · obtain ⟨l,a,b,c⟩ := (mem_closedReachLe_singleton_iff.mp h).resolve_left ne
      exact ⟨l,a,by omega,c,by omega⟩
    obtain ⟨l,a,b,c⟩ := (mem_closedReachLe_singleton_iff.mp h).resolve_left ne
    exact ⟨l,a,b,c,fun _ => no⟩
  refine ⟨fun _ => Or.inl (mem_closedReachLe_singleton_iff.mpr (.inl rfl)),
    fun _ _ h => Or.inl h, ?_⟩
  intro x y xy yx
  by_contra ne
  obtain ⟨l,a,b,c,n⟩ := long x y xy ne
  obtain ⟨r,d,e,f,m⟩ := long y x yx (Ne.symm ne)
  by_cases short : l + r ≤ 2 * k - 3
  · exact free _ (by omega : 1 ≤ l + r) short x (hasWalk_trans c f)
  have el : l = k - 1 := by omega
  have er : r = k - 1 := by omega
  exact (hit x y (el ▸ c) (er ▸ f)).elim (m er) (n el)

def affected (D : V → V → Prop) (k i : ℕ) (B : Finset V) (x : V) : Prop :=
  ∃ z ∈ B, hasWalk D (k - 1 - i) x z

omit [Fintype V] [DecidableEq V] in
private lemma split_walk (D : V → V → Prop) (a b : ℕ) (x y : V)
    (w : hasWalk D (a + b) x y) :
    ∃ z, hasWalk D a x z ∧ hasWalk D b z y := by
  induction a generalizing x with
  | zero => exact ⟨x,rfl,by simpa using w⟩
  | succ a ih =>
    rw [Nat.succ_add] at w
    obtain ⟨u,xu,uy⟩ := w
    obtain ⟨z,uz,zy⟩ := ih u uy
    exact ⟨z,⟨u,xu,uz⟩,zy⟩

theorem unexposed (hk : 3 ≤ k) (hi : 1 ≤ i) (hi' : i ≤ k - 1)
    (sub : ∀ x y, protect D k B x y → H x y) {x : V}
    (good : ¬ affected D k i B x) :
    x ∈ multiResidualSet D H i x ∧ closedReachLe D (k - 1) {x} ⊆ raw D H i x := by
  have mid (z : V) (a : ℕ) (ha : a ≤ k - 1 - i) (path : hasWalk D a x z) :
      z ∈ multiResidualSet D H i x := by
    apply mem_multiResidualSet.mpr
    intro w wx
    apply sub
    have xz : z ∈ closedReachLe D a {x} := by
      cases a with
      | zero => exact mem_closedReachLe_singleton_iff.mpr (.inl path)
      | succ a => exact mem_closedReachLe_singleton_iff.mpr (.inr ⟨a + 1,by omega,le_rfl,path⟩)
    have h := closedReachLe_trans wx xz
    by_cases eq : a = k - 1 - i
    · exact .inr ⟨closedReachLe_mono_radius D (by omega) _ h,
        fun zB => good ⟨z,zB,eq ▸ path⟩⟩
    exact .inl (closedReachLe_mono_radius D (by omega) _ h)
  have root := mid x 0 (Nat.zero_le _) rfl
  refine ⟨root,fun y hy => ?_⟩
  apply mem_closedReachLe_iff.mpr
  rcases mem_closedReachLe_singleton_iff.mp hy with rfl | ⟨l,a,b,c⟩
  · exact .inl root
  by_cases h : l ≤ i
  · exact .inr ⟨x,root,l,a,h,c⟩
  obtain ⟨z,xz,zy⟩ := split_walk D (l - i) i x y (by rwa [Nat.sub_add_cancel (by omega : i ≤ l)])
  exact .inr ⟨z,mid z (l - i) (by omega) xz,i,hi,le_rfl,zy⟩

end
end LeanCH.DirectCapstone.DiagonalRepair
