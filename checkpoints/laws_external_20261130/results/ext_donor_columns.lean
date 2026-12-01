import checkpoints.laws_external_20261130.results.ext_pair_theorem

namespace LeanCH.BR.ExtDonorColumns
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- A walk with the layer-dependent deadline can visit a deleted top-shell
vertex only at its end or one edge before its end. -/
theorem safe_walk {D : CH.Digraph} {V H : Finset ℕ} {u q k y x n : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (hq : k+1 ≤ q) (del : H ⊆ bfs D V u k)
    (road : Walk D (puncture D V u k) y x n) :
    ∀ j, y ∈ puncture D V u j → j+n ≤ k+1 → x ∉ H → (∀ h ∈ H, D h x ≠ true) →
      y ∉ H ∧ Walk D (puncture D V u k \ H) y x n := by
  induction road with
  | refl y => intro _ _ _ absent _; exact ⟨absent,.refl _⟩
  | @step y v x n vm edge road ih =>
    intro j yj time absent clear
    have vv : v ∈ V := by
      obtain ⟨i,_,vi⟩ := mem_biUnion.mp vm
      exact bfs_sub hu i vi
    have vj := puncture_step free hu (by omega : j+1 ≤ q) yj (mem_outN.mpr ⟨vv,edge⟩)
    obtain ⟨vn,tail⟩ := ih (j+1) vj (by omega) absent clear
    refine ⟨?_,.step (mem_sdiff.mpr ⟨vm,vn⟩) edge tail⟩
    intro yh
    obtain ⟨i,ij,yi⟩ := mem_biUnion.mp yj
    have ik : i=k := by
      by_contra ne
      exact disjoint_left.mp (bfs_disj i k ne) yi (del yh)
    have := (mem_Icc.mp ij).2
    have nz : n=0 := by omega
    subst n
    cases road
    exact clear y yh edge

/-- The entire original incoming column survives a lawful deletion at
any retained centre outside the immediate out-neighborhood of the deletion. -/
theorem column_cap {D : CH.Digraph} {V H W A : Finset ℕ} {u q k d x b : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k+1 ≤ q) (del : H ⊆ bfs D V u k)
    (kept : puncture D V u k \ H ⊆ W) (wv : W ⊆ V)
    (positive : ∀ v ∈ W, 1 ≤ (outN D W v).card)
    (cost : W.card + ∑ v ∈ W, (d-(outN D W v).card) ≤ b)
    (xu : x ∈ puncture D V u k) (absent : x ∉ H) (clear : ∀ h ∈ H, D h x ≠ true)
    (d2 : 2 ≤ d) (dq : d ≤ q) (win : 2*d-5 ≤ q) (dk : d ≤ k+2)
    (pred : ∀ y ∈ A, y ∈ puncture D V u k ∧ ExtPairPaths.Rel D V u k y x) :
    A.card+1+d*(q-k) ≤ b := by
  classical
  have xw := kept (mem_sdiff.mpr ⟨xu,absent⟩)
  have incl : insert x A ⊆ inBall D W x k := by
    intro y hy
    rcases mem_insert.mp hy with rfl | old
    · exact mem_filter.mpr ⟨xw,decide_eq_true (mem_ball.mpr ⟨xw,0,by omega,.refl _⟩)⟩
    obtain ⟨_,j,j1,jk,yj,n,nb,road⟩ := (pred y old).2
    have yp : y ∈ puncture D V u j := mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,le_rfl⟩,yj⟩
    obtain ⟨yn,walk⟩ := safe_walk free hu kq del road j yp (by omega) absent clear
    have yw := kept (mem_sdiff.mpr ⟨(pred y old).1,yn⟩)
    exact mem_filter.mpr ⟨yw,decide_eq_true (mem_ball.mpr ⟨xw,n,by omega,walk.mono kept⟩)⟩
  have size := card_le_card incl
  have fresh : x ∉ A := fun xx => (pred x xx).2.1 rfl
  rw [card_insert_of_notMem fresh] at size
  have bound := ExtCompletedInball.completed_inball_cut (free.mono_set wv) positive xw d2 dq win
    (by omega : q-k+k ≤ q) (by omega : q-k ≤ q-d+2)
  change A.card+1+d*(q-k) ≤ b
  omega

#print axioms safe_walk
#print axioms column_cap
end LeanCH.BR.ExtDonorColumns
