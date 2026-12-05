import checkpoints.laws_external_20261130.results.ext_recentered_floor

namespace LeanCH.BR.ExtPairCap
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- Arbitrary-centre §4 on the actual induced puncture. Pred can be the
entire column of the variable-radius reach relation, or any subset of it. -/
theorem pair_column_cap {D : CH.Digraph} {V Pred : Finset ℕ} {u q r k h e d x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hp : 1 ≤ h) (hn : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h)
    (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q)
    (d2 : 2 ≤ d) (dq : d ≤ q) (win : 2 * d - 5 ≤ q) (dk : d ≤ k + 2)
    (short : (bfs D V u (k + 2)).card + e < r) (xu : x ∈ puncture D V u k)
    (pred : ∀ y ∈ Pred, y ∈ puncture D V u k ∧ y ≠ x ∧
      ∃ n ≤ k, Walk D (puncture D V u k) y x n) :
    Pred.card+1+d*(q-k) ≤ (puncture D V u k).card+h+h*(d-(e+1))+((bfs D V u (k+1)).card-q) := by
  classical
  obtain ⟨W,uw,wv,_,pos,cost⟩ := ExtWideSegment.failure_retained_budget_of_budget
    free hu deg kq nq hp hn width safe (by omega : 1 ≤ d) short
  have right := ExtCompletedInball.completed_inball_cut (free.mono_set wv) pos (uw xu)
    d2 dq win (by omega : q-k+k ≤ q) (by omega : q-k ≤ q-d+2)
  have incl : insert x Pred ⊆ inBall D W x k := by
    intro y hy
    rcases mem_insert.mp hy with rfl | old
    · exact mem_filter.mpr ⟨uw xu,decide_eq_true (mem_ball.mpr ⟨uw xu,0,by omega,.refl _⟩)⟩
    obtain ⟨yu,_,n,nk,w⟩ := pred y old
    exact mem_filter.mpr ⟨uw yu,decide_eq_true (mem_ball.mpr ⟨uw xu,n,nk,w.mono uw⟩)⟩
  have size := card_le_card incl
  have fresh : x ∉ Pred := fun h => (pred x h).2.1 rfl
  rw [card_insert_of_notMem fresh] at size
  omega

#print axioms pair_column_cap
end LeanCH.BR.ExtPairCap
