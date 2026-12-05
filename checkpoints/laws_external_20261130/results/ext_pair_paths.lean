import checkpoints.laws_external_20261130.results.ext_pair_cap

namespace LeanCH.BR.ExtPairPaths
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

private theorem mono {D : CH.Digraph} {V : Finset ℕ} {u i j : ℕ} (ij : i ≤ j) :
    puncture D V u i ⊆ puncture D V u j := by
  intro x hx
  obtain ⟨p,hp,px⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨(mem_Icc.mp hp).1,(mem_Icc.mp hp).2.trans ij⟩,px⟩

private theorem endpoint {D : CH.Digraph} {V : Finset ℕ} {u q y z n : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (w : Walk D V y z n) :
    ∀ j, y ∈ puncture D V u j → j+n ≤ q → z ∈ puncture D V u (j+n) := by
  induction w with
  | refl y => intro j yj _; exact yj
  | @step y v z n vv arc road ih =>
    intro j yj bound
    have zn := ih (j+1) (puncture_step free hu (by omega) yj (mem_outN.mpr ⟨vv,arc⟩)) (by omega)
    rwa [show j+1+n=j+(n+1) by omega] at zn

private theorem inside {D : CH.Digraph} {V : Finset ℕ} {u q k y z n : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k + 1 ≤ q) (w : Walk D V y z n) :
    ∀ j, j ≤ k → y ∈ puncture D V u j → j+n ≤ k+1 → z ∈ puncture D V u k →
    Walk D (puncture D V u k) y z n := by
  induction w with
  | refl y => intros; exact .refl _
  | @step y v z n vv arc road ih =>
    intro j jk yj bound zk
    cases n with
    | zero =>
      cases road
      exact .step zk arc (.refl _)
    | succ n =>
      have vj := puncture_step free hu (by omega : j+1 ≤ q) yj (mem_outN.mpr ⟨vv,arc⟩)
      exact .step (mono (by omega : j+1 ≤ k) vj) arc (ih (j+1) (by omega) vj (by omega) zk)

/-- Reachability in the retained puncture with the source shell's budget. -/
def Rel (D : CH.Digraph) (V : Finset ℕ) (u k y x : ℕ) : Prop :=
  y ≠ x ∧ ∃ j, 1 ≤ j ∧ j ≤ k ∧ y ∈ bfs D V u j ∧
    ∃ n ≤ k+1-j, Walk D (puncture D V u k) y x n

theorem row_lower {D : CH.Digraph} {V : Finset ℕ} {q r u k j y : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k + 1 ≤ q) (j1 : 1 ≤ j) (jk : j ≤ k)
    (yj : y ∈ bfs D V u j)
    (lower : r * (k + 1 - j) ≤ (puncture D V y (k + 1 - j)).card) :
    ∃ P ⊆ puncture D V u k, (∀ x ∈ P, Rel D V u k y x) ∧
      r*(k+1-j) ≤ P.card+(bfs D V u (k+1)).card := by
  classical
  let U := puncture D V u k
  let N := bfs D V u (k+1)
  let P := U.filter (fun x => Rel D V u k y x)
  let b := k+1-j
  have yj' : y ∈ puncture D V u j := mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,le_rfl⟩,yj⟩
  have cover : ball D V y b ⊆ insert y (P∪N) := by
    intro x hx
    by_cases eq : x=y
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨_,n,nb,road⟩ := mem_ball.mp hx
    have short : j+n ≤ k+1 := by dsimp [b] at nb; omega
    have loc := mono short (endpoint free hu road j yj' (by omega))
    rw [puncture_succ] at loc
    apply mem_insert_of_mem
    rcases mem_union.mp loc with xu | xn
    · exact mem_union_left _ (mem_filter.mpr ⟨xu,Ne.symm eq,j,j1,jk,yj,n,nb,inside free hu kq road j jk yj' short xu⟩)
    · exact mem_union_right _ xn
  have card := (card_le_card cover).trans (card_insert_le _ _)
  have total := card_union_le P N
  rw [ball_card_bfs (bfs_sub hu _ yj),← puncture_card] at card
  exact ⟨P,filter_subset _ _,fun x hx => (mem_filter.mp hx).2,by change r*b ≤ P.card+N.card; change r*b ≤ (puncture D V y b).card at lower; omega⟩

theorem asymm {D : CH.Digraph} {V : Finset ℕ} {u q k y x : ℕ} (free : QFree D V q)
    (hu : u ∈ V) (half : 2 * k ≤ q) (yx : Rel D V u k y x) : ¬Rel D V u k x y := by
  rintro ⟨_,i,i1,_,_,m,mb,rev⟩
  obtain ⟨ne,j,j1,_,_,n,nb,fwd⟩ := yx
  have pos : 0<n := by
    rcases Nat.eq_zero_or_pos n with eq | h
    · exfalso
      subst eq
      cases fwd
      exact ne rfl
    · exact h
  have sub : puncture D V u k ⊆ V := by
    intro v hv
    obtain ⟨l,_,vl⟩ := mem_biUnion.mp hv
    exact bfs_sub hu l vl
  exact free y (n+m) (by omega) (by omega) ((fwd.append rev).mono sub)

theorem column_walk {D : CH.Digraph} {V : Finset ℕ} {u k y x : ℕ}
    (yx : Rel D V u k y x) : y ∈ puncture D V u k ∧ y ≠ x ∧ ∃ n ≤ k, Walk D (puncture D V u k) y x n := by
  obtain ⟨ne,j,j1,jk,yj,n,nb,road⟩ := yx
  exact ⟨mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,jk⟩,yj⟩,ne,n,by omega,road⟩

#print axioms row_lower
#print axioms asymm
#print axioms column_walk
end LeanCH.BR.ExtPairPaths
