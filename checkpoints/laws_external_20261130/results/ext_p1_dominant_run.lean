import checkpoints.laws_external_20261130.results.ext_p1_local_window

namespace LeanCH.BR.ExtP1LocalWindow
open Finset BRq2 BRq3 ExtTightDipAndWindow

/-- A failed window on the weak-slack row carries strictly more than half of
the entire positive budget, and its excess plus its height exceeds the slack. -/
theorem dominant_run {L : ℕ → Finset ℕ} {q r K X : ℕ}
    (mass : (∑ i ∈ Icc 1 (K-1), ((L i).card-r)) ≤ X) (slack : r+X+1 ≤ q)
    (bad : ¬RunsPay L q r K) :
    ∃ B P, 1 ≤ B ∧ B < P ∧ P < K ∧ (L B).card=r ∧
      (∀ i, B < i → i ≤ P → r < (L i).card) ∧
      let a := ∑ i ∈ Icc B P, ((L i).card-r)
      P-B ≤ a ∧ a ≤ X ∧ q+2 ≤ r+a+(P-B) ∧ X+3 ≤ 2*a := by
  classical
  unfold RunsPay at bad
  push Not at bad
  obtain ⟨B,P,b1,bp,pk,flat,run,fail⟩ := bad
  refine ⟨B,P,b1,bp,pk,flat,run,?_⟩
  let e := fun i => (L i).card-r
  let s := Icc B P
  have amt := (sum_le_sum_of_subset_of_nonneg (f := e)
    (Icc_subset_Icc b1 (show P ≤ K-1 by omega)) (fun _ _ _ => Nat.zero_le _)).trans mass
  have ones : ∀ i ∈ Icc (B+1) P, 1 ≤ e i := by
    intro i im
    obtain ⟨lo,hi⟩ := mem_Icc.mp im
    have := run i (by omega) hi
    dsimp [e]; omega
  have len : P-B ≤ ∑ i ∈ s,e i := by
    have first := sum_le_sum ones
    have more := sum_le_sum_of_subset_of_nonneg (f := e)
      (Icc_subset_Icc (show B ≤ B+1 by omega) (show P ≤ P from le_rfl)) (fun _ _ _ => Nat.zero_le _)
    simpa [s] using first.trans more
  change r+(∑ i ∈ s,e i)+max 1 (P-B-1) > q at fail
  change (∑ i ∈ s,e i) ≤ X at amt
  change P-B ≤ (∑ i ∈ s,e i) ∧ (∑ i ∈ s,e i) ≤ X ∧
    q+2 ≤ r+(∑ i ∈ s,e i)+(P-B) ∧ X+3 ≤ 2*(∑ i ∈ s,e i)
  exact ⟨len,amt,by omega,by omega⟩

theorem disjoint_dominant_impossible {S T U : Finset ℕ} {e : ℕ → ℕ} {X : ℕ}
    (mass : (∑ i ∈ U,e i) ≤ X) (su : S ⊆ U) (tu : T ⊆ U)
    (dis : Disjoint S T)
    (first : X+3 ≤ 2*∑ i ∈ S,e i) (second : X+3 ≤ 2*∑ i ∈ T,e i) : False := by
  have tot := (sum_le_sum_of_subset_of_nonneg (f := e) (union_subset su tu)
    (fun _ _ _ => Nat.zero_le _)).trans mass
  rw [sum_union dis] at tot
  omega

/-- A putative dip at budget three has one +1,+1,+1 block; every other
preceding shell has zero positive excess. -/
theorem three_unit_profile {D : CH.Digraph} {V : Finset ℕ} {u q r K C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card=r) (time : K+1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K-1), ((bfs D V u i).card-r)) ≤ 3)
    (tri : 2*r ≤ C*(C+1)) (fit : C+3 ≤ r) (slack : r+4 ≤ q)
    (clock : K-2+C+6 ≤ q) (fail : (bfs D V u K).card < r) (k1 : 1 ≤ K) :
    ∃ B, 1 ≤ B ∧ B+3 < K ∧ (bfs D V u B).card=r ∧
      ∀ i ∈ Icc 1 (K-1), (bfs D V u i).card-r = if i ∈ Icc (B+1) (B+3) then 1 else 0 := by
  classical
  let L := bfs D V u
  have no : ¬RunsPay L q r K := by
    intro ok
    have all := no_dip_of_runs (X := 3) free hu degree r3 root time mass tri fit slack ok clock
    exact fail.not_ge (all K k1 le_rfl)
  obtain ⟨B,P,b1,bp,pk,flat,run,la,amt,charge,maj⟩ := dominant_run mass slack no
  let e := fun i => (L i).card-r
  let A := Icc 1 (K-1)
  let R := Icc (B+1) (B+3)
  have eq : P=B+3 := by omega
  subst P
  have sa : R ⊆ A := Icc_subset_Icc (by omega) (by omega)
  have each (i : ℕ) (_ : i ∈ A) : (if i ∈ R then 1 else 0) ≤ e i := by
    split
    next im =>
      obtain ⟨lo,hi⟩ := mem_Icc.mp im
      have := run i (by omega) hi
      change 1 ≤ (bfs D V u i).card-r
      omega
    exact Nat.zero_le _
  have count : (∑ i ∈ A, if i ∈ R then 1 else 0)=3 := by
    rw [←sum_filter]
    have eq : A.filter (fun i => i ∈ R)=R := by
      ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sa h,h⟩⟩
    rw [eq]
    simp [R]
  have same : (∑ i ∈ A, if i ∈ R then 1 else 0) = ∑ i ∈ A,e i :=
    le_antisymm (sum_le_sum each) (count ▸ mass)
  refine ⟨B,b1,pk,flat,fun i im => ((sum_eq_sum_iff_of_le each).mp same i im).symm⟩

#print axioms dominant_run
#print axioms disjoint_dominant_impossible
#print axioms three_unit_profile
end LeanCH.BR.ExtP1LocalWindow
