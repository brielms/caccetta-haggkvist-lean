import checkpoints.laws_external_20261130.results.ext_l1_landing_cone

namespace LeanCH.BR.ExtL1LandingIntegral
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtRowInduction ClaudeLawS6

/-- The target set may grow as its return time increases. All targets at
stage i return to every landing in H within b+i positive steps. -/
theorem rectangle_sum {D : CH.Digraph} {V A B H : Finset ℕ} {Z : ℕ → Finset ℕ} {q r d b T : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B)
    (deg : ∀ x ∈ A, r ≤ (outN D V x).card) (ch : CHdegAt q d) (order : A.card ≤ q*d)
    (clock : b+T ≤ q) (ha : H ⊆ A) (hne : H.Nonempty)
    (back : ∀ i, i<T → ∀ z ∈ Z i, ∀ x ∈ H, ∃ n, 1 ≤ n ∧ n ≤ b+i ∧ Walk D V z x n) :
    H.card + (∑ i ∈ range T, (r+1-((B \ Z i).card+d))) ≤ A.card := by
  classical
  let G := fun i x => ∀ h ∈ H, ∃ n, 1 ≤ n ∧ n ≤ b+i ∧ Walk D V x h n
  let R := fun i : ℕ => A.filter (G i)
  let m := fun i => r+1-((B \ Z i).card+d)
  have sub (i : ℕ) : R i ⊆ A := filter_subset _ _
  have grow (i : ℕ) : R i ⊆ R (i+1) := by
    intro x xm
    refine mem_filter.mpr ⟨(mem_filter.mp xm).1,?_⟩
    intro h hm
    obtain ⟨n,n1,ni,go⟩ := (mem_filter.mp xm).2 h hm
    exact ⟨n,n1,by omega,go⟩
  have disj (i : ℕ) (it : i ≤ T) : Disjoint H (R i) := by
    apply disjoint_left.mpr
    intro x xh xm
    obtain ⟨n,n1,ni,cycle⟩ := (mem_filter.mp xm).2 x xh
    exact free x n n1 (by omega) cycle
  have step (i : ℕ) (it : i<T) : (R i).card + m i ≤ (R (i+1)).card := by
    let F := A \ R (i+1)
    have ne : F.Nonempty := by
      obtain ⟨h,hm⟩ := hne
      exact ⟨h,mem_sdiff.mpr ⟨ha hm,disjoint_left.mp (disj (i+1) (by omega)) hm⟩⟩
    obtain ⟨x,xf,few⟩ : ∃ x ∈ F, (outN D F x).card < d := by
      by_contra! enough
      have high := ch D F ne enough (free.mono_set (sdiff_subset.trans av))
      have upper := (card_le_card (show F ⊆ A from sdiff_subset)).trans order
      omega
    obtain ⟨xa,late⟩ := mem_sdiff.mp xf
    have cover : outN D V x ⊆ ((outN D F x) ∪ (R (i+1) \ R i)) ∪ (B \ Z i) := by
      intro y yo
      obtain ⟨yv,xy⟩ := mem_outN.mp yo
      have avoid (yg : G i y) : False := by
        apply late
        apply mem_filter.mpr
        refine ⟨xa,fun h hm => ?_⟩
        obtain ⟨n,n1,ni,go⟩ := yg h hm
        exact ⟨n+1,by omega,by omega,.step yv xy go⟩
      rcases mem_union.mp (rows x xa yo) with ya | yb
      · by_cases next : y ∈ R (i+1)
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨next,fun old => avoid (mem_filter.mp old).2⟩))
        exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨ya,next⟩,xy⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨yb,fun yz => avoid (back i it y yz)⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    have interior := card_union_le (outN D F x) (R (i+1) \ R i)
    have add := card_sdiff_add_card_eq_card (grow i)
    have degree := deg x xa
    dsimp [m]
    omega
  have count (i : ℕ) (it : i ≤ T) : (∑ j ∈ range i, m j) ≤ (R i).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (step i (by omega))
  have budget := card_le_card (union_subset ha (sub T))
  rw [card_union_of_disjoint (disj T le_rfl)] at budget
  exact (Nat.add_le_add_left (count T le_rfl) _).trans budget

/-- At stage i, each possible ancestor may use i steps and then the single
return edge of the actual row. The price sums their separate time bands. -/
theorem row_ancestor_sum {D : CH.Digraph} {V : Finset ℕ} {Z : ℕ → Finset ℕ} {u q r j T d v : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (ch : CHdegAt q d) (order : (Yc D V (bfs D V u) j).card ≤ q*d)
    (clock : T+1 ≤ q) (back : (outN D V v ∩ Yc D V (bfs D V u) j).Nonempty)
    (desc : ∀ i, i<T → ∀ z ∈ Z i, ∃ l ≤ i, Walk D V z v l) :
    (outN D V v ∩ Yc D V (bfs D V u) j).card +
      (∑ i ∈ range T, (r+1-((bfs D V u (j+1) \ Z i).card+d))) ≤ (Yc D V (bfs D V u) j).card := by
  let A := Yc D V (bfs D V u) j
  have av : A ⊆ V := (show A ⊆ bfs D V u j from sdiff_subset).trans (bfs_sub hu j)
  apply rectangle_sum (b := 1) free av (fun _ ym => Yc_closed ym)
    (fun z zm => deg z (av zm)) ch order (by omega) inter_subset_right back
  intro i it z zm h hh
  obtain ⟨l,lt,walk⟩ := desc i it z zm
  obtain ⟨hv,vh⟩ := mem_outN.mp (mem_inter.mp hh).1
  exact ⟨l+1,by omega,by omega,walk.snoc hv vh⟩

#print axioms rectangle_sum
#print axioms row_ancestor_sum
end LeanCH.BR.ExtL1LandingIntegral
