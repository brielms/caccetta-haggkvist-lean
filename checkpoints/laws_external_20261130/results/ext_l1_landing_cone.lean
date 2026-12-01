import checkpoints.laws_external_20261130.results.ext_l1_terminal_window
import checkpoints.laws_external_20261130.results.ext_capstone_degree

namespace LeanCH.BR.ExtL1LandingCone
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtRowInduction ClaudeLawS6

/-- Every round adds m rows that reach the target set, until none remain.
A cycle inside A is permitted whenever its induced subgraphs meet the
specified degree bound. -/
private theorem target_front {D : CH.Digraph} {V A B Z : Finset ℕ} {r d m t : ℕ}
    (rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B)
    (degree : ∀ x ∈ A, r ≤ (outN D V x).card)
    (small : ∀ T ⊆ A, T.Nonempty → ∃ x ∈ T, (outN D T x).card < d)
    (price : (B \ Z).card+d+m ≤ r+1) :
    ∃ S ⊆ A, min A.card (m*t) ≤ S.card ∧ ∀ x ∈ S, ∃ z ∈ Z, ∃ n ≤ t, Walk D V x z n := by
  classical
  let R := fun h : ℕ => A.filter (fun x => ∃ z ∈ Z, ∃ n ≤ h, Walk D V x z n)
  have sub (h : ℕ) : R h ⊆ A := filter_subset _ _
  have grow (h : ℕ) : R h ⊆ R (h+1) := by
    intro x xm
    obtain ⟨xa,z,zm,n,nt,walk⟩ := mem_filter.mp xm
    exact mem_filter.mpr ⟨xa,z,zm,n,by omega,walk⟩
  have count (h : ℕ) : min A.card (m*h) ≤ (R h).card := by
    induction h with
    | zero => simp
    | succ h ih =>
      by_cases all : R (h+1)=A
      · rw [all]; exact min_le_left _ _
      let F := A \ R (h+1)
      have nonempty : F.Nonempty := by
        by_contra! none
        exact all (Subset.antisymm (sub _) (sdiff_eq_empty_iff_subset.mp none))
      obtain ⟨x,xf,few⟩ := small F sdiff_subset nonempty
      have xa := (mem_sdiff.mp xf).1
      have late := (mem_sdiff.mp xf).2
      have cover : outN D V x ⊆ ((outN D F x) ∪ (R (h+1) \ R h)) ∪ (B \ Z) := by
        intro y yo
        obtain ⟨yv,xy⟩ := mem_outN.mp yo
        have away : y ∉ Z := fun yz => late (mem_filter.mpr ⟨xa,y,yz,1,by omega,.step yv xy (.refl y)⟩)
        have past : y ∉ R h := by
          intro ym
          obtain ⟨_,z,zm,n,nt,path⟩ := mem_filter.mp ym
          exact late (mem_filter.mpr ⟨xa,z,zm,n+1,by omega,.step yv xy path⟩)
        rcases mem_union.mp (rows x xa yo) with ya | yb
        · by_cases next : y ∈ R (h+1)
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨next,past⟩))
          exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨ya,next⟩,xy⟩))
        exact mem_union_right _ (mem_sdiff.mpr ⟨yb,away⟩)
      have lim := (card_le_card cover).trans (card_union_le _ _)
      have inner := card_union_le (outN D F x) (R (h+1) \ R h)
      have base := degree x xa
      have add := card_sdiff_add_card_eq_card (grow h)
      have room := card_le_card (sub (h+1))
      rw [Nat.mul_succ]
      omega
  exact ⟨R t,sub _,count t,fun _ xm => (mem_filter.mp xm).2⟩

theorem reaches_targets {D : CH.Digraph} {V A B Z : Finset ℕ} {r d m t : ℕ}
    (rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B)
    (degree : ∀ x ∈ A, r ≤ (outN D V x).card)
    (small : ∀ T ⊆ A, T.Nonempty → ∃ x ∈ T, (outN D T x).card < d)
    (price : (B \ Z).card+d+m ≤ r+1) (capacity : A.card ≤ m*t) :
    ∀ x ∈ A, ∃ z ∈ Z, ∃ n ≤ t, Walk D V x z n := by
  obtain ⟨S,sa,n,paths⟩ := target_front (t := t) rows degree small price
  have eq : S=A := eq_of_subset_of_card_le sa (by simpa [min_eq_left capacity] using n)
  exact eq ▸ paths

private theorem core_sparse {D : CH.Digraph} {V A : Finset ℕ} {q d : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (ch : CHdegAt q d) (order : A.card ≤ q*d) :
    ∀ T ⊆ A, T.Nonempty → ∃ y ∈ T, (outN D T y).card < d := by
  intro T ta ne
  by_contra! enough
  have gt := ch D T ne enough (free.mono_set (ta.trans av))
  have bound := (card_le_card ta).trans order
  omega

/-- Cone size for one landing vertex, aggregating all possible positive
short walks from the following shell. No earlier shell statistics enter. -/
theorem return_cap {D : CH.Digraph} {V A B Z : Finset ℕ} {q r d m t s x : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (rows : ∀ z ∈ A, outN D V z ⊆ A ∪ B)
    (deg : ∀ z ∈ A, r ≤ (outN D V z).card) (ch : CHdegAt q d)
    (order : A.card ≤ q*d) (capacity : A.card ≤ m*t) (clock : t+s ≤ q)
    (xm : x ∈ A) (zb : Z ⊆ B)
    (back : ∀ z ∈ Z, ∃ n, 1 ≤ n ∧ n ≤ s ∧ Walk D V z x n) :
    Z.card+r+2 ≤ B.card+d+m := by
  classical
  by_contra! big
  have split := card_sdiff_add_card_eq_card zb
  obtain ⟨z,zm,n,nt,path⟩ := reaches_targets rows deg (core_sparse free av ch order) (by omega : (B \ Z).card+d+m ≤ r+1)
    capacity x xm
  obtain ⟨l,l1,ls,go⟩ := back z zm
  exact free x _ (by omega) (by omega) (path.append go)

/-- If every vertex of Z returns to every vertex of H, each additional
target-reach round must leave all of H outside it. -/
theorem rectangle_budget {D : CH.Digraph} {V A B Z H : Finset ℕ} {q r d t s : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (rows : ∀ z ∈ A, outN D V z ⊆ A ∪ B)
    (deg : ∀ z ∈ A, r ≤ (outN D V z).card) (ch : CHdegAt q d) (order : A.card ≤ q*d)
    (clock : t+s ≤ q) (ha : H ⊆ A) (ne : H.Nonempty)
    (back : ∀ z ∈ Z, ∀ h ∈ H, ∃ n, 1 ≤ n ∧ n ≤ s ∧ Walk D V z h n) :
    H.card + (r+1-((B \ Z).card+d))*t ≤ A.card := by
  classical
  let m := r+1-((B \ Z).card+d)
  change H.card+m*t ≤ A.card
  by_cases affordable : (B \ Z).card+d ≤ r+1
  · obtain ⟨S,sa,n,paths⟩ := target_front (Z := Z) (m := m) (t := t) rows deg (core_sparse free av ch order)
      (by dsimp [m]; omega)
    have dj : Disjoint H S := disjoint_left.mpr (fun x xh xs => by
      obtain ⟨z,zm,l,lt,forward⟩ := paths x xs
      obtain ⟨n,n1,ns,reverse⟩ := back z zm x xh
      exact free x _ (by omega) (by omega) (forward.append reverse))
    have total := card_le_card (union_subset ha sa)
    rw [card_union_of_disjoint dj] at total
    have pos := card_pos.mpr ne
    omega
  have zero : m=0 := by dsimp [m]; omega
  simpa [zero] using card_le_card ha

/-- Every BFS ancestor of a raw row reaches all its actual heads in an
earlier clean core. The order bill retains the number of those heads. -/
theorem back_row_budget {D : CH.Digraph} {V Z : Finset ℕ} {u q r j t s d v : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (ch : CHdegAt q d) (order : (Yc D V (bfs D V u) j).card ≤ q*d)
    (clock : t+s+1 ≤ q) (back : (outN D V v ∩ Yc D V (bfs D V u) j).Nonempty)
    (desc : ∀ z ∈ Z, ∃ l ≤ s, Walk D V z v l) :
    (outN D V v ∩ Yc D V (bfs D V u) j).card +
      (r+1-((bfs D V u (j+1) \ Z).card+d))*t ≤ (Yc D V (bfs D V u) j).card := by
  let A := Yc D V (bfs D V u) j
  have av : A ⊆ V := (show A ⊆ bfs D V u j from sdiff_subset).trans (bfs_sub hu j)
  apply rectangle_budget (s := s+1) free av (fun _ ym => Yc_closed ym)
    (fun z zm => deg z (av zm)) ch order (by omega) inter_subset_right back
  intro z zm h hh
  obtain ⟨l,ls,path⟩ := desc z zm
  obtain ⟨hv,vh⟩ := mem_outN.mp (mem_inter.mp hh).1
  exact ⟨l+1,by omega,by omega,path.snoc hv vh⟩

/-- In a core of at most q vertices, the entire half-depth return cone
costs at most the next shell excess plus one. -/
theorem narrow_core_cap {D : CH.Digraph} {V Z : Finset ℕ} {u q r j s x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (xm : x ∈ Yc D V (bfs D V u) j) (order : (Yc D V (bfs D V u) j).card ≤ q)
    (clock : 2*s ≤ q) (zb : Z ⊆ bfs D V u (j+1))
    (back : ∀ z ∈ Z, ∃ n, 1 ≤ n ∧ n ≤ s ∧ Walk D V z x n) :
    Z.card+r ≤ (bfs D V u (j+1)).card+1 := by
  let A := Yc D V (bfs D V u) j
  have av : A ⊆ V := (show A ⊆ bfs D V u j from sdiff_subset).trans (bfs_sub hu j)
  have h := return_cap (m := 2) (t := q-s) free av (fun _ ym => Yc_closed ym)
    (fun z zm => deg z (av zm)) base_one (by simpa using order) (by dsimp [A]; omega) (by omega) xm zb back
  omega

/-- A cyclic landing core with at most q+22 vertices can lose at most
three additional sources when q ≥ 44. -/
theorem cyclic_core_cap {D : CH.Digraph} {V Z : Finset ℕ} {u q r j s x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (q44 : 44 ≤ q) (xm : x ∈ Yc D V (bfs D V u) j)
    (order : (Yc D V (bfs D V u) j).card ≤ q+22)
    (clock : 2*s ≤ q) (zb : Z ⊆ bfs D V u (j+1))
    (back : ∀ z ∈ Z, ∃ n, 1 ≤ n ∧ n ≤ s ∧ Walk D V z x n) :
    Z.card+r ≤ (bfs D V u (j+1)).card+3 := by
  let A := Yc D V (bfs D V u) j
  have av : A ⊆ V := (show A ⊆ bfs D V u j from sdiff_subset).trans (bfs_sub hu j)
  have h := return_cap (d := 2) (m := 3) (t := q-s) free av (fun _ ym => Yc_closed ym)
    (fun z zm => deg z (av zm)) (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))
    (by dsimp [A]; omega) (by dsimp [A]; omega) (by omega) xm zb back
  omega

#print axioms reaches_targets
#print axioms return_cap
#print axioms rectangle_budget
#print axioms back_row_budget
#print axioms narrow_core_cap
#print axioms cyclic_core_cap
end LeanCH.BR.ExtL1LandingCone
