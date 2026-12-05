import checkpoints.laws_external_20261130.results.ext_l1_height_three

namespace LeanCH.BR.ExtL1TwoSourceHoles
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtL1Geometry ExtL1Cases

/-- From a source missing at most m vertices in a ranked set, any target
reachable from a directly hit vertex is reachable within m+1 edges. -/
theorem short_last_hit {D : CH.Digraph} {V X : Finset ℕ} {s y z n m : ℕ} {rank : ℕ → ℕ}
    (xv : X ⊆ V) (order : ∀ x ∈ X, ∀ w ∈ X, D x w = true → rank x < rank w)
    (holes : (X \ outN D X s).card ≤ m) (ym : y ∈ X)
    (direct : D s y = true) (path : Walk D X y z n) :
    ∃ l, 1 ≤ l ∧ l ≤ m+1 ∧ Walk D V s z l := by
  classical
  let M := X \ outN D X s
  have mv : M ⊆ V := sdiff_subset.trans xv
  have orderM (a : ℕ) (am : a ∈ M) (b : ℕ) (bm : b ∈ M) := order a (mem_sdiff.mp am).1 b (mem_sdiff.mp bm).1
  have miss {x : ℕ} (xm : x ∈ X) (no : D s x ≠ true) : x ∈ M :=
    mem_sdiff.mpr ⟨xm, fun edge => no (mem_outN.mp edge).2⟩
  have dich {a b k : ℕ} (p : Walk D X a b k) (am : a ∈ X) :
      (∃ l, 1 ≤ l ∧ l ≤ m+1 ∧ Walk D V s b l) ∨ (a ∈ M ∧ ∃ l, Walk D M a b l) := by
    induction p with
    | refl a =>
      by_cases edge : D s a=true
      · exact Or.inl ⟨1,le_rfl,by omega,.step (xv am) edge (.refl _)⟩
      exact Or.inr ⟨miss am edge,0,.refl _⟩
    | @step a x b k xm ax _ ih =>
      rcases ih xm with hit | ⟨outside,l,p⟩
      · exact Or.inl hit
      by_cases edge : D s a=true
      · have lb := ExtUniformFar.walk_rank orderM p outside
        have upper := ExtUniformFar.above_card_lt (h := rank) outside
        change M.card ≤ m at holes
        exact Or.inl ⟨l+1+1,by omega,by omega,.step (xv am) edge (.step (mv outside) ax (p.mono mv))⟩
      exact Or.inr ⟨miss am edge,l+1,.step outside ax p⟩
  exact (dich path ym).resolve_right (fun h => (mem_sdiff.mp h.1).2 (mem_outN.mpr ⟨ym,direct⟩))

/-- Two separated cycle sources that each miss at most m vertices of X
cannot both reach a sink in X when every cycle-blind row stays active. -/
theorem two_source_sink {D : CH.Digraph} {V C X S : Finset ℕ} {q g m : ℕ} {F : ℕ → ℕ}
    (c : Circuit D V C q g F) (sc : S ⊆ C) (xv : X ⊆ V) (size : X.card ≤ q)
    (common : 2 * m < X.card) (holes : ∀ a ∈ S, (X \ outN D X a).card ≤ m)
    (sources : g - q + m+1 < S.card) (spacing : 2 * (g - q + m+1) ≤ g) (clock : m + 2 ≤ q)
    : ∃ z ∈ X, (∀ w ∈ X, D z w ≠ true) ∧ (∀ y ∈ C, D z y ≠ true) ∧
      ∃ i < g, ∃ l ≤ m+1, Walk D V (F i) z l := by
  classical
  let I := (range g).filter (fun i => F i ∈ S)
  have cover : S ⊆ I.image F := by
    intro x xs
    obtain ⟨i,ig,rfl⟩ := c.rep (sc xs)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ig,xs⟩,rfl⟩
  obtain ⟨i,ii,j,ji,ij,apart,wrap⟩ := gap_pair (I := I) (filter_subset _ _)
    (sources.trans_le ((card_le_card cover).trans card_image_le)) spacing (by omega)
  have fi := (mem_filter.mp ii).2
  have fj := (mem_filter.mp ji).2
  have ig := mem_range.mp (mem_filter.mp ii).1
  have jg := mem_range.mp (mem_filter.mp ji).1
  have rem (k : ℕ) : X \ outN D X (F k) ⊆ X := sdiff_subset
  have uniqueHit : ∃ y ∈ X, D (F i) y=true ∧ D (F j) y=true := by
    have bd := card_union_le (X \ outN D X (F i)) (X \ outN D X (F j))
    have li := holes _ fi
    have lj := holes _ fj
    have spare := card_sdiff_add_card_eq_card (union_subset (rem i) (rem j))
    obtain ⟨y,ym⟩ := card_pos.mp (by omega : 0 < (X \ ((X \ outN D X (F i)) ∪ (X \ outN D X (F j)))).card)
    obtain ⟨yx,stay⟩ := mem_sdiff.mp ym
    refine ⟨y,yx,?_,?_⟩
    · by_contra no
      exact stay (mem_union_left _ (mem_sdiff.mpr ⟨yx,fun h => no (mem_outN.mp h).2⟩))
    · by_contra no
      exact stay (mem_union_right _ (mem_sdiff.mpr ⟨yx,fun h => no (mem_outN.mp h).2⟩))
  obtain ⟨y,yx,iy,jy⟩ := uniqueHit
  obtain ⟨rank,order⟩ := exists_rank X (c.free.mono_set xv) size
  obtain ⟨z,zm,_,sink⟩ := ExtUniformFar.Rch_sink xv order yx
  obtain ⟨zx,n,path⟩ := ExtUniformFar.mem_Rch.mp zm
  obtain ⟨a,a1,am,pa⟩ := short_last_hit xv order (holes _ fi) yx iy path
  obtain ⟨b,b1,bm,pb⟩ := short_last_hit xv order (holes _ fj) yx jy path
  have blind (w : ℕ) (wc : w ∈ C) (edge : D z w=true) : False := by
    obtain ⟨k,kg,rfl⟩ := c.rep wc
    have on := ClaudeLawS22.memF (by have := c.long; omega : 1 ≤ g) c.per c.arc k
    obtain ⟨d,d1,lb,fromI⟩ := ClaudeLawS22.win c.free c.per c.arc ig kg (by omega) (by omega) (pa.snoc on edge)
    obtain ⟨f,f1,lb',fromJ⟩ := ClaudeLawS22.win c.free c.per c.arc jg kg (by omega) (by omega) (pb.snoc on edge)
    have gq := c.long
    rcases fromI with h | h <;> rcases fromJ with h' | h' <;> omega
  exact ⟨z,zx,sink,blind,i,ig,a,am,pa⟩

theorem two_sources {D : CH.Digraph} {V C X S : Finset ℕ} {q g m : ℕ} {F : ℕ → ℕ}
    (c : Circuit D V C q g F) (sc : S ⊆ C) (xv : X ⊆ V) (size : X.card ≤ q)
    (common : 2 * m < X.card) (holes : ∀ a ∈ S, (X \ outN D X a).card ≤ m)
    (sources : g - q + m+1 < S.card) (spacing : 2 * (g - q + m+1) ≤ g) (clock : m + 2 ≤ q)
    (heads : ∀ x ∈ X, (∀ y ∈ C, D x y ≠ true) → ∃ y ∈ X, D x y = true) : False := by
  obtain ⟨z,zx,sink,blind,_⟩ := two_source_sink c sc xv size common holes sources spacing clock
  obtain ⟨w,wx,zw⟩ := heads z zx blind
  exact sink w wx zw

/-- For arbitrary window height, if the lowest cycle layer is the base
and level B+2 has at most r-1 off-cycle rows, the window is impossible
once r ≥ 2h-1. The stated reserve is supplied by the crossing bounds at
all higher levels. -/
theorem bottom_small_third {D : CH.Digraph} {V C A B E T : Finset ℕ} {q g r h : ℕ} {F : ℕ → ℕ}
    (c : Circuit D V C q g F) (rows : Rows D V A B E T r)
    (h2 : 2 ≤ h) (scale : 2 * h ≤ r + 1) (slack : r + h + 1 ≤ q)
    (bn : r ≤ (B \ C).card + 1) (mid : (E \ C).card < r)
    (reserve : g + (A \ C).card + (B \ C).card + 2 ≤ q + h + r) : False := by
  classical
  let X := (A \ C) ∪ (B \ C)
  let S := A ∩ C
  let m := X.card+(g-q)-r
  have xa : X.card ≤ (A \ C).card+(B \ C).card := card_union_le _ _
  have xb : (B \ C).card ≤ X.card := card_le_card (show B \ C ⊆ X from subset_union_right)
  have cut := card_inter_add_card_sdiff A C
  have al := rows.al
  have gq := c.long
  have common (a : ℕ) (am : a ∈ S) : (X \ outN D X a).card ≤ m := by
    obtain ⟨i,ig,rfl⟩ := c.rep (mem_inter.mp am).2
    have row := rows.a _ (mem_inter.mp am).1
    have quote := c.out_cap ig (by omega : 0+1 ≤ q) (.refl _)
    have split : outN D V (F i) ⊆ X ∪ C := by
      intro z zo
      by_cases zc : z ∈ C
      · exact mem_union_right _ zc
      rcases mem_union.mp (row.2 zo) with za | zb
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨za,zc⟩))
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨zb,zc⟩))
    have deg := pay_off row.1 split
    have p := card_sdiff_add_card_eq_card (show outN D X (F i) ⊆ X from fun _ yo => (mem_outN.mp yo).1)
    dsimp [m]; omega
  apply two_sources c (S := S) (X := X) (m := m) inter_subset_right
    (union_subset (sdiff_subset.trans rows.av) (sdiff_subset.trans rows.bv)) (by omega)
    (by dsimp [m]; omega) common (by change g-q+m+1 < (A ∩ C).card; dsimp [m]; omega)
    (by dsimp [m]; omega) (by dsimp [m]; omega)
  intro x xx blind
  have row : r ≤ (outN D V x).card ∧ outN D V x ⊆ A ∪ B ∪ E := by
    rcases mem_union.mp xx with left | right
    · have z := rows.a x (mem_sdiff.mp left).1
      exact ⟨z.1,z.2.trans subset_union_left⟩
    exact rows.b x (mem_sdiff.mp right).1
  by_contra! no
  have inc : outN D V x ⊆ E \ C := by
    intro z zo
    have zc : z ∉ C := fun zm => blind z zm (mem_outN.mp zo).2
    rcases mem_union.mp (row.2 zo) with ab | ze
    · rcases mem_union.mp ab with za | zb
      · exact (no z (mem_union_left _ (mem_sdiff.mpr ⟨za,zc⟩)) (mem_outN.mp zo).2).elim
      exact (no z (mem_union_right _ (mem_sdiff.mpr ⟨zb,zc⟩)) (mem_outN.mp zo).2).elim
    exact mem_sdiff.mpr ⟨ze,zc⟩
  exact (Nat.not_le_of_gt mid) (row.1.trans (card_le_card inc))

#print axioms bottom_small_third
#print axioms two_source_sink
#print axioms short_last_hit
#print axioms two_sources
end LeanCH.BR.ExtL1TwoSourceHoles
