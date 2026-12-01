import checkpoints.laws_external_20261130.results.ext_l1_adjacent_shadow

namespace LeanCH.BR.ExtL2ShadowSink
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6 ExtWideTopCore ExtL1AdjacentShadow

/-- A vertex outside the reverse closure of the marked rows cannot hit
the marked heads or enter that closure within the shell. -/
private theorem outside_edges {D : CH.Digraph} {V B H : Finset ℕ} {x : ℕ}
    (hx : x ∈ B \ shadow D V B H) :
    Disjoint (outN D V x) H ∧ outN D B x ⊆ B \ shadow D V B H := by
  classical
  obtain ⟨xb,no⟩ := mem_sdiff.mp hx
  constructor
  · apply disjoint_left.mpr
    intro y yo yh
    exact no (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨xb,⟨y,mem_inter.mpr ⟨yo,yh⟩⟩⟩,
      mem_filter.mpr ⟨xb,0,.refl x⟩⟩)
  · intro y yo
    obtain ⟨yb,xy⟩ := mem_outN.mp yo
    refine mem_sdiff.mpr ⟨yb,?_⟩
    intro mark
    obtain ⟨b,raw,yb'⟩ := mem_biUnion.mp mark
    obtain ⟨_,n,walk⟩ := mem_filter.mp yb'
    exact no (mem_biUnion.mpr ⟨b,raw,mem_filter.mpr ⟨xb,n+1,.step yb xy walk⟩⟩)

/-- The final p rows in the unmarked part of an acyclic shell must
collectively pay the entire staircase in edges to the unprotected past. -/
theorem staircase {D : CH.Digraph} {V B H T : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (bv : B ⊆ V) (small : B.card ≤ q)
    (deg : ∀ x ∈ B, r ≤ (outN D V x).card) :
    ∀ p ≤ (B \ shadow D V B H).card, ∃ Z ⊆ B \ shadow D V B H, Z.card=p ∧
      (∀ x ∈ Z, outN D B x ⊆ Z) ∧
      (∑ i ∈ range p, (r-(T.card+i))) ≤ ∑ x ∈ Z, (outN D V x \ (H ∪ B ∪ T)).card := by
  classical
  let S := B \ shadow D V B H
  have sb : S ⊆ B := sdiff_subset
  intro p
  induction p with
  | zero => intro _; exact ⟨∅,empty_subset _,rfl,by simp,by simp⟩
  | succ p ih =>
    intro hp
    obtain ⟨Z,zs,zc,closed,bill⟩ := ih (by omega)
    have rest := card_sdiff_add_card_eq_card zs
    change p+1 ≤ S.card at hp
    change (S \ Z).card+Z.card=S.card at rest
    have sub : S \ Z ⊆ B := sdiff_subset.trans sb
    obtain ⟨x,xm,sink⟩ := exists_sink (free.mono_set (sub.trans bv))
      (card_pos.mp (by omega)) ((card_le_card sub).trans small)
    have ⟨xs,xz⟩ := mem_sdiff.mp xm
    have ⟨avoid,inside⟩ := outside_edges xs
    have keep : outN D B x ⊆ Z := by
      intro y yo
      by_contra yz
      exact sink y (mem_sdiff.mpr ⟨inside yo,yz⟩) (mem_outN.mp yo).2
    have charge : outN D V x ⊆ Z ∪ T ∪ (outN D V x \ (H ∪ B ∪ T)) := by
      intro y yo
      by_cases yb : y ∈ B
      · exact mem_union_left _ (mem_union_left _ (keep (mem_outN.mpr ⟨yb,(mem_outN.mp yo).2⟩)))
      by_cases yt : y ∈ T
      · exact mem_union_left _ (mem_union_right _ yt)
      have yh := disjoint_left.mp avoid yo
      exact mem_union_right _ (mem_sdiff.mpr ⟨yo,by simp only [mem_union]; tauto⟩)
    have count := (deg x (sb xs)).trans ((card_le_card charge).trans (card_union_le _ _))
    have pair := card_union_le Z T
    refine ⟨insert x Z,insert_subset xs zs,by rw [card_insert_of_notMem xz,zc],?_,?_⟩
    · intro y ym
      rcases mem_insert.mp ym with eq | yz
      · subst y; exact keep.trans (subset_insert _ _)
      exact (closed y yz).trans (subset_insert _ _)
    · rw [sum_range_succ,sum_insert xz]
      omega

/-- At terminal excess zero the shadow costs at most two rows, even when
there were earlier dips. -/
theorem zero_staircase {D : CH.Digraph} {V : Finset ℕ} {u q r j p : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r6 : 6 ≤ r) (rq : r ≤ q) (j1 : 1 ≤ j) (width : (bfs D V u (j+1)).card ≤ r)
    (pair : (bfs D V u j).card+(bfs D V u (j+1)).card ≤ 2*r)
    (enough : p ≤ (bfs D V u (j+1)).card) (reserve : p+2 ≤ r ∨ (bfs D V u (j+1)).card < r) :
    let B := bfs D V u (j+1)
    let H := Yc D V (bfs D V u) j
    let T := bfs D V u (j+2)
    ∃ Z ⊆ B, Z.card=p ∧ (∀ x ∈ Z, outN D B x ⊆ Z) ∧
      (∑ i ∈ range p, (r-(T.card+i))) ≤ ∑ x ∈ Z, (outN D V x \ (H ∪ B ∪ T)).card := by
  classical
  let B := bfs D V u (j+1)
  let H := Yc D V (bfs D V u) j
  let T := bfs D V u (j+2)
  have bound := zero_shadow free hu deg r6 rq j1 width pair
  change (shadow D V B H).card ≤ 2 at bound
  have total := card_sdiff_add_card_inter B (shadow D V B H)
  have loss := card_le_card (show B ∩ shadow D V B H ⊆ shadow D V B H from inter_subset_right)
  change p ≤ B.card at enough
  have available : p ≤ (B \ shadow D V B H).card := by
    by_cases narrow : B.card < r
    · have avoid := narrow_no_return free hu deg (by omega) rq narrow pair
      have no : shadow D V B H = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro x hx
        obtain ⟨y,ym,_⟩ := mem_biUnion.mp hx
        obtain ⟨yb,hit⟩ := mem_filter.mp ym
        exact avoid y yb hit)
      simpa [no] using enough
    change B.card ≤ r at width
    change p+2 ≤ r ∨ B.card < r at reserve
    omega
  obtain ⟨Z,zs,zc,closed,bill⟩ := staircase (B := B) (H := H) (T := T) free
    (bfs_sub hu (j+1)) (width.trans rq) (fun x hx => deg x (bfs_sub hu (j+1) hx)) p available
  exact ⟨Z,zs.trans sdiff_subset,zc,closed,bill⟩

#print axioms staircase
#print axioms zero_staircase
end LeanCH.BR.ExtL2ShadowSink

