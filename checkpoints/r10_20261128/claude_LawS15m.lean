import checkpoints.r10_20261128.claude_LawS14m
-- claude: module-path copy of claude_LawS15.lean (the original imports bare oleans).

/-!
# Law S, part 17 (claude, 4 Dec): `cvS_cycle_gen2`, every low cycle budget relaxed by one.

Engine `H''`: `H = D` minus one-layer-up arcs from non-clean vertices, and a *tail* (a vertex with a head in a
lower layer) keeps only its arcs to lower layers. Every vertex of `W` still has an `H''`-successor in `W`, the
crossing bound is unchanged, and the lowest layer of a shortest `H''`-cycle contains no tails.

`LP.cvS_cycle_gen2`: clean vertex in `L k` (hence `|L (k+1)| ≥ r`) under `k ≥ 3`, `r ≤ |L 1| ≤ q`,
`8 ≤ |L 1|`, `3 ≤ |L 2|`, `|L 1| + 3 ≤ q + r` and
* `bud1 : |L 1| + ∑_{1<ℓ≤k} f ℓ ≤ q + 2`,
* `bud2 : |L 2| + ∑_{2<ℓ≤k} f ℓ ≤ q + 1`,
* `bud  : |L b| + ∑_{b<ℓ≤k} f ℓ ≤ q` for `3 ≤ b ≤ k`.
(`k ≥ 3` is needed: for `k = 2` the shape `[r, q+1]` with `L 2` a chordless `(q+1)`-cycle is a counterexample.)

Helpers: `sink_reach` (walk inside a short set to one of its sinks), `missOne` (a shortest cycle of length
`g ∈ {q+1, q+2}`, a set `A ⊆ C` each of whose vertices misses at most one vertex of `Z` ⇒ some vertex of `Z`
has all heads in `Y`).
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS15
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9 LeanCH.BR.ClaudeLawS10 LeanCH.BR.ClaudeLawS14

/-- In a `q`-free digraph, from any vertex `w` of a set `S` with `|S| ≤ q` one walks inside `S`, in at most
`|S| - 1` steps, to a sink of `S`. -/
theorem sink_reach {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (free : QFree D V q) :
    ∀ S : Finset ℕ, S ⊆ V → S.card ≤ q → ∀ w ∈ S,
      ∃ s ∈ S, (∀ y ∈ S, ¬ D s y = true) ∧ ∃ m, m + 1 ≤ S.card ∧ Walk D S w s m := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro SV Sq w wS
    by_cases h : ∃ y ∈ S, D w y = true
    · obtain ⟨y, yS, wy⟩ := h
      have Sp := card_pos.mpr ⟨w, wS⟩
      have yw : y ≠ w := by
        rintro rfl
        exact free y 1 le_rfl (by omega) (.step (SV yS) wy (.refl y))
      obtain ⟨s, sS, ssink, m, mle, ws⟩ := ih _ (erase_ssubset wS) ((erase_subset _ _).trans SV)
        ((card_le_card (erase_subset _ _)).trans Sq) y (mem_erase.mpr ⟨yw, yS⟩)
      have ce := card_erase_of_mem wS
      refine ⟨s, mem_of_mem_erase sS, ?_, m + 1, by omega, .step yS wy (ws.mono (erase_subset _ _))⟩
      intro x xS sx
      by_cases xw : x = w
      · subst xw
        have cyc : Walk D V x x (m + 1 + 1) :=
          (Walk.step (SV yS) wy ((ws.mono (erase_subset _ _)).mono SV)).snoc (SV xS) sx
        exact free x _ (by omega) (by omega) cyc
      · exact ssink x (mem_erase.mpr ⟨xw, xS⟩) sx
    · push Not at h
      exact ⟨w, wS, fun y yS => h y yS, 0, by have := card_pos.mpr ⟨w, wS⟩; omega, .refl w⟩

/-- **Miss-one lemma.** `C` is the vertex set of a cycle of length `g ≥ q + 1` along which every set `S ⊆ C`
is reached from any `y ∈ C` within `m` steps as soon as `g ≤ m + |S|`. If every vertex of `A ⊆ C` misses at
most one vertex of `Z`, every head of a vertex of `Z` lies in `C ∪ Z ∪ Y`, and `|A| ≥ 2(g - q) + 4`, then some
vertex of `Z` has all its heads in `Y`. -/
theorem missOne {D : CH.Digraph} {V : Finset ℕ} {q g : ℕ} (free : QFree D V q)
    {A C Z Y : Finset ℕ} (ZV : Z ⊆ V) (AC : A ⊆ C) (q3 : 3 ≤ q) (gq : q + 1 ≤ g)
    (reach : ∀ y ∈ C, ∀ S ⊆ C, ∀ m, m < g → g ≤ m + S.card → ∃ x ∈ S, ∃ d ≤ m, Walk D V y x d)
    (miss : ∀ x ∈ A, (Z \ outN D V x).card ≤ 1)
    (heads : ∀ z ∈ Z, outN D V z ⊆ C ∪ Z ∪ Y)
    (big : 2 * (g - q) + 4 ≤ A.card) (Zq : Z.card ≤ q) (Z2 : 2 ≤ Z.card) :
    ∃ z ∈ Z, outN D V z ⊆ Y := by
  classical
  obtain ⟨z1, z1Z, s1⟩ := exists_sink (free.mono_set ZV) (card_pos.mp (by omega)) Zq
  have z1V := ZV z1Z
  by_cases hc : ∃ y1 ∈ outN D V z1, y1 ∈ C
  swap
  · push Not at hc
    refine ⟨z1, z1Z, fun y yo => ?_⟩
    rcases mem_union.mp (heads z1 z1Z yo) with h | h
    · rcases mem_union.mp h with h | h
      · exact absurd h (hc y yo)
      · exact absurd (mem_outN.mp yo).2 (s1 y h)
    · exact h
  obtain ⟨y1, y1o, y1C⟩ := hc
  set M1 := A.filter (fun x => z1 ∉ outN D V x) with hM1
  have hM1c : (A \ M1).card ≤ g - q + 1 := by
    by_contra hcon
    obtain ⟨x, xm, d, dle, wk⟩ := reach y1 y1C (A \ M1) (sdiff_subset.trans AC) (q - 2) (by omega) (by omega)
    obtain ⟨xA, xM⟩ := mem_sdiff.mp xm
    have xz : z1 ∈ outN D V x := by
      by_contra h; exact xM (mem_filter.mpr ⟨xA, h⟩)
    have cyc := (Walk.step (mem_outN.mp y1o).1 (mem_outN.mp y1o).2 wk).snoc z1V (mem_outN.mp xz).2
    exact free z1 _ (by omega) (by omega) cyc
  have ce := card_erase_of_mem z1Z
  obtain ⟨z2, z2Z', s2⟩ := exists_sink (free.mono_set ((erase_subset _ _).trans ZV))
    (card_pos.mp (show 0 < (Z.erase z1).card by omega)) ((card_le_card (erase_subset _ _)).trans Zq)
  obtain ⟨z21, z2Z⟩ := mem_erase.mp z2Z'
  have z2V := ZV z2Z
  set M2 := A.filter (fun x => z2 ∉ outN D V x) with hM2
  have M2sub : M2 ⊆ A \ M1 := by
    intro x xm
    obtain ⟨xA, xz2⟩ := mem_filter.mp xm
    refine mem_sdiff.mpr ⟨xA, fun xm1 => ?_⟩
    have xz1 := (mem_filter.mp xm1).2
    have hsub : ({z1, z2} : Finset ℕ) ⊆ Z \ outN D V x := by
      intro w wm
      rcases mem_insert.mp wm with rfl | h
      · exact mem_sdiff.mpr ⟨z1Z, xz1⟩
      · rw [mem_singleton.mp h]; exact mem_sdiff.mpr ⟨z2Z, xz2⟩
    have c1 := card_le_card hsub
    rw [card_pair (Ne.symm z21)] at c1
    have := miss x xA; omega
  have hA2 : g - q + 3 ≤ (A \ M2).card := by
    have M2A : M2 ⊆ A := filter_subset _ A
    have e : (A \ M2).card + M2.card = A.card := card_sdiff_add_card_eq_card M2A
    have := card_le_card M2sub
    omega
  have close : ∀ y ∈ C, ∀ m, m < g → g ≤ m + (A \ M2).card → ∀ e, Walk D V z2 y e → m + e + 1 ≤ q →
      1 ≤ e → False := by
    intro y yC m mg hm e we hle e1
    obtain ⟨x, xm, d, dle, wk⟩ := reach y yC (A \ M2) (sdiff_subset.trans AC) m mg hm
    obtain ⟨xA, xM⟩ := mem_sdiff.mp xm
    have xz : z2 ∈ outN D V x := by by_contra h; exact xM (mem_filter.mpr ⟨xA, h⟩)
    exact free z2 _ (by omega) (by omega) ((we.append wk).snoc z2V (mem_outN.mp xz).2)
  refine ⟨z2, z2Z, fun y yo => ?_⟩
  have yV := (mem_outN.mp yo).1
  have zy := (mem_outN.mp yo).2
  rcases mem_union.mp (heads z2 z2Z yo) with h | h
  · rcases mem_union.mp h with h | h
    · exact (close y h (q - 2) (by omega) (by omega) 1 (.step yV zy (.refl y)) (by omega) le_rfl).elim
    · by_cases yz1 : y = z1
      · subst yz1
        exact (close y1 y1C (q - 3) (by omega) (by omega) 2
          (.step yV zy (.step (mem_outN.mp y1o).1 (mem_outN.mp y1o).2 (.refl _))) (by omega) (by omega)).elim
      · exact absurd zy (s2 y (mem_erase.mpr ⟨yz1, h⟩))
  · exact h

#print axioms sink_reach
#print axioms missOne

end LeanCH.BR.ClaudeLawS15
