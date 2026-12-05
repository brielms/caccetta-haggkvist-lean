import checkpoints.shen_extension.DelayedDip
import checkpoints.shen_extension.EqualLayerTransit
import checkpoints.shen_extension.Wide2Acyclic

-- Extracted from R10 WideTwoFlat.lean at SHA-256 5e3ffc953b1fb82cfaff7663bb9c7e80ed6cc6b2c8913b9a5146c9a44d01f458.
/-!
# A unit-wide layer followed by two flat layers, at `q ≥ r + 2`

True BFS layers, `q`-free: `L 0 … L (g-1)` of width `r` (`1 ≤ g`), `B = L g` of width `r + 1`,
`C = L (g+1)`, `C' = L (g+2)` of width `r`, `|L (g+3)| ≤ r - 1`. Impossible when `5 ≤ r`,
`r + 2 ≤ q` and `(r + 2) / 2 + g + 3 ≤ q` (`wide_two_flat_false`). `DelayedDip.delayed_dip_false`
with `b = 2` needs `r + 4 ≤ q`.

* `keep_after_wide`: the argument of `UnitWideFlat.unit_wide_flat_false` run for an arbitrary row
  of `C` (not only a sink): rows of `C` head only `C ∪ C'`. So sinks of `C` head all of `C'`.
* Fix a sink `γ` of `C'` and a head `y ∉ L (g+3)`; `y` reaches `γ` in at least `q` steps.
  - every row of `C` reaches `γ` within `r` steps; a row of `B₀` that is not `(r-1)`-deep in
    `B₀` within `r`; a sink of `A` within `4`; a row of `A` that is not `(r-2)`-deep within `r+1`.
  - `y ∈ B₀`: heads only in `B₀ ∪ C`, all `(r-1)`-deep in `B₀`: at most `2`.
  - `y ∈ Z`: heads in `B₀` deep (at most `1`), none in `Z ∪ C`, heads in `A` are
    `(r-2)`-deep (the sink below them heads `β₀`): at most `3`.
  - `y ∈ A`: `y` is `(r-2)`-deep, so `A` has at most `2` sinks and `|Z| ≤ 2`; heads: `≤ 2` in
    `A`, `≤ 2` in `Z ∪ G` (`G` the `(r-1)`-deep rows of `B₀`).
  - earlier layers: `SinkTransit.two_routes`, `EqualLayerTransit.from_sink`, then `4` steps.

Generic in `q`, `r`, `g`.
-/

namespace LeanCH.BR.WideTwoFlat
open Finset BRq2 BRq3 BR45 BRsGen SinkReturnAncestors SinkDepthReturn FlatPersist DipCost DelayedDip

/-- **After a unit-wide layer, the next flat layer keeps its heads**, at `q ≥ r + 2`. -/
theorem keep_after_wide {D V q r g} (L : ℕ → Finset ℕ) (free : QFree D V q)
    (three : 3 ≤ r) (hq : r + 2 ≤ q) (route : (r + 2) / 2 + g + 2 ≤ q) (g1 : 1 ≤ g)
    (sub : ∀ i, L i ⊆ V) (size : ∀ i, i < g → (L i).card = r)
    (apart : ∀ i, i + 1 < g → Disjoint (L i) (L (i + 1)))
    (wide : (L g).card = r + 1) (flat1 : (L (g + 1)).card = r)
    (quota : ∀ i, i ≤ g + 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, i ≤ g + 1 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (par : ∀ x ∈ L g, ∃ p ∈ L (g - 1), D p x = true) :
    ∀ x ∈ L (g+1), outN D V x ⊆ L (g+1) ∪ L (g+2) := by
  classical
  have hr : 0 < r := by omega
  have hq' : r < q := by omega
  obtain ⟨reachA, -⟩ := wide_reach L free hr hq (by omega) g1 sub size wide flat1
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) (fun _ => par)
  have far := far_return_free L free hr hq (by omega) sub size
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) (fun _ => par)
  have keepF := flat_keep (h := g) L free hr hq' (by omega) sub size
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega))
  have sinksF : ∀ i, i + 1 < g → ∀ s ∈ L i, Sink D (L i) s → L (i+1) ⊆ outN D V s :=
    fun i hi s sm stop => flat_sinks (h := g) L free hr hq' (by omega) sub size
      (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) hi s sm stop
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ℕ, ∀ z, z ∈ Z ↔ z ∈ L g ∧ ∃ y ∈ L (g-1), D z y = true :=
    ⟨_, fun z => mem_filter⟩
  obtain ⟨zsinks, keepB0⟩ := wide_split L Z free hr hq (by omega) g1 sub size wide
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) (fun _ => par) hZ
  set A := L (g-1) with hA
  set B := L g with hB
  set C := L (g+1) with hC
  have keepA : ∀ v ∈ A, outN D V v ⊆ A ∪ B := by
    have := keepF (g-1) (by omega); rwa [Nat.sub_add_cancel g1] at this
  have cA : A.card = r := size _ (by omega)
  have aV : A ⊆ V := sub _
  have bV : B ⊆ V := sub _
  have cV : C ⊆ V := sub _
  have fA : QFree D A q := free.mono_set aV
  have sA : A.card ≤ q := by omega
  have zB : Z ⊆ B := fun z zm => ((hZ z).mp zm).1
  set B0 := B \ Z with hB0
  have b0B : B0 ⊆ B := sdiff_subset
  have cardB0 : B0.card + Z.card = r + 1 := by
    rw [← wide]; exact card_sdiff_add_card_eq_card zB
  have fB0 : QFree D B0 q := free.mono_set (b0B.trans bV)
  have sB0 : B0.card ≤ q := by omega
  -- sinks of `A` head only `B`, and omit at most one row of it
  have sinkB : ∀ σ ∈ A, Sink D A σ → outN D V σ ⊆ B := fun σ sm stop w wm =>
    (mem_union.mp (keepA σ sm wm)).resolve_left (fun wa => stop w wa (mem_outN.mp wm).2)
  have miss : ∀ σ ∈ A, Sink D A σ → ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' →
      D σ z ≠ true → D σ z' ≠ true → False := by
    intro σ sm stop z zb z' zb' ne h1 h2
    have sub2 : outN D V σ ⊆ (B.erase z).erase z' := by
      intro w wm
      have wb := sinkB σ sm stop wm
      have arc := (mem_outN.mp wm).2
      refine mem_erase.mpr ⟨fun e => h2 (e ▸ arc), mem_erase.mpr ⟨fun e => h1 (e ▸ arc), wb⟩⟩
    have c1 := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, zb'⟩), card_erase_of_mem zb, wide] at c1
    have := quota (g-1) (by omega) σ sm
    omega
  -- no row of `B` heads a row of `Z`
  have noParZ : ∀ w ∈ Z, ∀ b ∈ B, D b w ≠ true := by
    intro w wZ b bm bw
    obtain ⟨wB, a, am, wa⟩ := (hZ w).mp wZ
    obtain ⟨t, tm, tstop, m, ml, walk⟩ := reach_sink_of_card fA sA am
    have notw : D t w ≠ true := by
      intro tw
      exact free a (m+1+1) (by omega) (by omega) (((walk.mono aV).snoc (bV wB) tw).snoc (aV am) wa)
    by_cases e : b = w
    · subst e; exact loopfree free (by omega) (bV bm) bw
    have tb : D t b = true := by
      by_contra h
      exact miss t tm (fun z zm => tstop z zm) w wB b bm (Ne.symm e) notw h
    exact free a (m+1+1+1) (by omega) (by omega)
      ((((walk.mono aV).snoc (bV bm) tb).snoc (bV wB) bw).snoc (aV am) wa)
  -- sinks of `B₀` head all of `C`
  have sinkC : ∀ β ∈ B0, Sink D B0 β → C ⊆ outN D V β := by
    intro β βm stop
    have s2 : outN D V β ⊆ C := fun w wm =>
      (mem_union.mp (keepB0 β βm wm)).resolve_left (fun h => stop w h (mem_outN.mp wm).2)
    exact (eq_of_subset_of_card_le s2 (by rw [flat1]; exact quota g (by omega) β (b0B βm))).symm.subset
  have reachB0 : ∀ b ∈ B0, ∃ m, m < B0.card ∧ ∀ c ∈ C, Walk D V b c (m+1) := by
    intro b bm
    obtain ⟨β, βm, stop, m, ml, walk⟩ := reach_sink_of_card fB0 sB0 bm
    exact ⟨m, ml, fun c cm => (walk.mono (b0B.trans bV)).snoc (cV cm)
      (mem_outN.mp (sinkC β βm (fun z zm => stop z zm) cm)).2⟩
  -- `B₀` is nonempty and has a sink
  have zcard : Z.card ≤ r := zsinks.trans ((card_filter_le _ _).trans cA.le)
  obtain ⟨β0, β0m, β0stop⟩ := exists_sink fB0 (card_pos.mp (by omega)) sB0
  have kβ0 : Sink D B0 β0 := fun z zm => β0stop z zm
  -- a deep row of `A` forces a single sink of `A`, hence `|Z| ≤ 1`
  have oneZ : ∀ a ∈ A, Deep D A (r-1) a → Z.card ≤ 1 := by
    intro a am deep
    have := sink_count fA sA (a := r - 1) (by omega) (singleton_subset_iff.mpr am)
      (fun z zm => by rw [mem_singleton.mp zm]; exact deep) (singleton_nonempty a)
    rw [card_singleton, cA] at this
    omega
  intro γ γm
  have close : ∀ x, x ∈ V → ∀ m, m + 1 ≤ q → Walk D V x γ m → D γ x = true → False :=
    fun x xV m mq w arc => free x (m+1) (by omega) mq (w.snoc xV arc)
  intro y ym
  have arc := (mem_outN.mp ym).2
  obtain ⟨j, jle, yj⟩ := step (g+1) le_rfl γ γm y ym
  have yV := sub j yj
  rcases (by omega : j = g + 2 ∨ j = g + 1 ∨ j = g ∨ j = g - 1 ∨ j + 2 ≤ g) with
    e | e | e | e | e
  · subst e; exact mem_union_right _ yj
  · subst e; exact mem_union_left _ yj
  · -- `y ∈ B`
    rw [e] at yj
    by_cases yZ : y ∈ Z
    swap
    · obtain ⟨m, ml, w⟩ := reachB0 y (mem_sdiff.mpr ⟨yj, yZ⟩)
      exact (close y yV (m+1) (by omega) (w γ γm) arc).elim
    exfalso
    have small : B0.card ≤ r := by have := card_pos.mpr ⟨y, yZ⟩; omega
    -- `y` has no head in `B`, and does not head `γ`
    have noB : ∀ w ∈ B, D y w ≠ true := by
      intro w wB yw
      by_cases wZ : w ∈ Z
      · exact noParZ w wZ y yj yw
      obtain ⟨m, ml, ww⟩ := reachB0 w (mem_sdiff.mpr ⟨wB, wZ⟩)
      exact close y yV (m+1+1) (by omega) (Walk.step (bV wB) yw (ww γ γm)) arc
    have noγ : D y γ ≠ true := fun yγ =>
      free y 2 (by omega) (by omega) (Walk.step (cV γm) yγ (Walk.step yV arc (.refl y)))
    -- every head of `y` in `A` is `(r-1)`-deep
    have deepA : ∀ a ∈ A, D y a = true → Deep D A (r-1) a := by
      intro a am ya t tm tstop k wk
      by_contra! short
      have notY : D t y ≠ true := fun ty =>
        free a (k+1+1) (by omega) (by omega) (((wk.mono aV).snoc yV ty).snoc (aV am) ya)
      have tβ : D t β0 = true := by
        by_contra h
        exact miss t tm tstop y yj β0 (b0B β0m) (fun e => (mem_sdiff.mp (e ▸ β0m)).2 yZ) notY h
      have βγ := (mem_outN.mp (sinkC β0 β0m kβ0 γm)).2
      exact free a (k+1+1+1+1) (by omega) (by omega)
        (((((wk.mono aV).snoc (bV (b0B β0m)) tβ).snoc (cV γm) βγ).snoc yV arc).snoc (aV am) ya)
    -- so `y` has a head `a` in `A`
    obtain ⟨a, am, ya⟩ : ∃ a ∈ A, D y a = true := by
      by_contra! none
      have sub3 : outN D V y ⊆ C.erase γ := by
        intro w wm
        have yw := (mem_outN.mp wm).2
        rcases far y yj w wm with h | h | h
        · exact (none w h yw).elim
        · exact (noB w h yw).elim
        · exact mem_erase.mpr ⟨fun e => noγ (e ▸ yw), h⟩
      have := card_le_card sub3
      rw [card_erase_of_mem γm, flat1] at this
      have := quota g (by omega) y yj
      omega
    have deep := deepA a am ya
    have z1 := oneZ a am deep
    have inner := deep_heads fA sA am deep
    rw [cA] at inner
    -- the heads of `a` in `B` are `(r-1)`-deep rows of `B₀`
    let G := B0.filter (Deep D B0 (r-1))
    have split : outN D V a ⊆ outN D A a ∪ G := by
      intro b bm
      have ab := (mem_outN.mp bm).2
      rcases mem_union.mp (keepA a am bm) with h | h
      · exact mem_union_left _ (mem_outN.mpr ⟨h, ab⟩)
      have bZ : b ∉ Z := by
        intro bZ
        have e := card_le_one.mp z1 b bZ y yZ
        subst e
        exact free a 2 (by omega) (by omega) (Walk.step yV ab (Walk.step (aV am) ya (.refl a)))
      have b0 : b ∈ B0 := mem_sdiff.mpr ⟨h, bZ⟩
      refine mem_union_right _ (mem_filter.mpr ⟨b0, ?_⟩)
      intro β βm stop k wk
      by_contra! short
      have βγ := (mem_outN.mp (sinkC β βm stop γm)).2
      have loop := ((((Walk.step (bV h) ab (wk.mono (b0B.trans bV))).snoc (cV γm) βγ).snoc yV
        arc).snoc (aV am) ya)
      exact free a _ (by omega) (by omega) loop
    have c1 := (quota (g-1) (by omega) a am).trans ((card_le_card split).trans (card_union_le _ _))
    by_cases ge : G.Nonempty
    · have := deep_card_of (G := G) fB0 sB0 (filter_subset _ _) (fun z zm => (mem_filter.mp zm).2) ge
      omega
    · rw [not_nonempty_iff_eq_empty.mp ge, card_empty] at c1
      omega
  · -- `y ∈ A`
    have yA : y ∈ A := by rw [hA, ← e]; exact yj
    exfalso
    by_cases deep : Deep D A (r-1) y
    swap
    · simp only [Deep, not_forall, not_le, exists_prop] at deep
      obtain ⟨t, tm, tstop, k, wk, lt⟩ := deep
      obtain ⟨k', kl, w'⟩ := reachA t tm tstop γ γm
      exact close y yV (k + k') (by omega) ((wk.mono aV).append w') arc
    have z1 := oneZ y yA deep
    have inner := deep_heads fA sA yA deep
    rw [cA] at inner
    let G := B0.filter (Deep D B0 r)
    have split : outN D V y ⊆ outN D A y ∪ (Z ∪ G) := by
      intro b bm
      have yb := (mem_outN.mp bm).2
      rcases mem_union.mp (keepA y yA bm) with h | h
      · exact mem_union_left _ (mem_outN.mpr ⟨h, yb⟩)
      by_cases bZ : b ∈ Z
      · exact mem_union_right _ (mem_union_left _ bZ)
      have b0 : b ∈ B0 := mem_sdiff.mpr ⟨h, bZ⟩
      refine mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨b0, ?_⟩))
      intro β βm stop k wk
      by_contra! short
      have βγ := (mem_outN.mp (sinkC β βm stop γm)).2
      exact close y yV (k+1+1) (by omega)
        ((Walk.step (bV h) yb (wk.mono (b0B.trans bV))).snoc (cV γm) βγ) arc
    have c1 := (quota (g-1) (by omega) y yA).trans ((card_le_card split).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
    by_cases ge : G.Nonempty
    · have := deep_card_of (G := G) fB0 sB0 (filter_subset _ _) (fun z zm => (mem_filter.mp zm).2) ge
      omega
    · rw [not_nonempty_iff_eq_empty.mp ge, card_empty] at c1
      omega
  · -- `y ∈ L j`, `j ≤ g - 2`
    exfalso
    have xq : (L j).card ≤ q := by rw [size j (by omega)]; omega
    have yq : (L (j+1)).card ≤ q := by rw [size (j+1) (by omega)]; omega
    have keepY := keepF j (by omega) y yj
    have rank : r ≤ (outN D (L j ∪ L (j+1)) y).card := (quota j (by omega) y yj).trans
      (card_le_card (fun x xm => mem_outN.mpr ⟨keepY xm, (mem_outN.mp xm).2⟩))
    have pos : (outN D (L (j+1)) y).Nonempty := by
      have internal : outN D (L j) y ⊆ (L j).erase y := fun x xm => mem_erase.mpr
        ⟨fun e => loopfree free (by omega) yV (e ▸ (mem_outN.mp xm).2), outN_subset xm⟩
      have cap := card_le_card internal
      rw [card_erase_of_mem yj, size j (by omega)] at cap
      rw [card_outN_union (apart j (by omega))] at rank
      exact card_pos.mp (by omega)
    obtain ⟨s, sm, ss, k, len, road⟩ := SinkTransit.two_routes free (sub j) (sub (j+1))
      xq yq yj (apart j (by omega)) rank pos (sinksF j (by omega))
    have plus := len.trans (Nat.min_le_left _ _)
    have minus := len.trans (Nat.min_le_right _ _)
    rw [size j (by omega)] at plus
    rw [size (j+1) (by omega)] at minus
    -- from the sink `s` of `L (j+1)` to a sink of `A` in `g - 2 - j` steps
    obtain ⟨σ, σm, σs, chain⟩ : ∃ σ ∈ A, Sink D A σ ∧ Walk D V s σ (g - 2 - j) := by
      by_cases last : j + 2 = g
      · refine ⟨s, by rw [hA, ← last]; exact sm, by rw [hA, ← last]; exact ss, ?_⟩
        rw [show g - 2 - j = 0 by omega]; exact .refl s
      obtain ⟨σ, σm, σstop⟩ := exists_sink fA (card_pos.mp (by omega)) sA
      refine ⟨σ, σm, fun z zm => σstop z zm, ?_⟩
      have w := EqualLayerTransit.from_sink L free sub (g-1)
        (fun i _ ii => (size i (by omega)).le.trans hq'.le)
        (fun i _ ii => card_pos.mp (by rw [size i (by omega)]; exact hr))
        (fun i _ ii => sinksF i (by omega)) (by omega : j + 1 < g - 1) sm ss σm
      rwa [show g - 1 - (j+1) = g - 2 - j by omega] at w
    obtain ⟨k', kl, w'⟩ := reachA σ σm σs γ γm
    exact close y yV (k + (g - 2 - j) + k') (by omega) ((road.append chain).append w') arc


#print axioms keep_after_wide

/-- **A unit-wide layer, two flat layers, a dip, at `q ≥ r + 2`.** -/
theorem wide_two_flat_false {D V q r g} (L : ℕ → Finset ℕ) (free : QFree D V q)
    (five : 5 ≤ r) (hq : r + 2 ≤ q) (route : (r + 2) / 2 + g + 3 ≤ q) (g1 : 1 ≤ g)
    (sub : ∀ i, L i ⊆ V) (size : ∀ i, i < g → (L i).card = r)
    (apart : ∀ i, i + 1 < g → Disjoint (L i) (L (i + 1)))
    (wide : (L g).card = r + 1) (flat1 : (L (g + 1)).card = r) (flat2 : (L (g + 2)).card = r)
    (dip : (L (g + 3)).card + 1 ≤ r)
    (quota : ∀ i, i ≤ g + 2 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, i ≤ g + 2 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (par : ∀ x ∈ L g, ∃ p ∈ L (g - 1), D p x = true) : False := by
  classical
  have hr : 0 < r := by omega
  have hq' : r < q := by omega
  have keepC := keep_after_wide L free (by omega) hq (by omega) g1 sub size apart wide flat1
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) par
  obtain ⟨reachA, -⟩ := wide_reach L free hr hq (by omega) g1 sub size wide flat1
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) (fun _ => par)
  have far := far_return_free L free hr hq (by omega) sub size
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) (fun _ => par)
  have keepF := flat_keep (h := g) L free hr hq' (by omega) sub size
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega))
  have sinksF : ∀ i, i + 1 < g → ∀ s ∈ L i, Sink D (L i) s → L (i+1) ⊆ outN D V s :=
    fun i hi s sm stop => flat_sinks (h := g) L free hr hq' (by omega) sub size
      (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) hi s sm stop
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ℕ, ∀ z, z ∈ Z ↔ z ∈ L g ∧ ∃ y ∈ L (g-1), D z y = true :=
    ⟨_, fun z => mem_filter⟩
  obtain ⟨zsinks, keepB0⟩ := wide_split L Z free hr hq (by omega) g1 sub size wide
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) (fun _ => par) hZ
  set A := L (g-1) with hA
  set B := L g with hB
  set C := L (g+1) with hC
  set C' := L (g+2) with hC'
  have keepA : ∀ v ∈ A, outN D V v ⊆ A ∪ B := by
    have := keepF (g-1) (by omega); rwa [Nat.sub_add_cancel g1] at this
  have cA : A.card = r := size _ (by omega)
  have aV : A ⊆ V := sub _
  have bV : B ⊆ V := sub _
  have cV : C ⊆ V := sub _
  have c'V : C' ⊆ V := sub _
  have fA : QFree D A q := free.mono_set aV
  have sA : A.card ≤ q := by omega
  have fC : QFree D C q := free.mono_set cV
  have sC : C.card ≤ q := by omega
  have zB : Z ⊆ B := fun z zm => ((hZ z).mp zm).1
  set B0 := B \ Z with hB0
  have b0B : B0 ⊆ B := sdiff_subset
  have cardB0 : B0.card + Z.card = r + 1 := by
    rw [← wide]; exact card_sdiff_add_card_eq_card zB
  have fB0 : QFree D B0 q := free.mono_set (b0B.trans bV)
  have sB0 : B0.card ≤ q := by omega
  have sinkB : ∀ σ ∈ A, Sink D A σ → outN D V σ ⊆ B := fun σ sm stop w wm =>
    (mem_union.mp (keepA σ sm wm)).resolve_left (fun wa => stop w wa (mem_outN.mp wm).2)
  have miss : ∀ σ ∈ A, Sink D A σ → ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' →
      D σ z ≠ true → D σ z' ≠ true → False := by
    intro σ sm stop z zb z' zb' ne h1 h2
    have sub2 : outN D V σ ⊆ (B.erase z).erase z' := by
      intro w wm
      have wb := sinkB σ sm stop wm
      have arc := (mem_outN.mp wm).2
      refine mem_erase.mpr ⟨fun e => h2 (e ▸ arc), mem_erase.mpr ⟨fun e => h1 (e ▸ arc), wb⟩⟩
    have c1 := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, zb'⟩), card_erase_of_mem zb, wide] at c1
    have := quota (g-1) (by omega) σ sm
    omega
  -- no row of `B` heads a row of `Z`
  have noParZ : ∀ w ∈ Z, ∀ b ∈ B, D b w ≠ true := by
    intro w wZ b bm bw
    obtain ⟨wB, a, am, wa⟩ := (hZ w).mp wZ
    obtain ⟨t, tm, tstop, m, ml, walk⟩ := reach_sink_of_card fA sA am
    have notw : D t w ≠ true := by
      intro tw
      exact free a (m+1+1) (by omega) (by omega) (((walk.mono aV).snoc (bV wB) tw).snoc (aV am) wa)
    by_cases e : b = w
    · subst e; exact loopfree free (by omega) (bV bm) bw
    have tb : D t b = true := by
      by_contra h
      exact miss t tm (fun z zm => tstop z zm) w wB b bm (Ne.symm e) notw h
    exact free a (m+1+1+1) (by omega) (by omega)
      ((((walk.mono aV).snoc (bV bm) tb).snoc (bV wB) bw).snoc (aV am) wa)
  -- sinks of `B₀` head all of `C`, sinks of `C` head all of `C'`
  have sinkC : ∀ β ∈ B0, Sink D B0 β → C ⊆ outN D V β := by
    intro β βm stop
    have s2 : outN D V β ⊆ C := fun w wm =>
      (mem_union.mp (keepB0 β βm wm)).resolve_left (fun h => stop w h (mem_outN.mp wm).2)
    exact (eq_of_subset_of_card_le s2 (by rw [flat1]; exact quota g (by omega) β (b0B βm))).symm.subset
  have sinkC' : ∀ s ∈ C, Sink D C s → C' ⊆ outN D V s := by
    intro s sm stop
    have s2 : outN D V s ⊆ C' := fun w wm =>
      (mem_union.mp (keepC s sm wm)).resolve_left (fun h => stop w h (mem_outN.mp wm).2)
    exact (eq_of_subset_of_card_le s2 (by rw [flat2]; exact quota (g+1) (by omega) s sm)).symm.subset
  have zcard : Z.card ≤ r := zsinks.trans ((card_filter_le _ _).trans cA.le)
  obtain ⟨β0, β0m, β0stop⟩ := exists_sink fB0 (card_pos.mp (by omega)) sB0
  have kβ0 : Sink D B0 β0 := fun z zm => β0stop z zm
  obtain ⟨s0, s0m, s0stop⟩ := exists_sink fC (card_pos.mp (by omega)) sC
  have ks0 : Sink D C s0 := fun z zm => s0stop z zm
  -- the `C'`-sink `γ`
  obtain ⟨γ, γm, γstop⟩ := exists_sink (free.mono_set c'V) (card_pos.mp (by rw [flat2]; omega))
    (by omega)
  have close : ∀ x, x ∈ V → ∀ m, m + 1 ≤ q → Walk D V x γ m → D γ x = true → False :=
    fun x xV m mq w arc => free x (m+1) (by omega) mq (w.snoc xV arc)
  have s0γ : D s0 γ = true := (mem_outN.mp (sinkC' s0 s0m ks0 γm)).2
  -- rows of `C` reach `γ` within `r` steps
  have reachC : ∀ c ∈ C, ∃ m, m ≤ r ∧ Walk D V c γ m := by
    intro c cm
    obtain ⟨s, sm, stop, m, ml, walk⟩ := reach_sink_of_card fC sC cm
    exact ⟨m+1, by omega,
      (walk.mono cV).snoc (c'V γm) (mem_outN.mp (sinkC' s sm (fun z zm => stop z zm) γm)).2⟩
  -- rows of `B₀` that are not `(r-1)`-deep reach `γ` within `r` steps
  have reachB0 : ∀ b ∈ B0, ¬ Deep D B0 (r-1) b → ∃ m, m ≤ r ∧ Walk D V b γ m := by
    intro b bm nd
    simp only [Deep, not_forall, not_le, exists_prop] at nd
    obtain ⟨β, βm, stop, k, wk, lt⟩ := nd
    have βs := (mem_outN.mp (sinkC β βm stop s0m)).2
    exact ⟨k+1+1, by omega, ((wk.mono (b0B.trans bV)).snoc (cV s0m) βs).snoc (c'V γm) s0γ⟩
  -- sinks of `A` reach `γ` within `4` steps; rows of `A` that are not `(r-2)`-deep within `r + 1`
  have reachAγ : ∀ σ ∈ A, Sink D A σ → ∃ m, m ≤ 4 ∧ Walk D V σ γ m := by
    intro σ σm σs
    obtain ⟨k, kl, w⟩ := reachA σ σm σs s0 s0m
    exact ⟨k+1, by omega, w.snoc (c'V γm) s0γ⟩
  have reachA' : ∀ a ∈ A, ¬ Deep D A (r-2) a → ∃ m, m ≤ r + 1 ∧ Walk D V a γ m := by
    intro a am nd
    simp only [Deep, not_forall, not_le, exists_prop] at nd
    obtain ⟨t, tm, tstop, k, wk, lt⟩ := nd
    obtain ⟨k', kl, w'⟩ := reachAγ t tm tstop
    exact ⟨k + k', by omega, (wk.mono aV).append w'⟩
  -- the deep rows of `B₀`
  let G := B0.filter (Deep D B0 (r-1))
  have gcard : G.card + Z.card ≤ 2 ∨ G.card = 0 := by
    by_cases ge : G.Nonempty
    · have := deep_card_of (G := G) fB0 sB0 (filter_subset _ _) (fun z zm => (mem_filter.mp zm).2) ge
      omega
    · rw [not_nonempty_iff_eq_empty.mp ge, card_empty]; omega
  have heads : outN D V γ ⊆ L (g+3) := by
    intro y ym
    have arc := (mem_outN.mp ym).2
    obtain ⟨j, jle, yj⟩ := step (g+2) le_rfl γ γm y ym
    have yV := sub j yj
    rcases (by omega : j = g + 3 ∨ j = g + 2 ∨ j = g + 1 ∨ j = g ∨ j = g - 1 ∨ j + 2 ≤ g) with
      e | e | e | e | e | e
    · subst e; exact yj
    · subst e; exact (γstop y yj arc).elim
    · -- `y ∈ C`
      subst e
      obtain ⟨m, ml, w⟩ := reachC y yj
      exact (close y yV m (by omega) w arc).elim
    · -- `y ∈ B`
      rw [e] at yj
      exfalso
      have noC : ∀ w ∈ C, D y w ≠ true := fun w wm yw => by
        obtain ⟨m, ml, ww⟩ := reachC w wm
        exact close y yV (m+1) (by omega) (Walk.step (cV wm) yw ww) arc
      have inG : ∀ w ∈ B0, D y w = true → w ∈ G := by
        intro w wm yw
        refine mem_filter.mpr ⟨wm, ?_⟩
        by_contra nd
        obtain ⟨m, ml, ww⟩ := reachB0 w wm nd
        exact close y yV (m+1) (by omega) (Walk.step (bV (b0B wm)) yw ww) arc
      by_cases yZ : y ∈ Z
      · -- heads of `y` in `A` are `(r-2)`-deep, heads in `B` lie in `G`
        let GA := A.filter (Deep D A (r-2))
        have split : outN D V y ⊆ GA ∪ G := by
          intro w wm
          have yw := (mem_outN.mp wm).2
          rcases far y yj w wm with h | h | h
          · refine mem_union_left _ (mem_filter.mpr ⟨h, ?_⟩)
            intro t tm tstop k wk
            by_contra! short
            have notY : D t y ≠ true := fun ty =>
              free w (k+1+1) (by omega) (by omega) (((wk.mono aV).snoc yV ty).snoc (aV h) yw)
            have tβ : D t β0 = true := by
              by_contra hh
              exact miss t tm tstop y yj β0 (b0B β0m) (fun e => (mem_sdiff.mp (e ▸ β0m)).2 yZ)
                notY hh
            have βs := (mem_outN.mp (sinkC β0 β0m kβ0 s0m)).2
            exact close y yV _ (by omega) (Walk.step (aV h) yw
              ((((wk.mono aV).snoc (bV (b0B β0m)) tβ).snoc (cV s0m) βs).snoc (c'V γm) s0γ)) arc
          · have wZ : w ∉ Z := fun wZ => noParZ w wZ y yj yw
            exact mem_union_right _ (inG w (mem_sdiff.mpr ⟨h, wZ⟩) yw)
          · exact (noC w h yw).elim
        have c1 := (quota g (by omega) y yj).trans ((card_le_card split).trans (card_union_le _ _))
        have zpos := card_pos.mpr ⟨y, yZ⟩
        have ga : GA.card ≤ 2 := by
          by_cases ge : GA.Nonempty
          · have := deep_card_of (G := GA) fA sA (filter_subset _ _)
              (fun z zm => (mem_filter.mp zm).2) ge
            omega
          · rw [not_nonempty_iff_eq_empty.mp ge, card_empty]; omega
        omega
      · have yB0 : y ∈ B0 := mem_sdiff.mpr ⟨yj, yZ⟩
        have split : outN D V y ⊆ G := fun w wm => by
          have yw := (mem_outN.mp wm).2
          rcases mem_union.mp (keepB0 y yB0 wm) with h | h
          · exact inG w h yw
          · exact (noC w h yw).elim
        have c1 := (quota g (by omega) y yj).trans (card_le_card split)
        omega
    · -- `y ∈ A`
      have yA : y ∈ A := by rw [hA, ← e]; exact yj
      exfalso
      by_cases deep : Deep D A (r-2) y
      swap
      · obtain ⟨m, ml, w⟩ := reachA' y yA deep
        exact close y yV m (by omega) w arc
      have inner := deep_heads fA sA yA deep
      rw [cA] at inner
      have nsinks := sink_count fA sA (a := r - 2) (by omega) (singleton_subset_iff.mpr yA)
        (fun z zm => by rw [mem_singleton.mp zm]; exact deep) (singleton_nonempty y)
      rw [card_singleton, cA] at nsinks
      have zc := zsinks
      have split : outN D V y ⊆ outN D A y ∪ (Z ∪ G) := by
        intro w wm
        have yw := (mem_outN.mp wm).2
        rcases mem_union.mp (keepA y yA wm) with h | h
        · exact mem_union_left _ (mem_outN.mpr ⟨h, yw⟩)
        by_cases wZ : w ∈ Z
        · exact mem_union_right _ (mem_union_left _ wZ)
        have w0 : w ∈ B0 := mem_sdiff.mpr ⟨h, wZ⟩
        refine mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨w0, ?_⟩))
        by_contra nd
        obtain ⟨m, ml, ww⟩ := reachB0 w w0 nd
        exact close y yV (m+1) (by omega) (Walk.step (bV h) yw ww) arc
      have c1 := (quota (g-1) (by omega) y yA).trans ((card_le_card split).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
      omega
    · -- `y ∈ L j`, `j ≤ g - 2`
      exfalso
      have xq : (L j).card ≤ q := by rw [size j (by omega)]; omega
      have yq : (L (j+1)).card ≤ q := by rw [size (j+1) (by omega)]; omega
      have keepY := keepF j (by omega) y yj
      have rank : r ≤ (outN D (L j ∪ L (j+1)) y).card := (quota j (by omega) y yj).trans
        (card_le_card (fun x xm => mem_outN.mpr ⟨keepY xm, (mem_outN.mp xm).2⟩))
      have pos : (outN D (L (j+1)) y).Nonempty := by
        have internal : outN D (L j) y ⊆ (L j).erase y := fun x xm => mem_erase.mpr
          ⟨fun e => loopfree free (by omega) yV (e ▸ (mem_outN.mp xm).2), outN_subset xm⟩
        have cap := card_le_card internal
        rw [card_erase_of_mem yj, size j (by omega)] at cap
        rw [card_outN_union (apart j (by omega))] at rank
        exact card_pos.mp (by omega)
      obtain ⟨s, sm, ss, k, len, road⟩ := SinkTransit.two_routes free (sub j) (sub (j+1))
        xq yq yj (apart j (by omega)) rank pos (sinksF j (by omega))
      have plus := len.trans (Nat.min_le_left _ _)
      have minus := len.trans (Nat.min_le_right _ _)
      rw [size j (by omega)] at plus
      rw [size (j+1) (by omega)] at minus
      obtain ⟨σ, σm, σs, chain⟩ : ∃ σ ∈ A, Sink D A σ ∧ Walk D V s σ (g - 2 - j) := by
        by_cases last : j + 2 = g
        · refine ⟨s, by rw [hA, ← last]; exact sm, by rw [hA, ← last]; exact ss, ?_⟩
          rw [show g - 2 - j = 0 by omega]; exact .refl s
        obtain ⟨σ, σm, σstop⟩ := exists_sink fA (card_pos.mp (by omega)) sA
        refine ⟨σ, σm, fun z zm => σstop z zm, ?_⟩
        have w := EqualLayerTransit.from_sink L free sub (g-1)
          (fun i _ ii => (size i (by omega)).le.trans hq'.le)
          (fun i _ ii => card_pos.mp (by rw [size i (by omega)]; exact hr))
          (fun i _ ii => sinksF i (by omega)) (by omega : j + 1 < g - 1) sm ss σm
        rwa [show g - 1 - (j+1) = g - 2 - j by omega] at w
      obtain ⟨k', kl, w'⟩ := reachAγ σ σm σs
      exact close y yV (k + (g - 2 - j) + k') (by omega) ((road.append chain).append w') arc
  have := (quota (g+2) le_rfl γ γm).trans (card_le_card heads)
  omega

#print axioms wide_two_flat_false
end LeanCH.BR.WideTwoFlat

-- Extracted from R10 UnitWideWide.lean at SHA-256 e4514f12021952ab4c5c20ec0e807d9df1d6e1bd9d9326034f68edac97697c03.
/-!
# Two unit-wide layers in a row, then a dip, at `q ≥ r + 2`

Layers `A` (width `r`), `B` (width `r + 1`), `C` (width `r + 1`), `W` (width `≤ r - 1`) of a
`q`-free graph, `r + 2 ≤ q`, `4 ≤ r` (`UWW`): rows of `A`, `B`, `C` have out-degree `≥ r`,
heads of `A` lie in `A ∪ B`, of `B` in `A ∪ B ∪ C`, of `C` in `A ∪ B ∪ C ∪ W`, and every row of
`C` has a parent in `B`. Impossible (`uww_false`). Total excess `2 = q - r`.

`Z` = rows of `B` with a head in `A`, `B₀ = B \ Z` (closed into `B₀ ∪ C`, as in
`DelayedDip.wide_split`). `A`-sinks omit at most one row of `B`, `B₀`-sinks at most one row of
`C`. Every `C`-sink returns into `A ∪ B` because `|W| < r`.

* (`cyc3`) a return `s → y ∈ A` makes the `A`-sink below `y` omit every `B`-parent of `s`, so `s`
  has a unique `B`-parent.
* (`lemK`) a return `s → y ∈ A` whose unique parent `p` is the only `B₀`-sink is impossible:
  either `y` is `(r-1)`-deep (then `Z = ∅` and the heads of `y` in `B` are `r`-deep in `B₀`), or
  the sink below `y` heads a `B₀`-parent of `p` (or, if `B₀ = {p}`, the `r` rows of `Z` need `r`
  distinct `A`-sinks other than it).
* (`MC`) every `C`-sink is omitted by some `B₀`-sink.
* (`noArc`) no row of `C` heads a `C`-sink: the sink below its return would omit two rows of
  `C`, except in deep cases, which a degree count closes; the case of an `r`-deep return target
  in `B₀` uses a second `C`-sink among the heads of that target.
* So `C` has no arcs, its `r + 1` rows are omitted by distinct `B₀`-sinks: `Z = ∅` and every
  row of `B` is a sink of `B`. Then two rows of `C` and their returns close a `4`-cycle.

Generic in `q`, `r`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.UnitWideWide
open Finset BRq2 BRq3 BR45 BRsGen SinkReturnAncestors SinkDepthReturn FlatPersist DipCost DelayedDip

/-- Layers of widths `r`, `r + 1`, `r + 1`, `≤ r - 1` at cutoff `q ≥ r + 2`. -/
structure UWW (D : CH.Digraph) (V A B C W : Finset ℕ) (q r : ℕ) : Prop where
  free : QFree D V q
  av : A ⊆ V
  bv : B ⊆ V
  cv : C ⊆ V
  ca : A.card = r
  cb : B.card = r + 1
  cc : C.card = r + 1
  cw : W.card + 1 ≤ r
  hq : r + 2 ≤ q
  degA : ∀ a ∈ A, r ≤ (outN D V a).card
  degB : ∀ b ∈ B, r ≤ (outN D V b).card
  degC : ∀ c ∈ C, r ≤ (outN D V c).card
  headsA : ∀ a ∈ A, outN D V a ⊆ A ∪ B
  headsB : ∀ b ∈ B, outN D V b ⊆ A ∪ B ∪ C
  headsC : ∀ c ∈ C, outN D V c ⊆ A ∪ B ∪ C ∪ W
  parC : ∀ c ∈ C, ∃ p ∈ B, D p c = true

/-- **Two unit-wide layers and a dip.** -/
theorem uww_false {D : CH.Digraph} {V A B C W : Finset ℕ} {q r : ℕ}
    (w : UWW D V A B C W q r) (four : 4 ≤ r) : False := by
  classical
  have hq := w.hq
  have ca := w.ca
  have cb := w.cb
  have cc := w.cc
  have cw := w.cw
  have fA : QFree D A q := w.free.mono_set w.av
  have sA : A.card ≤ q := by omega
  have fC : QFree D C q := w.free.mono_set w.cv
  have sC : C.card ≤ q := by omega
  ---------------------------------------------------------------- sinks of `A`
  have sinkB : ∀ σ ∈ A, Sink D A σ → outN D V σ ⊆ B := fun σ sm stop x xm =>
    (mem_union.mp (w.headsA σ sm xm)).resolve_left (fun xa => stop x xa (mem_outN.mp xm).2)
  have missA : ∀ σ ∈ A, Sink D A σ → ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' →
      D σ z ≠ true → D σ z' ≠ true → False := by
    intro σ sm stop z zb z' zb' ne h1 h2
    have sub2 : outN D V σ ⊆ (B.erase z).erase z' := by
      intro x xm
      have xb := sinkB σ sm stop xm
      have arc := (mem_outN.mp xm).2
      exact mem_erase.mpr ⟨fun e => h2 (e ▸ arc), mem_erase.mpr ⟨fun e => h1 (e ▸ arc), xb⟩⟩
    have c1 := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, zb'⟩), card_erase_of_mem zb, cb] at c1
    have := w.degA σ sm
    omega
  have reachA : ∀ a ∈ A, ∃ t ∈ A, Sink D A t ∧ ∃ m, m < r ∧ Walk D A a t m := by
    intro a am
    obtain ⟨t, tm, tstop, m, ml, walk⟩ := reach_sink_of_card fA sA am
    exact ⟨t, tm, fun z zm => tstop z zm, m, by omega, walk⟩
  have oneSink : ∀ a ∈ A, Deep D A (r - 1) a → ∀ t ∈ A, Sink D A t → ∀ t' ∈ A, Sink D A t' →
      t = t' := by
    intro a am deep t tm ts t' tm' ts'
    set S := A.filter (Sink D A) with hS
    have := sink_count fA sA (a := r - 1) (by omega) (singleton_subset_iff.mpr am)
      (fun z zm => by rw [mem_singleton.mp zm]; exact deep) (singleton_nonempty a)
    rw [card_singleton, ca, ← hS] at this
    have h1 : S.card ≤ 1 := by omega
    exact card_le_one.mp h1 t (mem_filter.mpr ⟨tm, ts⟩) t' (mem_filter.mpr ⟨tm', ts'⟩)
  -- a return of a `C`-row into `A` closes through any `B`-parent
  have cyc3 : ∀ s ∈ C, ∀ y ∈ A, D s y = true → ∀ t ∈ A, ∀ m, Walk D A y t m → m < r →
      ∀ p ∈ B, D p s = true → D t p ≠ true := by
    intro s sm y ym sy t tm m wk ml p pm ps tp
    exact w.free t (m + 1 + 1 + 1) (by omega) (by omega)
      (Walk.step (w.bv pm) tp (Walk.step (w.cv sm) ps (Walk.step (w.av ym) sy (wk.mono w.av))))
  have oneParent : ∀ s ∈ C, ∀ y ∈ A, D s y = true → ∀ p ∈ B, D p s = true →
      ∀ p' ∈ B, D p' s = true → p = p' := by
    intro s sm y ym sy p pm ps p' pm' ps'
    obtain ⟨t, tm, ts, m, ml, wk⟩ := reachA y ym
    by_contra ne
    exact missA t tm ts p pm p' pm' ne (cyc3 s sm y ym sy t tm m wk ml p pm ps)
      (cyc3 s sm y ym sy t tm m wk ml p' pm' ps')
  ---------------------------------------------------------------- `Z` and `B₀`
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ℕ, ∀ z, z ∈ Z ↔ z ∈ B ∧ ∃ y ∈ A, D z y = true :=
    ⟨_, fun z => mem_filter⟩
  set B0 := B \ Z with hB0
  have zB : Z ⊆ B := fun z zm => ((hZ z).mp zm).1
  have b0B : B0 ⊆ B := sdiff_subset
  have cardB0 : B0.card + Z.card = r + 1 := by rw [← cb]; exact card_sdiff_add_card_eq_card zB
  have fB0 : QFree D B0 q := w.free.mono_set (b0B.trans w.bv)
  have sB0 : B0.card ≤ q := by omega
  have zomit : ∀ z ∈ B, ∀ y ∈ A, D z y = true → ∀ t ∈ A, ∀ m, Walk D A y t m → m < r →
      D t z ≠ true := by
    intro z zm y ym zy t tm m wk ml tz
    exact w.free y (m + 1 + 1) (by omega) (by omega)
      (((wk.mono w.av).snoc (w.bv zm) tz).snoc (w.av ym) zy)
  have noParZ : ∀ x ∈ Z, ∀ b ∈ B, D b x ≠ true := by
    intro x xZ b bm bx
    obtain ⟨xB, y, ym, xy⟩ := (hZ x).mp xZ
    obtain ⟨t, tm, ts, m, ml, wk⟩ := reachA y ym
    have notx := zomit x xB y ym xy t tm m wk ml
    by_cases e : b = x
    · rw [e] at bx; exact loopfree w.free (by omega) (w.bv xB) bx
    have tb : D t b = true := by
      by_contra h
      exact missA t tm ts x xB b bm (Ne.symm e) notx h
    exact w.free y (m + 1 + 1 + 1) (by omega) (by omega)
      ((((wk.mono w.av).snoc (w.bv bm) tb).snoc (w.bv xB) bx).snoc (w.av ym) xy)
  have keepB0 : ∀ v ∈ B0, outN D V v ⊆ B0 ∪ C := by
    intro v vm x xm
    obtain ⟨vb, vz⟩ := mem_sdiff.mp vm
    have arc := (mem_outN.mp xm).2
    rcases mem_union.mp (w.headsB v vb xm) with h | h
    · rcases mem_union.mp h with h | h
      · exact absurd ((hZ v).mpr ⟨vb, x, h, arc⟩) vz
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun xz => noParZ x xz v vb arc⟩)
    · exact mem_union_right _ h
  have sinkC0 : ∀ β ∈ B0, Sink D B0 β → outN D V β ⊆ C := fun β βm stop x xm =>
    (mem_union.mp (keepB0 β βm xm)).resolve_left (fun h => stop x h (mem_outN.mp xm).2)
  have missB0 : ∀ β ∈ B0, Sink D B0 β → ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      D β c ≠ true → D β c' ≠ true → False := by
    intro β βm stop c cm c' cm' ne h1 h2
    have sub2 : outN D V β ⊆ (C.erase c).erase c' := by
      intro x xm
      have xc := sinkC0 β βm stop xm
      have arc := (mem_outN.mp xm).2
      exact mem_erase.mpr ⟨fun e => h2 (e ▸ arc), mem_erase.mpr ⟨fun e => h1 (e ▸ arc), xc⟩⟩
    have c1 := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, cm'⟩), card_erase_of_mem cm, cc] at c1
    have := w.degB β (b0B βm)
    omega
  have reachB0 : ∀ b ∈ B0, ∃ t ∈ B0, Sink D B0 t ∧ ∃ m, m < B0.card ∧ Walk D B0 b t m := by
    intro b bm
    obtain ⟨t, tm, tstop, m, ml, walk⟩ := reach_sink_of_card fB0 sB0 bm
    exact ⟨t, tm, fun z zm => tstop z zm, m, ml, walk⟩
  -- rows of `Z` need distinct omitting `A`-sinks
  have zcount : ∀ T : Finset ℕ, (∀ z ∈ Z, ∃ t ∈ T, t ∈ A ∧ Sink D A t ∧ D t z ≠ true) →
      Z.card ≤ T.card := by
    intro T pick
    by_contra! big
    let f : ℕ → ℕ := fun z => if h : z ∈ Z then (pick z h).choose else 0
    have fspec : ∀ z ∈ Z, f z ∈ T ∧ f z ∈ A ∧ Sink D A (f z) ∧ D (f z) z ≠ true := by
      intro z zm
      simp only [f, zm, dite_true]
      exact (pick z zm).choose_spec
    obtain ⟨z, zm, z', zm', ne, eq⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to big (fun z zm => (fspec z zm).1)
    obtain ⟨-, fa, fs, fz⟩ := fspec z zm
    obtain ⟨-, -, -, fz'⟩ := fspec z' zm'
    rw [← eq] at fz'
    exact missA (f z) fa fs z (zB zm) z' (zB zm') ne fz fz'
  have zr : Z.card ≤ r := by
    have := zcount A (by
      intro z zm
      obtain ⟨zb, y, ym, zy⟩ := (hZ z).mp zm
      obtain ⟨t, tm, ts, m, ml, wk⟩ := reachA y ym
      exact ⟨t, tm, tm, ts, zomit z zb y ym zy t tm m wk ml⟩)
    omega
  have B0ne : B0.Nonempty := card_pos.mp (by omega)
  ---------------------------------------------------------------- returns of `C`-sinks
  have retC : ∀ s ∈ C, Sink D C s → ∃ x, D s x = true ∧ (x ∈ A ∨ x ∈ B) := by
    intro s sm stop
    by_contra! none
    have sub : outN D V s ⊆ W := by
      intro x xm
      have arc := (mem_outN.mp xm).2
      rcases mem_union.mp (w.headsC s sm xm) with h | h
      · rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · exact ((none x arc).1 h).elim
          · exact ((none x arc).2 h).elim
        · exact (stop x h arc).elim
      · exact h
    have := (w.degC s sm).trans (card_le_card sub)
    omega
  ---------------------------------------------------------------- lemma K
  have lemK : ∀ s ∈ C, ∀ y ∈ A, D s y = true → ∀ p ∈ B0, D p s = true →
      (∀ p' ∈ B, D p' s = true → p' = p) → (∀ β ∈ B0, Sink D B0 β → β = p) → False := by
    intro s sm y ym sy p pm ps _uniq allp
    have pB := b0B pm
    have pZ : p ∉ Z := (mem_sdiff.mp pm).2
    by_cases deep : Deep D A (r - 1) y
    · have inner := deep_heads fA sA ym deep
      rw [ca] at inner
      obtain ⟨t0, t0m, t0s, m0, m0l, wk0⟩ := reachA y ym
      have t0p := cyc3 s sm y ym sy t0 t0m m0 wk0 m0l p pB ps
      have zE : Z = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z zm
        obtain ⟨zb, y', ym', zy'⟩ := (hZ z).mp zm
        obtain ⟨t', tm', ts', m', ml', wk'⟩ := reachA y' ym'
        have e := oneSink y ym deep t' tm' ts' t0 t0m t0s
        rw [← e] at t0p
        have tz := zomit z zb y' ym' zy' t' tm' m' wk' ml'
        have zp : z ≠ p := fun e' => by rw [e'] at zm; exact pZ zm
        exact missA t' tm' ts' z zb p pB zp tz t0p
      let G := B0.filter (Deep D B0 r)
      have split : outN D V y ⊆ outN D A y ∪ G := by
        intro b bm
        have yb := (mem_outN.mp bm).2
        rcases mem_union.mp (w.headsA y ym bm) with h | h
        · exact mem_union_left _ (mem_outN.mpr ⟨h, yb⟩)
        have b0 : b ∈ B0 := mem_sdiff.mpr ⟨h, by rw [zE]; exact notMem_empty b⟩
        refine mem_union_right _ (mem_filter.mpr ⟨b0, ?_⟩)
        intro β βm stop k wk
        have e := allp β βm stop
        rw [e] at wk
        by_contra! short
        exact w.free y (k + 1 + 1 + 1) (by omega) (by omega)
          (((Walk.step (w.bv h) yb (wk.mono (b0B.trans w.bv))).snoc (w.cv sm) ps).snoc
            (w.av ym) sy)
      have c1 := (w.degA y ym).trans ((card_le_card split).trans (card_union_le _ _))
      have cB0 : B0.card = r + 1 := by rw [zE, card_empty] at cardB0; omega
      by_cases ge : G.Nonempty
      · have := deep_card_of (G := G) fB0 sB0 (filter_subset _ _)
          (fun z zm => (mem_filter.mp zm).2) ge
        omega
      · rw [not_nonempty_iff_eq_empty.mp ge, card_empty] at c1
        omega
    · simp only [Deep, not_forall, not_le, exists_prop] at deep
      obtain ⟨t, tm, tstop, k, wk, lt⟩ := deep
      have ts : Sink D A t := fun z zm => tstop z zm
      have tp := cyc3 s sm y ym sy t tm k wk (by omega) p pB ps
      have thead : ∀ b ∈ B, b ≠ p → D t b = true := by
        intro b bm ne
        by_contra h
        exact missA t tm ts b bm p pB ne h tp
      by_cases big : 2 ≤ B0.card
      · obtain ⟨b0, b0m, b0ne⟩ := exists_mem_ne (show 1 < B0.card by omega) p
        obtain ⟨β, βm, βs, m, ml, wb⟩ := reachB0 b0 b0m
        have e := allp β βm βs
        rw [e] at wb
        obtain ⟨b, bm, bp⟩ := WideLayerReturn.last_parent b0m wb b0ne
        have bne : b ≠ p := fun e' => by
          rw [e'] at bp; exact loopfree w.free (by omega) (w.bv pB) bp
        have tb := thead b (b0B bm) bne
        exact w.free t (k + 1 + 1 + 1 + 1) (by omega) (by omega)
          (Walk.step (w.bv (b0B bm)) tb (Walk.step (w.bv pB) bp (Walk.step (w.cv sm) ps
            (Walk.step (w.av ym) sy (wk.mono w.av)))))
      · have zc := zcount (A.erase t) (by
          intro z zm
          obtain ⟨zb, y', ym', zy'⟩ := (hZ z).mp zm
          obtain ⟨t', tm', ts', m', ml', wk'⟩ := reachA y' ym'
          have tz := zomit z zb y' ym' zy' t' tm' m' wk' ml'
          have zp : z ≠ p := fun e' => by rw [e'] at zm; exact pZ zm
          refine ⟨t', mem_erase.mpr ⟨fun e => tz (by rw [e]; exact thead z zb zp), tm'⟩,
            tm', ts', tz⟩)
        rw [card_erase_of_mem tm, ca] at zc
        omega
  ---------------------------------------------------------------- (MC)
  have MC : ∀ s ∈ C, Sink D C s → ∃ β ∈ B0, Sink D B0 β ∧ D β s ≠ true := by
    intro s sm stop
    obtain ⟨x, sx, xab⟩ := retC s sm stop
    obtain ⟨p, pm, ps⟩ := w.parC s sm
    rcases xab with xa | xb
    · by_cases other : ∃ β ∈ B0, Sink D B0 β ∧ β ≠ p
      · obtain ⟨β, βm, βs, ne⟩ := other
        exact ⟨β, βm, βs, fun βs' => ne (oneParent s sm x xa sx β (b0B βm) βs' p pm ps)⟩
      · push Not at other
        exfalso
        obtain ⟨β, βm, βstop⟩ := exists_sink fB0 B0ne sB0
        have e := other β βm (fun z zm => βstop z zm)
        rw [← e] at ps pm
        exact lemK s sm x xa sx β βm ps
          (fun p' pm' ps' => (oneParent s sm x xa sx p' pm' ps' β pm ps))
          (fun β' βm' βs' => (other β' βm' βs').trans e.symm)
    · by_cases xz : x ∈ Z
      · obtain ⟨-, a, am, xa⟩ := (hZ x).mp xz
        by_cases deep : Deep D A (r - 1) a
        · by_contra! all
          have inner := deep_heads fA sA am deep
          rw [ca] at inner
          obtain ⟨t0, t0m, t0s, m0, m0l, wk0⟩ := reachA a am
          have t0x := zomit x xb a am xa t0 t0m m0 wk0 m0l
          have zx : ∀ z ∈ Z, z = x := by
            intro z zm
            obtain ⟨zb, y', ym', zy'⟩ := (hZ z).mp zm
            obtain ⟨t', tm', ts', m', ml', wk'⟩ := reachA y' ym'
            have e := oneSink a am deep t' tm' ts' t0 t0m t0s
            rw [← e] at t0x
            by_contra ne
            exact missA t' tm' ts' z zb x xb ne (zomit z zb y' ym' zy' t' tm' m' wk' ml') t0x
          have cB0 : B0.card ≤ r := by have := card_pos.mpr ⟨x, xz⟩; omega
          let G := B0.filter (Deep D B0 (r - 1))
          have split : outN D V a ⊆ outN D A a ∪ G := by
            intro b bm
            have ab := (mem_outN.mp bm).2
            rcases mem_union.mp (w.headsA a am bm) with h | h
            · exact mem_union_left _ (mem_outN.mpr ⟨h, ab⟩)
            have bz : b ∉ Z := fun bz => by
              have e := zx b bz
              rw [e] at ab
              exact digonfree w.free (by omega) (w.av am) (w.bv xb) ab xa
            refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h, bz⟩, ?_⟩)
            intro β βm βs k wk
            by_contra! short
            exact w.free a (k + 1 + 1 + 1 + 1) (by omega) (by omega)
              ((((Walk.step (w.bv h) ab (wk.mono (b0B.trans w.bv))).snoc (w.cv sm)
                (all β βm βs)).snoc (w.bv xb) sx).snoc (w.av am) xa)
          have c1 := (w.degA a am).trans ((card_le_card split).trans (card_union_le _ _))
          by_cases ge : G.Nonempty
          · have := deep_card_of (G := G) fB0 sB0 (filter_subset _ _)
              (fun z zm => (mem_filter.mp zm).2) ge
            omega
          · rw [not_nonempty_iff_eq_empty.mp ge, card_empty] at c1
            omega
        · exfalso
          simp only [Deep, not_forall, not_le, exists_prop] at deep
          obtain ⟨t, tm, tstop, k, wk, lt⟩ := deep
          have ts : Sink D A t := fun z zm => tstop z zm
          have tx := zomit x xb a am xa t tm k wk (by omega)
          have px : p ≠ x := fun e => by
            rw [e] at ps; exact digonfree w.free (by omega) (w.bv xb) (w.cv sm) ps sx
          have tp : D t p = true := by
            by_contra h; exact missA t tm ts p pm x xb px h tx
          exact w.free t (k + 1 + 1 + 1 + 1) (by omega) (by omega)
            (Walk.step (w.bv pm) tp (Walk.step (w.cv sm) ps (Walk.step (w.bv xb) sx
              (Walk.step (w.av am) xa (wk.mono w.av)))))
      · obtain ⟨β, βm, βs, m, ml, wb⟩ := reachB0 x (mem_sdiff.mpr ⟨xb, xz⟩)
        refine ⟨β, βm, βs, fun βs' => ?_⟩
        exact w.free x (m + 1 + 1) (by omega) (by omega)
          (((wb.mono (b0B.trans w.bv)).snoc (w.cv sm) βs').snoc (w.bv xb) sx)
  ---------------------------------------------------------------- (noArc)
  have noArc : ∀ s ∈ C, Sink D C s → ∀ c ∈ C, D c s = true → False := by
    intro s sm stop c cm cs
    have cne : c ≠ s := fun e => by
      rw [e] at cs; exact loopfree w.free (by omega) (w.cv sm) cs
    obtain ⟨x, sx, xab⟩ := retC s sm stop
    obtain ⟨p, pm, ps⟩ := w.parC s sm
    rcases xab with xa | xb
    · by_cases deep : Deep D A (r - 1) x
      · have inner := deep_heads fA sA xa deep
        rw [ca] at inner
        obtain ⟨t0, t0m, t0s, m0, m0l, wk0⟩ := reachA x xa
        have t0p := cyc3 s sm x xa sx t0 t0m m0 wk0 m0l p pm ps
        have zp : ∀ z ∈ Z, z = p := by
          intro z zm
          obtain ⟨zb, y', ym', zy'⟩ := (hZ z).mp zm
          obtain ⟨t', tm', ts', m', ml', wk'⟩ := reachA y' ym'
          have e := oneSink x xa deep t' tm' ts' t0 t0m t0s
          rw [← e] at t0p
          by_contra ne
          exact missA t' tm' ts' z zb p pm ne (zomit z zb y' ym' zy' t' tm' m' wk' ml') t0p
        let G := B0.filter (Deep D B0 (r - 1))
        have split : outN D V x ⊆ outN D A x ∪ G := by
          intro b bm
          have xb' := (mem_outN.mp bm).2
          rcases mem_union.mp (w.headsA x xa bm) with h | h
          · exact mem_union_left _ (mem_outN.mpr ⟨h, xb'⟩)
          have bz : b ∉ Z := fun bz => by
            have e := zp b bz
            rw [e] at xb'
            exact w.free x 3 (by omega) (by omega)
              (Walk.step (w.bv pm) xb' (Walk.step (w.cv sm) ps (Walk.step (w.av xa) sx (.refl x))))
          refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h, bz⟩, ?_⟩)
          intro β βm βs k wk
          by_contra! short
          have wv := Walk.step (w.bv h) xb' (wk.mono (b0B.trans w.bv))
          by_cases βsArc : D β s = true
          · exact w.free x (k + 1 + 1 + 1) (by omega) (by omega)
              ((wv.snoc (w.cv sm) βsArc).snoc (w.av xa) sx)
          · have βc : D β c = true := by
              by_contra h2
              exact missB0 β βm βs s sm c cm (Ne.symm cne) βsArc h2
            exact w.free x (k + 1 + 1 + 1 + 1) (by omega) (by omega)
              (((wv.snoc (w.cv cm) βc).snoc (w.cv sm) cs).snoc (w.av xa) sx)
        have c1 := (w.degA x xa).trans ((card_le_card split).trans (card_union_le _ _))
        by_cases ge : G.Nonempty
        · have := deep_card_of (G := G) fB0 sB0 (filter_subset _ _)
            (fun z zm => (mem_filter.mp zm).2) ge
          omega
        · rw [not_nonempty_iff_eq_empty.mp ge, card_empty] at c1
          omega
      · simp only [Deep, not_forall, not_le, exists_prop] at deep
        obtain ⟨t, tm, tstop, k, wk, lt⟩ := deep
        have ts : Sink D A t := fun z zm => tstop z zm
        have tp := cyc3 s sm x xa sx t tm k wk (by omega) p pm ps
        have uniqC : ∀ p' ∈ B, D p' c = true → p' = p := by
          intro p' pm' pc
          by_contra ne
          have tp' : D t p' = true := by
            by_contra h; exact missA t tm ts p' pm' p pm ne h tp
          exact w.free t (k + 1 + 1 + 1 + 1) (by omega) (by omega)
            (Walk.step (w.bv pm') tp' (Walk.step (w.cv cm) pc (Walk.step (w.cv sm) cs
              (Walk.step (w.av xa) sx (wk.mono w.av)))))
        have allp : ∀ β ∈ B0, Sink D B0 β → β = p := by
          intro β βm βs
          by_cases h1 : D β s = true
          · exact oneParent s sm x xa sx β (b0B βm) h1 p pm ps
          · have h2 : D β c = true := by
              by_contra h2; exact missB0 β βm βs s sm c cm (Ne.symm cne) h1 h2
            exact uniqC β (b0B βm) h2
        obtain ⟨β, βm, βstop⟩ := exists_sink fB0 B0ne sB0
        have e := allp β βm (fun z zm => βstop z zm)
        rw [← e] at ps pm
        exact lemK s sm x xa sx β βm ps
          (fun p' pm' ps' => oneParent s sm x xa sx p' pm' ps' β pm ps)
          (fun β' βm' βs' => (allp β' βm' βs').trans e.symm)
    · by_cases xz : x ∈ Z
      · obtain ⟨-, a, am, xa⟩ := (hZ x).mp xz
        by_cases deep : Deep D A (r - 1) a
        · have inner := deep_heads fA sA am deep
          rw [ca] at inner
          obtain ⟨t0, t0m, t0s, m0, m0l, wk0⟩ := reachA a am
          have t0x := zomit x xb a am xa t0 t0m m0 wk0 m0l
          have zx : ∀ z ∈ Z, z = x := by
            intro z zm
            obtain ⟨zb, y', ym', zy'⟩ := (hZ z).mp zm
            obtain ⟨t', tm', ts', m', ml', wk'⟩ := reachA y' ym'
            have e := oneSink a am deep t' tm' ts' t0 t0m t0s
            rw [← e] at t0x
            by_contra ne
            exact missA t' tm' ts' z zb x xb ne (zomit z zb y' ym' zy' t' tm' m' wk' ml') t0x
          have cB0 : B0.card ≤ r := by have := card_pos.mpr ⟨x, xz⟩; omega
          let G := B0.filter (Deep D B0 (r - 2))
          have split : outN D V a ⊆ outN D A a ∪ G := by
            intro b bm
            have ab := (mem_outN.mp bm).2
            rcases mem_union.mp (w.headsA a am bm) with h | h
            · exact mem_union_left _ (mem_outN.mpr ⟨h, ab⟩)
            have bz : b ∉ Z := fun bz => by
              have e := zx b bz
              rw [e] at ab
              exact digonfree w.free (by omega) (w.av am) (w.bv xb) ab xa
            refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h, bz⟩, ?_⟩)
            intro β βm βs k wk
            by_contra! short
            have wv := Walk.step (w.bv h) ab (wk.mono (b0B.trans w.bv))
            by_cases βsArc : D β s = true
            · exact w.free a (k + 1 + 1 + 1 + 1) (by omega) (by omega)
                (((wv.snoc (w.cv sm) βsArc).snoc (w.bv xb) sx).snoc (w.av am) xa)
            · have βc : D β c = true := by
                by_contra h2
                exact missB0 β βm βs s sm c cm (Ne.symm cne) βsArc h2
              exact w.free a (k + 1 + 1 + 1 + 1 + 1) (by omega) (by omega)
                ((((wv.snoc (w.cv cm) βc).snoc (w.cv sm) cs).snoc (w.bv xb) sx).snoc (w.av am) xa)
          have c1 := (w.degA a am).trans ((card_le_card split).trans (card_union_le _ _))
          by_cases ge : G.Nonempty
          · have := deep_card_of (G := G) fB0 sB0 (filter_subset _ _)
              (fun z zm => (mem_filter.mp zm).2) ge
            omega
          · rw [not_nonempty_iff_eq_empty.mp ge, card_empty] at c1
            omega
        · simp only [Deep, not_forall, not_le, exists_prop] at deep
          obtain ⟨t, tm, tstop, k, wk, lt⟩ := deep
          have ts : Sink D A t := fun z zm => tstop z zm
          have tx := zomit x xb a am xa t tm k wk (by omega)
          have px : p ≠ x := fun e => by
            rw [e] at ps; exact digonfree w.free (by omega) (w.bv xb) (w.cv sm) ps sx
          have tp : D t p = true := by
            by_contra h; exact missA t tm ts p pm x xb px h tx
          exact w.free t (k + 1 + 1 + 1 + 1) (by omega) (by omega)
            (Walk.step (w.bv pm) tp (Walk.step (w.cv sm) ps (Walk.step (w.bv xb) sx
              (Walk.step (w.av am) xa (wk.mono w.av)))))
      · have x0 : x ∈ B0 := mem_sdiff.mpr ⟨xb, xz⟩
        by_cases deepx : Deep D B0 r x
        · -- an `r`-deep return target: a second `C`-sink among the heads of `x`
          have one := deep_card_of (G := {x}) fB0 sB0 (singleton_subset_iff.mpr x0)
            (fun z zm => by rw [mem_singleton.mp zm]; exact deepx) (singleton_nonempty x)
          rw [card_singleton] at one
          have zE : Z = ∅ := card_eq_zero.mp (by omega)
          have cB0 : B0.card = r + 1 := by omega
          obtain ⟨β0, β0m, β0s, m0, m0l, wk0⟩ := reachB0 x x0
          have β0sNot : D β0 s ≠ true := fun h =>
            w.free x (m0 + 1 + 1) (by omega) (by omega)
              (((wk0.mono (b0B.trans w.bv)).snoc (w.cv sm) h).snoc (w.bv xb) sx)
          have oneB : ∀ β ∈ B0, Sink D B0 β → β = β0 := by
            intro β βm βs
            set S := B0.filter (Sink D B0) with hS
            have := sink_count fB0 sB0 (a := r) (by omega) (singleton_subset_iff.mpr x0)
              (fun z zm => by rw [mem_singleton.mp zm]; exact deepx) (singleton_nonempty x)
            rw [card_singleton, cB0, ← hS] at this
            have hS1 : S.card ≤ 1 := by omega
            exact card_le_one.mp hS1 β (mem_filter.mpr ⟨βm, βs⟩) β0 (mem_filter.mpr ⟨β0m, β0s⟩)
          have innerx := deep_heads fB0 sB0 x0 deepx
          rw [cB0] at innerx
          set E := (C.erase s).erase c with hE
          have Esub : E ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
          have cE : E.card = r - 1 := by
            rw [hE, card_erase_of_mem (mem_erase.mpr ⟨cne, cm⟩), card_erase_of_mem sm, cc]
            omega
          have splitx : outN D V x ⊆ outN D B0 x ∪ outN D E x := by
            intro y ym
            have xy := (mem_outN.mp ym).2
            rcases mem_union.mp (keepB0 x x0 ym) with h | h
            · exact mem_union_left _ (mem_outN.mpr ⟨h, xy⟩)
            · refine mem_union_right _ (mem_outN.mpr ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, h⟩⟩, xy⟩)
              · intro e
                rw [e] at xy
                exact w.free x 3 (by omega) (by omega)
                  (Walk.step (w.cv cm) xy (Walk.step (w.cv sm) cs (Walk.step (w.bv xb) sx (.refl x))))
              · intro e
                rw [e] at xy
                exact digonfree w.free (by omega) (w.bv xb) (w.cv sm) xy sx
          have fullE : E ⊆ outN D V x := by
            have c1 := (w.degB x xb).trans ((card_le_card splitx).trans (card_union_le _ _))
            have eq := eq_of_subset_of_card_le (outN_subset (D := D) (W := E) (y := x)) (by omega)
            intro e em
            have : e ∈ outN D E x := by rw [eq]; exact em
            exact mem_outN.mpr ⟨w.cv (Esub em), (mem_outN.mp this).2⟩
          have Eclosed : ∀ e ∈ E, ∀ c' ∈ C, D e c' = true → c' ∈ E := by
            intro e em c' cm' ec'
            have xe := (mem_outN.mp (fullE em)).2
            refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, cm'⟩⟩
            · intro h
              rw [h] at ec'
              exact w.free x 4 (by omega) (by omega)
                (Walk.step (w.cv (Esub em)) xe (Walk.step (w.cv cm) ec' (Walk.step (w.cv sm) cs
                  (Walk.step (w.bv xb) sx (.refl x)))))
            · intro h
              rw [h] at ec'
              exact w.free x 3 (by omega) (by omega)
                (Walk.step (w.cv (Esub em)) xe (Walk.step (w.cv sm) ec' (Walk.step (w.bv xb) sx
                  (.refl x))))
          obtain ⟨s2, s2m, s2stop⟩ := exists_sink (fC.mono_set Esub) (card_pos.mp (by omega))
            (by omega)
          have s2C : s2 ∈ C := Esub s2m
          have s2sink : Sink D C s2 := fun c' cm' arc => s2stop c' (Eclosed s2 s2m c' cm' arc) arc
          have xs2 := (mem_outN.mp (fullE s2m)).2
          have s2ne : s2 ≠ s := (mem_erase.mp (mem_erase.mp s2m).2).1
          have β0s2 : D β0 s2 = true := by
            by_contra h; exact missB0 β0 β0m β0s s2 s2C s sm s2ne h β0sNot
          obtain ⟨y, s2y, yab⟩ := retC s2 s2C s2sink
          rcases yab with ya | yb
          · obtain ⟨t, tm, ts, k, kl, wkt⟩ := reachA y ya
            have tx : D t x ≠ true := fun h => w.free t (k + 1 + 1 + 1) (by omega) (by omega)
              (Walk.step (w.bv xb) h (Walk.step (w.cv s2C) xs2 (Walk.step (w.av ya) s2y
                (wkt.mono w.av))))
            have tβ : D t β0 ≠ true := fun h => w.free t (k + 1 + 1 + 1) (by omega) (by omega)
              (Walk.step (w.bv (b0B β0m)) h (Walk.step (w.cv s2C) β0s2 (Walk.step (w.av ya) s2y
                (wkt.mono w.av))))
            have xβ : x ≠ β0 := by
              intro e
              have := deepx β0 β0m β0s 0 (by rw [e]; exact .refl β0)
              omega
            exact missA t tm ts x xb β0 (b0B β0m) xβ tx tβ
          · have y0 : y ∈ B0 := mem_sdiff.mpr ⟨yb, by rw [zE]; exact notMem_empty y⟩
            have yx : y ≠ x := fun e => by
              rw [e] at s2y; exact digonfree w.free (by omega) (w.bv xb) (w.cv s2C) xs2 s2y
            have ynd : ¬ Deep D B0 r y := by
              intro dy
              have := deep_card_of (G := {x, y}) fB0 sB0
                (by
                  intro z hz
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with h | h
                  · rw [h]; exact x0
                  · rw [h]; exact y0)
                (by
                  intro z hz
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with h | h
                  · rw [h]; exact deepx
                  · rw [h]; exact dy)
                (insert_nonempty _ _)
              rw [card_pair (Ne.symm yx)] at this
              omega
            simp only [Deep, not_forall, not_le, exists_prop] at ynd
            obtain ⟨β, βm, βstop, k, wkb, lt⟩ := ynd
            have e := oneB β βm (fun z zm => βstop z zm)
            rw [e] at wkb
            exact w.free y (k + 1 + 1) (by omega) (by omega)
              (((wkb.mono (b0B.trans w.bv)).snoc (w.cv s2C) β0s2).snoc (w.bv yb) s2y)
        · simp only [Deep, not_forall, not_le, exists_prop] at deepx
          obtain ⟨β, βm, βstop, k, wk, lt⟩ := deepx
          have βs : Sink D B0 β := fun z zm => βstop z zm
          have h1 : D β s ≠ true := fun h => w.free x (k + 1 + 1) (by omega) (by omega)
            (((wk.mono (b0B.trans w.bv)).snoc (w.cv sm) h).snoc (w.bv xb) sx)
          have h2 : D β c ≠ true := fun h => w.free x (k + 1 + 1 + 1) (by omega) (by omega)
            ((((wk.mono (b0B.trans w.bv)).snoc (w.cv cm) h).snoc (w.cv sm) cs).snoc (w.bv xb) sx)
          exact missB0 β βm βs s sm c cm (Ne.symm cne) h1 h2
  ---------------------------------------------------------------- the count
  have noArcC : ∀ c ∈ C, ∀ c' ∈ C, D c c' ≠ true := by
    intro c cm c' cm' arc
    obtain ⟨s, sm, sstop, m, ml, wk⟩ := reach_sink_of_card fC sC cm'
    have wk' : Walk D C c s (m + 1) := Walk.step cm' arc wk
    by_cases e : c = s
    · rw [← e] at wk'
      exact fC c (m + 1) (by omega) (by omega) wk'
    · obtain ⟨p, pm, ps⟩ := WideLayerReturn.last_parent cm wk' e
      exact noArc s sm (fun z zm => sstop z zm) p pm ps
  have allSink : ∀ c ∈ C, Sink D C c := fun c cm c' cm' arc => noArcC c cm c' cm' arc
  set S := B0.filter (Sink D B0) with hS
  have bigS : C.card ≤ S.card := by
    by_contra! lt
    have pick : ∀ c ∈ C, ∃ β ∈ S, D β c ≠ true := fun c cm => by
      obtain ⟨β, βm, βs, βc⟩ := MC c cm (allSink c cm)
      exact ⟨β, mem_filter.mpr ⟨βm, βs⟩, βc⟩
    let f : ℕ → ℕ := fun c => if h : c ∈ C then (pick c h).choose else 0
    have fspec : ∀ c ∈ C, f c ∈ S ∧ D (f c) c ≠ true := by
      intro c cm
      simp only [f, cm, dite_true]
      exact (pick c cm).choose_spec
    obtain ⟨c, cm, c', cm', ne, eq⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to lt (fun c cm => (fspec c cm).1)
    obtain ⟨fS, fc⟩ := fspec c cm
    obtain ⟨-, fc'⟩ := fspec c' cm'
    rw [← eq] at fc'
    exact missB0 (f c) (mem_filter.mp fS).1 (mem_filter.mp fS).2 c cm c' cm' ne fc fc'
  have Scard : S.card ≤ B0.card := card_filter_le _ _
  have zE : Z = ∅ := card_eq_zero.mp (by omega)
  have allS : ∀ b ∈ B, Sink D B0 b ∧ b ∈ B0 := by
    intro b bm
    have b0 : b ∈ B0 := mem_sdiff.mpr ⟨bm, by rw [zE]; exact notMem_empty b⟩
    refine ⟨?_, b0⟩
    by_contra ns
    have sub : S ⊆ B0.erase b := fun z zm =>
      mem_erase.mpr ⟨fun e => ns (by rw [← e]; exact (mem_filter.mp zm).2), (mem_filter.mp zm).1⟩
    have := card_le_card sub
    rw [card_erase_of_mem b0] at this
    omega
  have retB : ∀ c ∈ C, ∃ x ∈ B, D c x = true := by
    intro c cm
    obtain ⟨x, cx, xab⟩ := retC c cm (allSink c cm)
    rcases xab with xa | xb
    · exfalso
      obtain ⟨c1, c1m, c1ne⟩ := exists_mem_ne (show 1 < C.card by omega) c
      obtain ⟨c2, c2m', c2ne⟩ := exists_mem_ne
        (show 1 < (C.erase c).card by rw [card_erase_of_mem cm]; omega) c1
      obtain ⟨c2c, c2m⟩ := mem_erase.mp c2m'
      obtain ⟨β1, β1m, β1s, β1c⟩ := MC c1 c1m (allSink c1 c1m)
      obtain ⟨β2, β2m, β2s, β2c⟩ := MC c2 c2m (allSink c2 c2m)
      have h1 : D β1 c = true := by
        by_contra h; exact missB0 β1 β1m β1s c1 c1m c cm c1ne β1c h
      have h2 : D β2 c = true := by
        by_contra h; exact missB0 β2 β2m β2s c2 c2m c cm c2c β2c h
      have ne : β1 ≠ β2 := by
        intro e
        rw [← e] at β2c
        exact missB0 β1 β1m β1s c1 c1m c2 c2m (Ne.symm c2ne) β1c β2c
      obtain ⟨t, tm, ts, m, ml, wk⟩ := reachA x xa
      exact missA t tm ts β1 (b0B β1m) β2 (b0B β2m) ne
        (cyc3 c cm x xa cx t tm m wk ml β1 (b0B β1m) h1)
        (cyc3 c cm x xa cx t tm m wk ml β2 (b0B β2m) h2)
    · exact ⟨x, xb, cx⟩
  obtain ⟨c1, c1m⟩ : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨c2, c2m, c2ne⟩ := exists_mem_ne (show 1 < C.card by omega) c1
  obtain ⟨x1, x1m, cx1⟩ := retB c1 c1m
  obtain ⟨x2, x2m, cx2⟩ := retB c2 c2m
  obtain ⟨x1s, x10⟩ := allS x1 x1m
  obtain ⟨x2s, x20⟩ := allS x2 x2m
  have x1c1 : D x1 c1 ≠ true := fun h => digonfree w.free (by omega) (w.cv c1m) (w.bv x1m) cx1 h
  have x2c2 : D x2 c2 ≠ true := fun h => digonfree w.free (by omega) (w.cv c2m) (w.bv x2m) cx2 h
  have x1c2 : D x1 c2 = true := by
    by_contra h; exact missB0 x1 x10 x1s c1 c1m c2 c2m (Ne.symm c2ne) x1c1 h
  have x2c1 : D x2 c1 = true := by
    by_contra h; exact missB0 x2 x20 x2s c2 c2m c1 c1m c2ne x2c2 h
  exact w.free c1 4 (by omega) (by omega)
    (Walk.step (w.bv x1m) cx1 (Walk.step (w.cv c2m) x1c2 (Walk.step (w.bv x2m) cx2
      (Walk.step (w.cv c1m) x2c1 (.refl c1)))))

#print axioms uww_false

/-- **Two unit-wide layers and a dip, unbundled.** -/
theorem uww_layers_false {D : CH.Digraph} {V A B C W : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (bv : B ⊆ V) (cv : C ⊆ V)
    (ca : A.card = r) (cb : B.card = r + 1) (cc : C.card = r + 1) (cw : W.card + 1 ≤ r)
    (four : 4 ≤ r) (hq : r + 2 ≤ q)
    (degA : ∀ a ∈ A, r ≤ (outN D V a).card) (degB : ∀ b ∈ B, r ≤ (outN D V b).card)
    (degC : ∀ c ∈ C, r ≤ (outN D V c).card)
    (headsA : ∀ a ∈ A, outN D V a ⊆ A ∪ B) (headsB : ∀ b ∈ B, outN D V b ⊆ A ∪ B ∪ C)
    (headsC : ∀ c ∈ C, outN D V c ⊆ A ∪ B ∪ C ∪ W)
    (parC : ∀ c ∈ C, ∃ p ∈ B, D p c = true) : False :=
  uww_false ⟨free, av, bv, cv, ca, cb, cc, cw, hq, degA, degB, degC, headsA, headsB, headsC, parC⟩
    four

#print axioms uww_layers_false
end LeanCH.BR.UnitWideWide

-- Extracted from R10 DoubleWideFlat.lean at SHA-256 f4076e6da8adde9c2d6cbed38264ebc93affb83b030282ee405200fcbb9fdf5a.
/-!
# A doubly wide layer, one flat layer, a dip, at `q ≥ r + 2`

Layers `A` (width `r`), `B` (width `r + 2`), `C` (width `r`), `W` (width `≤ r - 1`), with
`A`, `B`, `C` pairwise disjoint, `r + 2 ≤ q`, `7 ≤ r`: rows of `A`, `B`, `C` have out-degree
`≥ r`, heads of `A` lie in `A ∪ B`, of `B` in `A ∪ B ∪ C`, of `C` in `A ∪ B ∪ C ∪ W`.
Impossible (`dwf_false`). Total excess `2 = q - r`.

Proof: a sink `γ` of `C` (it exists, `|C| ≤ q`) has a head in `A ∪ B` because `|W| < r`. Move
`γ` up one layer: `X = A`, `Y = B ∪ {γ}` (width `r + 3`), `Z = C \ {γ}` (width `r - 1`), `W`.
This is the shape of `TripleWide` (`r`, `r + 3`, `r - 1`, `≤ r - 1`) except that the moved row
`γ` may head `W`; it does have a head in `X ∪ Y`, and no row of `X` heads it (`Wide3E`). Both
halves of the `TripleWide` proof go through with one exceptional row:
* `Y` acyclic (`acyclic3e_false`): only "every row of `F = X ∪ Y` has a head in `F`" is used.
* `Y` carries a `(q+1)`-cycle (`cycle3e_false`): `γ` is never used as a row heading all of `Z`;
  the one place where a head of a `Z` row may be `γ`, the walk `z → γ → γ⁺ → z` through the
  next row `γ⁺` of the cycle closes it.

No parent hypotheses are needed. Generic in `q`, `r`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.DoubleWideFlat
open Finset BRq2 BRq3 SinkReturnAncestors SinkDepthReturn WideLayerReturn TightWideBanks
  Wide2Cycle Wide2Ring

/-- Layers of widths `r`, `r + 3`, `≤ r - 1`, `≤ r - 1` at cutoff `q ≥ r + 2`, with one
exceptional row `c ∈ Y` that may head anything but has a head in `X ∪ Y`, and is not headed
from `X`. -/
structure Wide3E (D : CH.Digraph) (V X Y Z W : Finset ℕ) (q r c : ℕ) : Prop where
  free : QFree D V q
  xv : X ⊆ V
  yv : Y ⊆ V
  zv : Z ⊆ V
  cx : X.card = r
  cy : Y.card = r + 3
  cz : Z.card + 1 ≤ r
  cw : W.card + 1 ≤ r
  hq : r + 2 ≤ q
  degX : ∀ x ∈ X, r ≤ (outN D V x).card
  degY : ∀ y ∈ Y, r ≤ (outN D V y).card
  degZ : ∀ z ∈ Z, r ≤ (outN D V z).card
  headsX : ∀ x ∈ X, outN D V x ⊆ X ∪ Y
  headsY : ∀ y ∈ Y, y ≠ c → outN D V y ⊆ X ∪ Y ∪ Z
  headsZ : ∀ z ∈ Z, outN D V z ⊆ X ∪ Y ∪ Z ∪ W
  cm : c ∈ Y
  retc : ∃ u ∈ X ∪ Y, D c u = true
  xc : ∀ x ∈ X, D x c ≠ true

theorem cycle3e_false {D : CH.Digraph} {V X Y Z W : Finset ℕ} {q r c : ℕ}
    (w : Wide3E D V X Y Z W q r c) (five : 5 ≤ r) (cyc : ¬ QFree D Y (r + 3)) : False := by
  classical
  have hq' := w.hq
  have fY : QFree D Y q := w.free.mono_set w.yv
  have fx := w.free.mono_set w.xv
  have sx : X.card ≤ q := by have := w.cx; omega
  simp only [QFree, not_forall, not_not] at cyc
  obtain ⟨a, ℓ, h1, hl, walk⟩ := cyc
  have hq : q = r + 2 := by
    by_contra ne
    exact fY a ℓ h1 (by omega) walk
  have cY : Y.card = q + 1 := by have := w.cy; omega
  have ℓe : ℓ = q + 1 := by
    by_contra ne
    exact fY a ℓ h1 (by omega) walk
  subst ℓe
  -- every row of `Y` has at most one head in `Y`
  have oneY (y) (ym : y ∈ Y) : (outN D Y y).card ≤ 1 := by
    obtain ⟨f, fm, fw, finj⟩ := back_labels fY (cycle_at fY cY walk ym)
    have := avoid_card cY fm finj (s := 2) (by omega) (fun t t2 tn arc =>
      w.free y (q + 1 - t + 1) (by omega) (by omega)
        (Walk.step (w.yv (fm t tn)) arc ((fw t tn).mono w.yv)))
    omega
  -- `Y` does not return into `X`
  have noRet (y) (ym : y ∈ Y) (x) (xm : x ∈ X) (yx : D y x = true) : False := by
    obtain ⟨f, fm, fw, finj⟩ := back_labels fY (cycle_at fY cY walk ym)
    have deep : Deep D X (r - 2) x := by
      intro s sm ks k wk
      by_contra! short
      have sub : outN D V s ⊆ outN D Y s := by
        intro z hz
        rcases mem_union.mp (w.headsX s sm hz) with zx | zy
        · exact (ks z zx (mem_outN.mp hz).2).elim
        · exact mem_outN.mpr ⟨zy, (mem_outN.mp hz).2⟩
      have deg := (w.degX s sm).trans (card_le_card sub)
      have := avoid_card cY fm finj (s := k + 3) (by omega) (fun t t1 tn arc =>
        w.free x (k + (q + 1 - t + 1) + 1) (by omega) (by omega)
          (((wk.mono w.xv).append (Walk.step (w.yv (fm t tn)) arc ((fw t tn).mono w.yv))).snoc
            (w.xv xm) yx))
      omega
    have inner := deep_heads fx sx xm deep
    have av := avoid_card cY fm finj (s := 3) (v := x) (by omega) (fun t t1 tn arc =>
      w.free x (q + 1 - t + 1 + 1) (by omega) (by omega)
        ((Walk.step (w.yv (fm t tn)) arc ((fw t tn).mono w.yv)).snoc (w.xv xm) yx))
    have split : outN D V x ⊆ outN D X x ∪ outN D Y x := by
      intro z hz
      have arc := (mem_outN.mp hz).2
      rcases mem_union.mp (w.headsX x xm hz) with zx | zy
      · exact mem_union_left _ (mem_outN.mpr ⟨zx, arc⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨zy, arc⟩)
    have := (card_le_card split).trans (card_union_le _ _)
    have := w.degX x xm
    have := w.cx
    omega
  -- so every row of `Y` heads all of `Z`
  have fullY (y) (ym : y ∈ Y) (yc : y ≠ c) : Z ⊆ outN D V y := by
    have split : outN D V y ⊆ outN D Y y ∪ outN D Z y := by
      intro z hz
      have arc := (mem_outN.mp hz).2
      rcases mem_union.mp (w.headsY y ym yc hz) with zxy | zz
      · rcases mem_union.mp zxy with zx | zy
        · exact (noRet y ym z zx arc).elim
        · exact mem_union_left _ (mem_outN.mpr ⟨zy, arc⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨zz, arc⟩)
    have := (card_le_card split).trans (card_union_le _ _)
    have := w.degY y ym
    have := oneY y ym
    have := w.cz
    have eq := eq_of_subset_of_card_le (outN_subset (D := D) (W := Z) (y := y)) (by omega)
    intro z zm
    have zo : z ∈ outN D Z y := by rw [eq]; exact zm
    exact mem_outN.mpr ⟨w.zv zm, (mem_outN.mp zo).2⟩
  -- rows of `Z` head only `Z ∪ W`
  have heads (z) (zm : z ∈ Z) : outN D V z ⊆ Z ∪ W ∪ ∅ := by
    intro h hh
    have arc := (mem_outN.mp hh).2
    rcases mem_union.mp (w.headsZ z zm hh) with hxyz | hw
    · rcases mem_union.mp hxyz with hxy | hz
      · rcases mem_union.mp hxy with hx | hy
        · exfalso
          have deep : Deep D X (r - 1) h := by
            intro s sm ks k wk
            by_contra! short
            obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (outN D V s).card by have := w.degX s sm; omega)
            have ym : y ∈ Y := by
              rcases mem_union.mp (w.headsX s sm hy) with yx | yy
              · exact (ks y yx (mem_outN.mp hy).2).elim
              · exact yy
            have yc : y ≠ c := fun e => w.xc s sm (e ▸ (mem_outN.mp hy).2)
            exact w.free h (k + 1 + 1 + 1) (by omega) (by omega)
              ((((wk.mono w.xv).snoc (w.yv ym) (mem_outN.mp hy).2).snoc (w.zv zm)
                (mem_outN.mp (fullY y ym yc zm)).2).snoc (w.xv hx) arc)
          have inner := deep_heads fx sx hx deep
          obtain ⟨y, hy, ym⟩ : ∃ y ∈ outN D V h, y ∈ Y := by
            by_contra! none
            have sub : outN D V h ⊆ outN D X h := by
              intro u hu
              rcases mem_union.mp (w.headsX h hx hu) with ux | uy
              · exact mem_outN.mpr ⟨ux, (mem_outN.mp hu).2⟩
              · exact (none u hu uy).elim
            have := card_le_card sub
            have := w.degX h hx
            have := w.cx
            omega
          have yc : y ≠ c := fun e => w.xc h hx (e ▸ (mem_outN.mp hy).2)
          exact w.free h 3 (by omega) (by omega) (.step (w.yv ym) (mem_outN.mp hy).2
            (.step (w.zv zm) (mem_outN.mp (fullY y ym yc zm)).2 (.step (w.xv hx) arc (.refl h))))
        · exfalso
          by_cases hc : h = c
          · -- the exceptional row closes through its head on the cycle
            obtain ⟨h', h'm, ch'⟩ : ∃ h' ∈ Y, D h h' = true := by
              have wc := cycle_at fY cY walk hy
              cases wc with
              | step bm ab _ => exact ⟨_, bm, ab⟩
            have h'c : h' ≠ c := by
              intro e
              rw [e, ← hc] at ch'
              exact loopfree w.free (by omega) (w.yv hy) ch'
            exact w.free z 3 (by omega) (by omega) (.step (w.yv hy) arc
              (.step (w.yv h'm) ch' (.step (w.zv zm) (mem_outN.mp (fullY h' h'm h'c zm)).2
                (.refl z))))
          · exact w.free z 2 (by omega) (by omega) (.step (w.yv hy) arc
              (.step (w.zv zm) (mem_outN.mp (fullY h hy hc zm)).2 (.refl z)))
      · exact mem_union_left _ (mem_union_left _ hz)
    · exact mem_union_left _ (mem_union_right _ hw)
  have := w.cz
  obtain ⟨y₀, y₀m, y₀c⟩ := exists_mem_ne (show 1 < Y.card by have := w.cy; omega) c
  have zbig : r ≤ Z.card + 1 := by
    have := card_le_card (fullY y₀ y₀m y₀c)
    have split : outN D V y₀ ⊆ outN D Y y₀ ∪ Z := by
      intro z hz
      have arc := (mem_outN.mp hz).2
      rcases mem_union.mp (w.headsY y₀ y₀m y₀c hz) with zxy | zz
      · rcases mem_union.mp zxy with zx | zy
        · exact (noRet y₀ y₀m z zx arc).elim
        · exact mem_union_left _ (mem_outN.mpr ⟨zy, arc⟩)
      · exact mem_union_right _ zz
    have := (card_le_card split).trans (card_union_le _ _)
    have := w.degY y₀ y₀m
    have := oneY y₀ y₀m
    omega
  exact exit_false w.free w.zv (empty_subset _) (by omega) (by omega) (by omega) w.cw w.degZ
    (by simp) (by simp) heads


/-- **Case 2: `Y` acyclic.** -/
theorem acyclic3e_false {D : CH.Digraph} {V X Y Z W : Finset ℕ} {q r c : ℕ}
    (w : Wide3E D V X Y Z W q r c) (seven : 7 ≤ r) (acyc : QFree D Y (r + 3)) : False := by
  classical
  have hq := w.hq
  have cx := w.cx
  have cz := w.cz
  obtain ⟨F, hF⟩ : ∃ F, F = X ∪ Y := ⟨_, rfl⟩
  have fv : F ⊆ V := by rw [hF]; exact union_subset w.xv w.yv
  have xF : X ⊆ F := by rw [hF]; exact subset_union_left
  have cF : F.card ≤ 2 * r + 3 := by rw [hF]; have := card_union_le X Y; have := w.cy; omega
  have headsXF (x) (xm : x ∈ X) : outN D V x ⊆ F := by rw [hF]; exact w.headsX x xm
  have rowF (v) (vm : v ∈ F) : ∃ u ∈ F, D v u = true := by
    have vm' := vm
    rw [hF] at vm'
    rcases mem_union.mp vm' with vx | vy
    · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (outN D V v).card by have := w.degX v vx; omega)
      exact ⟨u, headsXF v vx hu, (mem_outN.mp hu).2⟩
    · by_cases vc : v = c
      · obtain ⟨u, um, arc⟩ := w.retc
        exact ⟨u, by rw [hF]; exact um, vc ▸ arc⟩
      by_contra! none
      have sub : outN D V v ⊆ Z := by
        intro u hu
        have arc := (mem_outN.mp hu).2
        rcases mem_union.mp (w.headsY v vy vc hu) with uxy | uz
        · exact (none u (by rw [hF]; exact uxy) arc).elim
        · exact uz
      have := card_le_card sub
      have := w.degY v vy
      omega
  have Xne : X.Nonempty := card_pos.mp (by omega)
  -- `F` carries a closed walk, hence a shortest cycle `C`
  obtain ⟨a₀, ℓ, h1, -, cyc⟩ : ∃ a ℓ, 1 ≤ ℓ ∧ ℓ ≤ F.card ∧ Walk D F a a ℓ := by
    by_contra! none
    obtain ⟨σ, σm, stop⟩ := exists_sink (fun a ℓ h1 hl walk => none a ℓ h1 hl walk)
      (Xne.mono xF) le_rfl
    obtain ⟨u, um, arc⟩ := rowF σ σm
    exact stop u um arc
  obtain ⟨C, R⟩ := exists_ring h1 cyc
  obtain ⟨c₀, c₀m⟩ := card_pos.mp (show 0 < C.card by have := R.pos; omega)
  have long : r + 3 ≤ C.card := by
    obtain ⟨g, g0, ge, gL, -⟩ := R.rot c₀ c₀m
    have wk := Ring.walk (R := R) ge (Nat.zero_le C.card) le_rfl
    rw [g0, gL, Nat.sub_zero] at wk
    by_contra! sh
    exact w.free c₀ C.card R.pos (by omega) (wk.mono fv)
  have three : 3 ≤ C.card := by omega
  -- `C` meets `X`
  obtain ⟨c₁, c₁C, c₁X⟩ : ∃ c ∈ C, c ∈ X := by
    by_contra! none
    have cY : C ⊆ Y := fun c cm => by
      have := R.sub cm
      rw [hF] at this
      rcases mem_union.mp this with h | h
      · exact (none c cm h).elim
      · exact h
    obtain ⟨g, g0, ge, gL, -⟩ := R.rot c₀ c₀m
    have wk := walk_between ge (Nat.zero_le C.card) le_rfl
    rw [g0, gL, Nat.sub_zero] at wk
    have := card_le_card cY
    have := w.cy
    exact acyc c₀ C.card R.pos (by omega) (wk.mono cY)
  obtain ⟨A, hA⟩ : ∃ A, A = F \ C := ⟨_, rfl⟩
  have cA : A.card + C.card = F.card := by
    rw [hA, card_sdiff_of_subset R.sub]; have := card_le_card R.sub; omega
  have aF : A ⊆ F := by rw [hA]; exact sdiff_subset
  have av : A ⊆ V := aF.trans fv
  have FCA (u) (um : u ∈ F) : u ∈ C ∨ u ∈ A := by
    by_cases h : u ∈ C
    · exact Or.inl h
    · right; rw [hA]; exact mem_sdiff.mpr ⟨um, h⟩
  have XCA (a) (ha : a ∈ X \ C) : a ∈ A := by
    obtain ⟨ax, ac⟩ := mem_sdiff.mp ha
    rw [hA]; exact mem_sdiff.mpr ⟨xF ax, ac⟩
  -- a full `C` row has `r - 1` heads in `A`
  have fullC (c) (cm : c ∈ C) (cX : c ∈ X) : r ≤ 1 + (outN D A c).card := by
    have split : outN D V c ⊆ outN D C c ∪ outN D A c := by
      intro u hu
      have arc := (mem_outN.mp hu).2
      rcases FCA u (headsXF c cX hu) with uc | ua
      · exact mem_union_left _ (mem_outN.mpr ⟨uc, arc⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨ua, arc⟩)
    have := (card_le_card split).trans (card_union_le _ _)
    have := ring_heads R (by omega) cm
    have := w.degX c cX
    omega
  have shortL : C.card ≤ r + 4 := by
    have := fullC c₁ c₁C c₁X
    have := card_le_card (outN_subset (D := D) (W := A) (y := c₁))
    omega
  have Asize : A.card ≤ r := by omega
  have Abig : r - 1 ≤ A.card := by
    have := fullC c₁ c₁C c₁X
    have := card_le_card (outN_subset (D := D) (W := A) (y := c₁))
    omega
  have fA : QFree D A q := w.free.mono_set av
  have sA : A.card ≤ q := by omega
  have Ane : A.Nonempty := card_pos.mp (by omega)
  -- an `A`-sink has a head on `C`
  have sinkC (σ) (σm : σ ∈ A) (kσ : Sink D A σ) : ∃ c ∈ C, D σ c = true := by
    obtain ⟨u, um, arc⟩ := rowF σ (aF σm)
    rcases FCA u um with uc | ua
    · exact ⟨u, uc, arc⟩
    · exact (kσ u ua arc).elim
  -- a sink of rows of `X \ C` all headed by one `C` row
  have sinkB (S : Finset ℕ) (Ssub : S ⊆ X \ C) (Sne : S.Nonempty) (c) (cm : c ∈ C)
      (cS : ∀ a ∈ S, D c a = true) : r + S.card ≤ 2 + A.card := by
    have SX : S ⊆ X := Ssub.trans sdiff_subset
    have SA : S ⊆ A := fun s hs => XCA s (Ssub hs)
    obtain ⟨σ, σm, stop⟩ := exists_sink (w.free.mono_set (SX.trans w.xv)) Sne
      (by have := card_le_card SX; omega)
    have sub : outN D V σ ⊆ outN D C σ ∪ outN D (A \ S) σ := by
      intro u hu
      have arc := (mem_outN.mp hu).2
      rcases FCA u (headsXF σ (SX σm) hu) with uc | ua
      · exact mem_union_left _ (mem_outN.mpr ⟨uc, arc⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨ua, fun us => stop u us arc⟩, arc⟩)
    have h₁ := (card_le_card sub).trans (card_union_le _ _)
    have h₂ := ring_children R three cm (aF (SA σm)) (cS σ σm)
    have h₃ := card_le_card (outN_subset (D := D) (W := A \ S) (y := σ))
    rw [card_sdiff_of_subset SA] at h₃
    have := w.degX σ (SX σm)
    have := card_le_card SA
    omega
  have XC : (X \ C).card + (X ∩ C).card = r := by rw [card_sdiff_add_card_inter]; exact cx
  have m1 : 1 ≤ (X ∩ C).card := card_pos.mpr ⟨c₁, mem_inter.mpr ⟨c₁X, c₁C⟩⟩
  rcases (show C.card = r + 4 ∨ C.card = r + 3 by omega) with L3 | L2
  · -- `|C| = r + 3`: full `C` rows head all of `A`
    have allA (c) (cm : c ∈ C) (cX : c ∈ X) (a) (am : a ∈ A) : D c a = true := by
      have eq := eq_of_subset_of_card_le (outN_subset (D := D) (W := A) (y := c))
        (by have := fullC c cm cX; omega)
      have : a ∈ outN D A c := by rw [eq]; exact am
      exact (mem_outN.mp this).2
    by_cases m3 : 3 ≤ (X ∩ C).card
    · obtain ⟨σ, σm, stop⟩ := exists_sink fA Ane sA
      obtain ⟨c', c'm, arc⟩ := sinkC σ σm (fun z zm => stop z zm)
      have par := ring_parents R c'm (aF σm) arc
      have sub : X ∩ C ⊆ C.filter (fun c => D c σ = true) := fun c hc =>
        mem_filter.mpr ⟨(mem_inter.mp hc).2, allA c (mem_inter.mp hc).2 (mem_inter.mp hc).1 σ σm⟩
      have := card_le_card sub
      omega
    · have ne : (X \ C).Nonempty := card_pos.mp (by omega)
      have := sinkB (X \ C) subset_rfl ne c₁ c₁C (fun a ha => allA c₁ c₁C c₁X a (XCA a ha))
      omega
  -- `|C| = r + 2`: full `C` rows omit at most one row of `A`
  have omit1 (c) (cm : c ∈ C) (cX : c ∈ X) : (A \ outN D V c).card ≤ 1 := by
    have sub : A \ outN D V c ⊆ A \ outN D A c := by
      intro a ha
      obtain ⟨am, an⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨am, fun h => an (mem_outN.mpr ⟨av am, (mem_outN.mp h).2⟩)⟩
    have := card_le_card sub
    rw [card_sdiff_of_subset outN_subset] at this
    have := fullC c cm cX
    omega
  by_cases m2 : (X ∩ C).card ≤ 2
  · -- few full `C` rows (`6 ≤ r`)
    let S := (X \ C).filter (fun a => D c₁ a = true)
    have Ssub : S ⊆ X \ C := filter_subset _ _
    have rest : (X \ C) \ S ⊆ A \ outN D V c₁ := by
      intro a ha
      obtain ⟨am, aS⟩ := mem_sdiff.mp ha
      refine mem_sdiff.mpr ⟨XCA a am, fun h => aS (mem_filter.mpr ⟨am, (mem_outN.mp h).2⟩)⟩
    have h₁ := card_le_card rest
    rw [card_sdiff_of_subset Ssub] at h₁
    have h₂ := omit1 c₁ c₁C c₁X
    have ne : S.Nonempty := card_pos.mp (by omega)
    have := sinkB S Ssub ne c₁ c₁C (fun a ha => (mem_filter.mp ha).2)
    omega
  -- omitters
  let O : ℕ → Finset ℕ := fun a => (X ∩ C).filter (fun c => D c a ≠ true)
  have Odisj (a) (am : a ∈ A) (a') (a'm : a' ∈ A) (ne : a ≠ a') : Disjoint (O a) (O a') := by
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨cm', ca⟩ := mem_filter.mp hc
    obtain ⟨_, ca'⟩ := mem_filter.mp hc'
    have cmX := mem_inter.mp cm'
    exact ne (card_le_one.mp (omit1 c cmX.2 cmX.1) a
      (mem_sdiff.mpr ⟨am, fun h => ca (mem_outN.mp h).2⟩) a'
      (mem_sdiff.mpr ⟨a'm, fun h => ca' (mem_outN.mp h).2⟩))
  have Obig (a) (aF' : a ∈ F) (c') (c'm : c' ∈ C) (ac : D a c' = true) :
      (X ∩ C).card ≤ 2 + (O a).card := by
    have par := ring_parents R c'm aF' ac
    have sub : X ∩ C ⊆ C.filter (fun c => D c a = true) ∪ O a := by
      intro c hc
      by_cases h : D c a = true
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_inter.mp hc).2, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hc, h⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  let Hd := A.filter (fun a => ∃ c ∈ C, D a c = true)
  have count : Hd.card * ((X ∩ C).card - 2) ≤ (X ∩ C).card := by
    have bu : (Hd.biUnion O).card = ∑ a ∈ Hd, (O a).card :=
      card_biUnion (fun a ha a' ha' ne => Odisj a (mem_filter.mp ha).1 a' (mem_filter.mp ha').1 ne)
    have sub : Hd.biUnion O ⊆ X ∩ C := biUnion_subset.mpr (fun a _ => filter_subset _ _)
    have lower : Hd.card • ((X ∩ C).card - 2) ≤ ∑ a ∈ Hd, (O a).card :=
      card_nsmul_le_sum Hd (fun a => (O a).card) ((X ∩ C).card - 2) (fun a ha => by
        obtain ⟨am, c', c'm, ac⟩ := mem_filter.mp ha
        have := Obig a (aF am) c' c'm ac
        omega)
    rw [smul_eq_mul] at lower
    have := card_le_card sub
    omega
  -- rows of `X \ C` have a head on `C`
  have fullHd : X \ C ⊆ Hd := by
    intro a ha
    have am := XCA a ha
    refine mem_filter.mpr ⟨am, ?_⟩
    by_contra! none
    have sub : outN D V a ⊆ A.erase a := by
      intro u hu
      have arc := (mem_outN.mp hu).2
      rcases FCA u (headsXF a (mem_sdiff.mp ha).1 hu) with uc | ua
      · exact (none u uc arc).elim
      · exact mem_erase.mpr ⟨fun e => loopfree w.free (by omega) (av am) (e ▸ arc), ua⟩
    have := card_le_card sub
    rw [card_erase_of_mem am] at this
    have := w.degX a (mem_sdiff.mp ha).1
    omega
  have hd := card_le_card fullHd
  by_cases mid : (X ∩ C).card ≤ r - 2
  · -- `(r - m)(m - 2) ≤ m` (`7 ≤ r`)
    have prod := (Nat.mul_le_mul_right ((X ∩ C).card - 2) hd).trans count
    obtain ⟨u, hu⟩ : ∃ u, (X \ C).card = u + 2 := ⟨(X \ C).card - 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, (X ∩ C).card - 2 = v + 1 := ⟨(X ∩ C).card - 3, by omega⟩
    have mv : (X ∩ C).card = v + 3 := by omega
    rw [hu, hv, mv] at prod
    have e : (u + 2) * (v + 1) = u * v + u + 2 * v + 2 := by ring
    rw [e] at prod
    omega
  -- `m ≥ r - 1`: a single row of `A` heads `C` (`7 ≤ r`)
  have one : Hd.card ≤ 1 := by
    by_contra! two
    have := (Nat.mul_le_mul_right ((X ∩ C).card - 2) (show 2 ≤ Hd.card by omega)).trans count
    omega
  obtain ⟨as, asm, stop⟩ := exists_sink fA Ane sA
  have kas : Sink D A as := fun z zm => stop z zm
  obtain ⟨cs, csm, ascs⟩ := sinkC as asm kas
  have asHd : as ∈ Hd := mem_filter.mpr ⟨asm, cs, csm, ascs⟩
  obtain ⟨b₀, b₀m, b₀ne⟩ := exists_mem_ne (show 1 < A.card by omega) as
  obtain ⟨s, sm, stops, k, -, walk⟩ := reach_sink_of_card fA sA b₀m
  have se : s = as := by
    obtain ⟨c, cm, sc⟩ := sinkC s sm (fun z zm => stops z zm)
    exact card_le_one.mp one s (mem_filter.mpr ⟨sm, c, cm, sc⟩) as asHd
  subst se
  obtain ⟨b, bm, bs⟩ := last_parent b₀m walk b₀ne
  have bne : b ≠ s := fun e => loopfree w.free (by omega) (av bm) (e ▸ bs)
  have big := Obig s (aF sm) cs csm ascs
  have far : ∀ c ∈ O s, ∀ t, Walk D F cs c t → r ≤ t := by
    intro c hc t wk
    obtain ⟨cm', cs'⟩ := mem_filter.mp hc
    have cmX := mem_inter.mp cm'
    have cb : D c b = true := by
      by_contra no
      exact bne (card_le_one.mp (omit1 c cmX.2 cmX.1) b
        (mem_sdiff.mpr ⟨bm, fun h => no (mem_outN.mp h).2⟩) s
        (mem_sdiff.mpr ⟨sm, fun h => cs' (mem_outN.mp h).2⟩))
    by_contra! short
    exact w.free c (t + 1 + 1 + 1) (by omega) (by omega) (.step (av bm) cb (.step (av sm) bs
      (.step (fv (R.sub csm)) ascs (wk.mono fv))))
  have := ring_far R csm (S := O s) (filter_subset _ _ |>.trans inter_subset_right) far
  omega



/-- **`Wide3` with one exceptional row.** -/
theorem wide3e_false {D : CH.Digraph} {V X Y Z W : Finset ℕ} {q r c : ℕ}
    (w : Wide3E D V X Y Z W q r c) (seven : 7 ≤ r) : False := by
  by_cases acyc : QFree D Y (r + 3)
  · exact acyclic3e_false w seven acyc
  · exact cycle3e_false w (by omega) acyc

/-- **The shape `r`, `r + 2`, `r`, `≤ r - 1` at `q ≥ r + 2`** (`7 ≤ r`). -/
theorem dwf_false {D : CH.Digraph} {V A B C W : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (bv : B ⊆ V) (cv : C ⊆ V)
    (ac : Disjoint A C) (bc : Disjoint B C)
    (ca : A.card = r) (cb : B.card = r + 2) (cc : C.card = r) (cw : W.card + 1 ≤ r)
    (seven : 7 ≤ r) (hq : r + 2 ≤ q)
    (degA : ∀ a ∈ A, r ≤ (outN D V a).card) (degB : ∀ b ∈ B, r ≤ (outN D V b).card)
    (degC : ∀ c ∈ C, r ≤ (outN D V c).card)
    (headsA : ∀ a ∈ A, outN D V a ⊆ A ∪ B) (headsB : ∀ b ∈ B, outN D V b ⊆ A ∪ B ∪ C)
    (headsC : ∀ c ∈ C, outN D V c ⊆ A ∪ B ∪ C ∪ W) : False := by
  classical
  obtain ⟨γ, γm, γstop⟩ := exists_sink (free.mono_set cv) (card_pos.mp (by omega)) (by omega)
  have γB : γ ∉ B := fun h => disjoint_left.mp bc h γm
  have γA : γ ∉ A := fun h => disjoint_left.mp ac h γm
  have ret : ∃ u ∈ A ∪ B, D γ u = true := by
    by_contra! none
    have sub : outN D V γ ⊆ W := by
      intro x xm
      have arc := (mem_outN.mp xm).2
      rcases mem_union.mp (headsC γ γm xm) with h | h
      · rcases mem_union.mp h with h | h
        · exact (none x h arc).elim
        · exact (γstop x h arc).elim
      · exact h
    have := (degC γ γm).trans (card_le_card sub)
    omega
  refine wide3e_false (X := A) (Y := insert γ B) (Z := C.erase γ) (W := W) (c := γ)
    ⟨free, av, insert_subset (cv γm) bv, (erase_subset _ _).trans cv, ca,
      by rw [card_insert_of_notMem γB, cb], by rw [card_erase_of_mem γm, cc]; omega, cw, hq, degA,
      fun y ym => by
        rcases mem_insert.mp ym with rfl | yb
        · exact degC y γm
        · exact degB y yb,
      fun z zm => degC z (mem_of_mem_erase zm),
      fun a am x xm => by
        rcases mem_union.mp (headsA a am xm) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_insert_of_mem h),
      fun y ym yc x xm => by
        have yb : y ∈ B := (mem_insert.mp ym).resolve_left yc
        rcases mem_union.mp (headsB y yb xm) with h | h
        · rcases mem_union.mp h with h | h
          · exact mem_union_left _ (mem_union_left _ h)
          · exact mem_union_left _ (mem_union_right _ (mem_insert_of_mem h))
        · by_cases e : x = γ
          · exact mem_union_left _ (mem_union_right _ (e ▸ mem_insert_self _ _))
          · exact mem_union_right _ (mem_erase.mpr ⟨e, h⟩),
      fun z zm x xm => by
        rcases mem_union.mp (headsC z (mem_of_mem_erase zm) xm) with h | h
        · rcases mem_union.mp h with h | h
          · rcases mem_union.mp h with h | h
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_insert_of_mem h)))
          · by_cases e : x = γ
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (e ▸ mem_insert_self _ _)))
            · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨e, h⟩))
        · exact mem_union_right _ h,
      mem_insert_self _ _,
      by
        obtain ⟨u, um, arc⟩ := ret
        refine ⟨u, ?_, arc⟩
        rcases mem_union.mp um with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_insert_of_mem h),
      fun a am arc => by
        rcases mem_union.mp (headsA a am (mem_outN.mpr ⟨cv γm, arc⟩)) with h | h
        · exact γA h
        · exact γB h⟩ seven

#print axioms cycle3e_false
#print axioms acyclic3e_false
#print axioms wide3e_false
#print axioms dwf_false
end LeanCH.BR.DoubleWideFlat
