import checkpoints.shen_extension.EqualLayerTransit

/-!
# H3a: the cumulative floor at the shortest diagonal survivor, no `keep` (claude, 29 Nov)

`stab_local`: `A ∪ B` q-free, `5 ≤ r ≤ q`, `|A| = r`, `|B| = q + 1`, A-heads `≥ r`, B-heads `≥ 1`
(all inside `A ∪ B`): no arc from `B` to `A`. Pieces: `local_cv` at `q + 1`, `star` (no
`(q+1)`-cycle through `A`), `ham_noback` (the Hamiltonian case `C = B`).
`nw_floor3`: BFS profile `(r, q + 1, ≤ r - 1)` (`q = r` gives the shortest diagonal survivor
`(r, r+1, r-1)`), `5 ≤ r ≤ q`, no forward-closed hypothesis: some `z ∈ L 3` has all heads in
`L 4`, so `r ≤ |L 4|`.

New parts at the end of the file (after `nw_floor`). The rest is a verbatim copy of
`claude_Diag5.lean` (no olean there), renamespaced; its header follows.
-/

/-!
# Diag5: LCV(a, 2), the two-layer law with excess two (claude, 29 Nov)

`lcv3_cyc`: `A ∪ B` q-free, `5 ≤ q`, `|A| = r ≤ q`, `|B| = q + 2`, A-heads `≥ r`, B-heads `≥ 3`,
`G[B]` without a source: impossible (shortest cycle of `G[B]`, windows with slack, double count).
`lcv3`: `5 ≤ r ≤ q`, `|A| = r`, `|B| ≤ q + 2`, A-heads `≥ r`, B-heads `≥ 3`: impossible.
`lcv3_wide`: LCV(a, 2): `|A| = r + a ≤ q`, B-heads `≥ a + 3`.

New parts at the end of the file (after `lawU_wide_top_payment`). The rest is a verbatim copy of
`claude_Diag4.lean` (no olean there), renamespaced; its header follows.
-/

/-!
# Diag4: Law U at a wide top of width at most r + 1, deep heads allowed (claude, 29 Nov)

New parts at the end of the file (after `lcv2_wide`). The rest is a verbatim copy of
`claude_Diag3.lean` (no olean there), renamespaced; its header follows.
-/

/-!
# Diag3: Law U at a wide top on the diagonal (claude, 29 Nov)

`lcv2g` / `lcv2`: no q-free digraph on `A ∪ B` with `|A| = r`, `|B| ≤ q + 1`, A-heads `≥ d`
(`r ≤ d`, `4 ≤ r` or `r + 1 ≤ d`), B-heads `≥ 2`. `lcv2_wide`: the same with `|A| = r + a ≤ q`
and B-heads `≥ a + 2`.
`lawU_wide_nodeep`: flat prefix (no `keep`), `4 ≤ r ≤ q`, `k + 1 ≤ r`, `|L k| ≤ q + 1`, BFS
predecessors, no head of `L k` in `L 0 … L (k-2)`: some `z ∈ L k` has at most one head outside
`L (k+1)` (payment form `r ≤ |L (k+1)| + 1`).
`lawU_wide_of_tsmall`: the same with "no deep heads" replaced by "every weakly closed set
(`WClosed`) has at most one element"; instance `tsmall_of_nodeep`.

The rest of the file (up to part 1) is a verbatim copy of `claude_Diag2.lean` (no olean there),
renamespaced; its header follows.
-/

/-!
# Diag2: the clean-vertex law on the diagonal with no `keep` hypothesis (claude, 29 Nov)

`cv_diag_full`: flat `L 1 … L (k-1)` (width `r`, out-degree `≥ r`, heads of `L i` in
`L 0 … L (i+1)`), BFS depth walks, `3 ≤ r ≤ q`, `2 ≤ k`, `k + 1 ≤ r`, `|L k| ≤ r`, `L (k-1)` and
`L k` disjoint, BFS predecessors on `L k`: some `z ∈ L k` has all its heads in `L (k+1)`.
No forward-closed (`keep`) hypothesis anywhere.

New parts (at the end of the file):
- `reach_up` (part 1): a reach invariant (`RInv`: a low-ranked vertex reached early, or the
  whole layer reached) through layers whose steps are forward or full fans.
- `DiagH.tail_facts` (part 2): every tail `s` of `L i` (a vertex with a head below `L i`) has
  `i ≥ 2`, `L (i-1)` tail-free, every vertex of `L (i-1)` pointing to all of `L i \ {s}`,
  `s` the only tail of `L i`, no arc from `L i` into `s`, and a head in `L (i-1)`.
  `DiagH.reach_next`: past a tailed layer, everything one layer up is reached within `r - 1`.
- `cv_diag_full` (part 3): a tail in `L (k-1)` is deleted and `local_cv` runs at `r - 1`;
  otherwise heads of `L k` below the highest tail are excluded by `reach_next`, and the
  forward-closed argument (`cv_diag_from`) runs above it.

The rest of the file is a verbatim copy of `claude_Diag.lean` (no olean there), renamespaced;
its header follows.
-/

/-!
# Diag: q = r over a forward-closed flat prefix (claude); earlier: Tsmall at slack ≥ 1

`rigid_reach`: in a flat block `L j … L (k-1)` (`j + 2 ≤ k`, `k - j + 1 ≤ r`), if `x ∈ L j` does
not reach `p ∈ L (k-1)` within `r - 1` steps, then `x` reaches every other vertex of `L (k-1)`
within `k - 1 - j` steps.
`block_sink`: a sink of `G[A \ Q]` would have fewer than `r` heads.
`tsmall`: flat prefix, `3 ≤ r < q`, `2 ≤ k ≤ r`, `|L k| ≤ r + 1`, BFS predecessors on `L k`:
every closed set of non-clean vertices of `L k` has at most one element.
`cv_slack1`: hence CV (a clean vertex in `L k`) at `q = r + 1` over a flat prefix, via `cv_s1`.

The rest of the file is a verbatim copy of `claude_PayExcess13.lean` (no olean there),
renamespaced; its header follows.
-/
/-!
# Clean vertex at low slack: the deep-tail reduction (claude)

`cv_no_deep`: flat prefix, `r < q` only (slack ≥ 1), `|L k| ≤ q`: if every non-clean vertex of
`L k` has a head in `L (k-1) ∪ L k`, then `L k` has a clean vertex. So at slack 1 a failure of CV
needs a *deep-only tail*: a vertex of `L k` whose non-forward heads all lie in `L 0 … L (k-2)`.
`deep_rigid`: every predecessor of such a tail is at distance `≥ q - 1` from the deep head.

Earlier header:

`exists_out_regular`: a `q`-free digraph with out-degree `≥ r` on `V` has a `q`-free spanning
subdigraph with out-degree exactly `r` on `V`. Hence the BFS layer `L 1 = N⁺(u)` has width `r`,
which removes the "L1 wide" family of the coverage map.

Earlier header:

`run_back_low`: flat `L 1 … L (m-1)`, any widths on the run `L m … L k`,
`r + (k - m) + 2 ≤ q`: no arc from `L i` (`m ≤ i ≤ k`) lands below `L (m-1)` (BA′ for runs).
`ch_lawU_run`: with CH on smaller vertex sets, `S = L (m-1) ∪ … ∪ L k`, any `E` with
`E + 1 ≤ r` and `|S| ≤ q (E + 1)`: `r ≤ |L (k+1)| + E`.

Earlier header:

`top2_back_low`: flat `L 1 … L (k-2)`, any width on `L (k-1)` and `L k`, `r + 3 ≤ q`: no arc
from `L k` lands in `L 0 ∪ … ∪ L (k-3)` (BA′₁(a) (ii); slack independent of `a`).
`ch_lawU_wide`: Law U at `k` for a single wide layer `L (k-1)` of any excess `a`, whenever
`2r + a + |L k| ≤ q (a + 1)`, from CH on smaller vertex sets only.

Earlier header:

`ch_lawU`: with CH assumed for every vertex set smaller than `V` (explicit hypothesis `ch`),
disjoint layers and the BA′ closure of `L (k-2) ∪ L (k-1) ∪ L k`, Law U holds at `k`
(`r ≤ |L (k+1)| + a`, `|L (k-1)| = r + a`) whenever `2r + a + |L k| ≤ q (a + 1)`.
`ch_lawU_unit`: end-to-end instance, BA′ supplied by `multi_back` (flat prefix, one unit-wide
layer `L (k-1)`).

Earlier header:

`local_lcv`: `A ∪ B` (disjoint) `q`-free, `|A| = r + a ≤ q`, `3 ≤ r`, `|B| ≤ q`, every vertex of
`A` with `≥ r` heads in `A ∪ B`, every vertex of `B` with `≥ a + 1` heads in `A ∪ B`: impossible.
(Induction on `a`, deleting a source of `G[A]`; base `local_cv`.)
`wide_below_payment`: the layered form, `r ≤ |L (k+1)| + a` when `L (k-1)` has width `r + a`.

Earlier header:

`local_cv`: a digraph on `A ∪ B` (disjoint) with no closed walk of length `1..q`, `|A| = r ≥ 3`,
`|B| ≤ q`, `3 ≤ q`, every vertex of `A` with `≥ r` heads in `A ∪ B` and every vertex of `B` with a
head in `A ∪ B` does not exist (shortest-cycle argument).
`clean_vertex`: hence a top layer `L k` of any width `≤ q` over a flat prefix has a vertex with
all heads in `L (k+1)`, and `r ≤ |L (k+1)|` (Law U on a flat prefix).

Earlier header:

`back_average`: wide top layer `|L k| = r + e` (`e ≥ 1`) over a flat prefix, `r + 2 ≤ q`: some
vertex of `L k` has at most `e - 1` arcs into `L (k-1)`.
`degree_payment`: if every vertex of `L k` has at most `d` heads inside `L k`, then
`r + 1 ≤ |L (k+1)| + d + e`. With `d = 1` (the Hamiltonian case of width `q + 1`) this is
`r - E_k ≤ |L (k+1)|`.

Earlier header:

`top_clean_close`: wide top layer of excess `e` over a flat prefix, `r + e + 1 ≤ q`. If some
`σ ∈ L (k-1)` is reached within `q - r - e` steps from every vertex of `L (k-1)` that receives an
arc from `L k`, then `L k` has a vertex with all heads in `L (k+1)`, so `r ≤ |L (k+1)|`.
`top_clean_single`: the case of a single back head.

Earlier header:

`top_tail_anc`, `top_tail_short`: at a wide top layer of excess `e` over a flat prefix, with
`r + e + 1 ≤ q`, a vertex with a back arc is reached inside its layer by at most `e` vertices
within `e` steps, and by no walk of length `e`. Earlier files (restartable FL, multi-unit law)
are copied below.


`good_from`, `flat_restart`: the FL invariant restarted at any layer (offset form).
`multi_back`, `multi_payment`: widths `r` or `r + 1`, wide layers pairwise non-adjacent and not
`L 1`, each wide layer `l` with `r + (k - l) + 2 ≤ q`: every back arc goes from a wide layer to
the layer just below it, and `r ≤ |L (k+1)|`. Earlier files are copied below
(with `Flat.size` relaxed to `≤`).

Earlier header:

`unit_back`, `unit_payment`: widths `r` on `L 1 … L k` except `|L m| = r + 1` (`1 ≤ m ≤ k < q`),
`2 ≤ r`, `r + (k - m) + 2 ≤ q`, BFS predecessors on every layer. Every back arc goes from `L m`
to `L (m-1)`, and `r ≤ |L (k+1)|`. Built on the earlier top-layer file, copied below:

`wide_last_payment`: BFS layers `L 0 = {u}, L 1, …, L k` (`2 ≤ k < q`), widths `r` on
`L 1 … L (k-1)`, `|L k| = r + 1`, out-degree `≥ r` on `L 1 … L k`, heads of `L i` in
`L 0 ∪ … ∪ L (i+1)`, every vertex of `L k` with an in-neighbour in `L (k-1)`, no closed walk of
length `1..q`, `2 ≤ r`, `r + 2 ≤ q`. Then `r ≤ |L (k+1)|` (PL_E at `E_k = 1`, wide layer on
top, with no loss).

The first part (up to `flat_payment`) is a verbatim copy of `claude_GoodSink.lean`
(no olean there), renamespaced.
-/


namespace LeanCH.BR.ClaudeLawS2
open Finset BRq2 BRq3

/-- Vertices of `X` strictly above `x` in the rank `h`. -/
def above (h : ℕ → ℕ) (X : Finset ℕ) (x : ℕ) : Finset ℕ := X.filter (fun w => h x < h w)

/-- `x` is reached from `y` by a walk of at most `s` arcs. -/
def Near (D : CH.Digraph) (V : Finset ℕ) (y s x : ℕ) : Prop := ∃ m, m ≤ s ∧ Walk D V y x m

theorem Near.mono {D : CH.Digraph} {V : Finset ℕ} {y s s' x : ℕ} (n : Near D V y s x)
    (le : s ≤ s') : Near D V y s' x := by
  obtain ⟨m, ms, w⟩ := n; exact ⟨m, ms.trans le, w⟩

theorem Near.next {D : CH.Digraph} {V : Finset ℕ} {y s x w : ℕ} (n : Near D V y s x)
    (hw : w ∈ outN D V x) : Near D V y (s+1) w := by
  obtain ⟨m, ms, wk⟩ := n
  exact ⟨m+1, by omega, wk.snoc (mem_outN.mp hw).1 (mem_outN.mp hw).2⟩

theorem above_card_lt {h : ℕ → ℕ} {X : Finset ℕ} {x : ℕ} (xm : x ∈ X) :
    (above h X x).card + 1 ≤ X.card := by
  have sub : above h X x ⊆ X.erase x := fun w wm =>
    mem_erase.mpr ⟨fun e => by subst e; simp [above] at wm, (mem_filter.mp wm).1⟩
  have := card_le_card sub
  rw [card_erase_of_mem xm] at this
  have := card_pos.mpr ⟨x, xm⟩
  omega

/-- A set `S ⊆ X` has a member with at most `|X| - |S|` vertices above it. -/
theorem exists_top (h : ℕ → ℕ) {X S : Finset ℕ} (sub : S ⊆ X) (ne : S.Nonempty) :
    ∃ x ∈ S, (above h X x).card + S.card ≤ X.card := by
  obtain ⟨x, xm, hx⟩ := exists_max_image S h ne
  refine ⟨x, xm, ?_⟩
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) sub)
  · rw [disjoint_left]
    intro w wa ws
    have := (mem_filter.mp wa).2
    have := hx w ws
    omega

/-- Among heads `H` above `x`, the top one has `|H|` fewer vertices above it. -/
theorem exists_head (h : ℕ → ℕ) {X H : Finset ℕ} {x : ℕ} (sub : H ⊆ X) (ne : H.Nonempty)
    (up : ∀ w ∈ H, h x < h w) :
    ∃ w ∈ H, (above h X w).card + H.card ≤ (above h X x).card := by
  obtain ⟨w, wm, hw⟩ := exists_max_image H h ne
  refine ⟨w, wm, ?_⟩
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro u um
    rcases mem_union.mp um with u1 | u2
    · obtain ⟨uX, lt⟩ := mem_filter.mp u1
      exact mem_filter.mpr ⟨uX, (up w wm).trans lt⟩
    · exact mem_filter.mpr ⟨sub u2, up u u2⟩
  · rw [disjoint_left]
    intro u ua uh
    have := (mem_filter.mp ua).2
    have := hw u uh
    omega

/-- The hypotheses of the flat setting. -/
structure Flat (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (h : ℕ → ℕ → ℕ)
    (r t : ℕ) (e b : ℕ → ℕ) : Prop where
  size : ∀ i, i ≤ t → (L i).card ≤ r + e i
  rank : ∀ i, i < t → ∀ x ∈ L i, ∀ w ∈ L i, D x w = true → h i x < h i w
  quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card + b v
  step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1)

/-- The invariant at layer `i` with slack `K`. -/
def Good (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (h : ℕ → ℕ → ℕ) (r y i K : ℕ) :
    Prop :=
  r ≤ K ∨ (∃ x ∈ L i, Near D V y i x ∧ (above (h i) (L i) x).card + i + 1 ≤ r + K) ∨
    (∃ x ∈ L i, Near D V y (i+1) x ∧ (above (h i) (L i) x).card ≤ K)

theorem Good.mono {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {h : ℕ → ℕ → ℕ}
    {r y i K K' : ℕ} (g : Good D V L h r y i K) (le : K ≤ K') : Good D V L h r y i K' := by
  rcases g with g | ⟨x, xm, n, c⟩ | ⟨x, xm, n, c⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨x, xm, n, by omega⟩)
  · exact Or.inr (Or.inr ⟨x, xm, n, by omega⟩)

namespace Flat

variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {h : ℕ → ℕ → ℕ} {r t : ℕ}
  {e b : ℕ → ℕ}

theorem split (F : Flat D V L h r t e b) {i x : ℕ} (hi : i < t) (xm : x ∈ L i) :
    r ≤ (outN D V x ∩ L i).card + (outN D V x ∩ L (i+1)).card + b x := by
  have sub : outN D V x ⊆ (outN D V x ∩ L i) ∪ (outN D V x ∩ L (i+1)) := by
    intro w wm
    rcases mem_union.mp (F.step i hi x xm wm) with a | a
    · exact mem_union_left _ (mem_inter.mpr ⟨wm, a⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨wm, a⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := F.quota i hi x xm
  omega

theorem in_le (F : Flat D V L h r t e b) {i x : ℕ} (hi : i < t) (xm : x ∈ L i) :
    (outN D V x ∩ L i).card ≤ (above (h i) (L i) x).card := by
  apply card_le_card
  intro w wm
  obtain ⟨wo, wl⟩ := mem_inter.mp wm
  exact mem_filter.mpr ⟨wl, F.rank i hi x xm w wl (mem_outN.mp wo).2⟩

theorem descend (F : Flat D V L h r t e b) {i x s y : ℕ} (hi : i < t) (xm : x ∈ L i)
    (near : Near D V y s x) (ne : (outN D V x ∩ L i).Nonempty) :
    ∃ x' ∈ L i, Near D V y (s+1) x' ∧
      (above (h i) (L i) x').card + (outN D V x ∩ L i).card ≤ (above (h i) (L i) x).card := by
  obtain ⟨w, wm, le⟩ := exists_head (h i) (X := L i) (x := x) inter_subset_right ne
    (fun w wm => F.rank i hi x xm w (mem_inter.mp wm).2 (mem_outN.mp (mem_inter.mp wm).1).2)
  exact ⟨w, (mem_inter.mp wm).2, near.next (mem_inter.mp wm).1, le⟩

theorem push (F : Flat D V L h r t e b) {i x s y : ℕ} (hi : i < t) (xm : x ∈ L i)
    (near : Near D V y s x) :
    r ≤ (outN D V x ∩ L i).card + b x ∨
      ∃ z ∈ L (i+1), Near D V y (s+1) z ∧
        (above (h (i+1)) (L (i+1)) z).card ≤ e (i+1) + b x + (outN D V x ∩ L i).card := by
  have sp := F.split hi xm
  by_cases ne : (outN D V x ∩ L (i+1)).Nonempty
  · right
    obtain ⟨z, zm, le⟩ := exists_top (h (i+1)) (X := L (i+1)) inter_subset_right ne
    have sz := F.size (i+1) (by omega)
    refine ⟨z, (mem_inter.mp zm).2, near.next (mem_inter.mp zm).1, ?_⟩
    omega
  · left
    rw [not_nonempty_iff_eq_empty.mp ne, card_empty] at sp
    omega

theorem iterate (F : Flat D V L h r t e b) {i x s y : ℕ} (hi : i < t) (xm : x ∈ L i)
    (near : Near D V y s x) (k : ℕ) :
    (∃ x' ∈ L i, Near D V y (s+k) x' ∧
      (outN D V x' ∩ L i).card + k ≤ (above (h i) (L i) x).card) ∨
      (∃ x' ∈ L i, Near D V y (s+k) x' ∧ (outN D V x' ∩ L i).card = 0) := by
  suffices ∃ x' ∈ L i, Near D V y (s+k) x' ∧
      ((outN D V x' ∩ L i).card = 0 ∨ (above (h i) (L i) x').card + k ≤ (above (h i) (L i) x).card) by
    obtain ⟨x', xm', n', alt⟩ := this
    rcases alt with z | lt
    · exact Or.inr ⟨x', xm', n', z⟩
    · have := F.in_le hi xm'
      exact Or.inl ⟨x', xm', n', by omega⟩
  induction k with
  | zero => exact ⟨x, xm, near, Or.inr (by omega)⟩
  | succ k ih =>
    obtain ⟨x', xm', n', alt⟩ := ih
    by_cases ne : (outN D V x' ∩ L i).Nonempty
    · have pos := card_pos.mpr ne
      rcases alt with z | lt
      · omega
      obtain ⟨x'', xm'', n'', le⟩ := F.descend hi xm' n' ne
      exact ⟨x'', xm'', n'', Or.inr (by omega)⟩
    · rw [not_nonempty_iff_eq_empty] at ne
      exact ⟨x', xm', n'.mono (by omega), Or.inl (by rw [ne, card_empty])⟩

/-- From a vertex reached within `i + 1`, with `d + b x ≤ c`, the invariant at `i + 1`. -/
theorem two (F : Flat D V L h r t e b) {i x y c : ℕ} (hi : i < t) (xm : x ∈ L i)
    (near : Near D V y (i+1) x) (hc : (outN D V x ∩ L i).card + b x ≤ c) :
    Good D V L h r y (i+1) (c + e (i+1)) := by
  rcases F.push hi xm near with g | ⟨z, zm, n, le⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr ⟨z, zm, n, by omega⟩)

theorem good_step (F : Flat D V L h r t e b) {i K y : ℕ} (hi : i < t)
    (g : Good D V L h r y i K) :
    Good D V L h r y (i+1) (K + e (i+1) + ∑ v ∈ L i, b v) := by
  classical
  have single : ∀ v ∈ L i, b v ≤ ∑ v ∈ L i, b v := fun v vm =>
    single_le_sum (fun _ _ => Nat.zero_le _) vm
  have pair : ∀ v ∈ L i, ∀ w ∈ L i, v ≠ w → b v + b w ≤ ∑ v ∈ L i, b v := by
    intro v vm w wm ne
    rw [← sum_pair ne]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro u um
    rcases mem_insert.mp um with rfl | um
    · exact vm
    · rw [mem_singleton.mp um]; exact wm
  rcases g with g | ⟨x, xm, n, c⟩ | ⟨x, xm, n, c⟩
  · exact Or.inl (by omega)
  · -- case 1: `x` reached within `i`, `μ x + i + 1 ≤ r + K`
    have dle := F.in_le hi xm
    have bx := single x xm
    by_cases da : (outN D V x ∩ L i).card = (above (h i) (L i) x).card
    · -- an in-layer sink reached within `i + 1`
      obtain ⟨x0, x0m, n0, z0⟩ : ∃ x0 ∈ L i, Near D V y (i+1) x0 ∧
          (outN D V x0 ∩ L i).card = 0 := by
        by_cases d0 : (outN D V x ∩ L i).card = 0
        · exact ⟨x, xm, n.mono (by omega), d0⟩
        · obtain ⟨x', xm', n', le⟩ := F.descend hi xm n (card_pos.mp (by omega))
          have := F.in_le hi xm'
          exact ⟨x', xm', n', by omega⟩
      have := single x0 x0m
      exact (F.two hi x0m n0 (c := b x0) (by omega)).mono (by omega)
    · rcases F.push hi xm n with g | ⟨z, zm, nz, le⟩
      · by_cases d0 : (outN D V x ∩ L i).card = 0
        · exact Or.inl (by omega)
        obtain ⟨x', xm', n', le⟩ := F.descend hi xm n (card_pos.mp (by omega))
        have ne : x ≠ x' := by rintro rfl; omega
        have := pair x xm x' xm' ne
        have := F.in_le hi xm'
        exact (F.two hi xm' n' (c := (above (h i) (L i) x').card + b x') (by omega)).mono
          (by omega)
      · refine Or.inr (Or.inl ⟨z, zm, nz, ?_⟩)
        omega
  · -- case 2: `x` reached within `i + 1`, `μ x ≤ K`
    have := F.in_le hi xm
    have := single x xm
    exact (F.two hi xm n (c := K + b x) (by omega)).mono (by omega)

theorem final (F : Flat D V L h r t e b) {u K y : ℕ} (tu : t = u + 1)
    (g : Good D V L h r y u K) (M : Finset ℕ) (Mt : M ⊆ L t)
    (far : ∀ z ∈ M, ¬ Near D V y (max (t+1) r) z) :
    M.card ≤ K + e t + ∑ v ∈ L u, b v := by
  classical
  subst tu
  have sizeT := F.size (u+1) le_rfl
  have hu : u < u + 1 := Nat.lt_succ_self u
  -- a vertex of `L u` reached within `T - 1` with at most `K` in-layer heads
  have key : r ≤ K ∨ ∃ x ∈ L u, Near D V y (max (u+1+1) r - 1) x ∧
      (outN D V x ∩ L u).card ≤ K := by
    rcases g with g | ⟨x, xm, n, c⟩ | ⟨x, xm, n, c⟩
    · exact Or.inl g
    · rcases F.iterate hu xm n (max (u+1+1) r - 1 - u) with ⟨x', xm', n', le⟩ | ⟨x', xm', n', z⟩
      · refine Or.inr ⟨x', xm', n'.mono (by omega), ?_⟩
        have : r ≤ max (u+1+1) r := le_max_right _ _
        omega
      · exact Or.inr ⟨x', xm', n'.mono (by omega), by omega⟩
    · have := F.in_le hu xm
      exact Or.inr ⟨x, xm, n.mono (by omega), by omega⟩
  rcases key with g | ⟨x, xm, n, c⟩
  · have := card_le_card Mt
    omega
  · have sp := F.split hu xm
    have bx : b x ≤ ∑ v ∈ L u, b v := single_le_sum (fun _ _ => Nat.zero_le _) xm
    have dis : Disjoint M (outN D V x ∩ L (u+1)) := by
      rw [disjoint_left]
      intro z zM zF
      exact far z zM ((n.next (mem_inter.mp zF).1).mono (by omega))
    have := card_le_card (union_subset Mt (inter_subset_right : outN D V x ∩ L (u+1) ⊆ L (u+1)))
    rw [card_union_of_disjoint dis] at this
    omega

end Flat

/-- **FL_e (rank form).** For `y ∈ L 0`, the vertices of `L t` not reached within
`max (t+1) r` steps number at most `e 0 + … + e t + Σ_{j<t} Σ_{v ∈ L j} b v`. -/
theorem flat_excess {D : CH.Digraph} {V : Finset ℕ} {r t y : ℕ} (L : ℕ → Finset ℕ)
    (h : ℕ → ℕ → ℕ) (e b : ℕ → ℕ) (t1 : 1 ≤ t)
    (size : ∀ i, i ≤ t → (L i).card = r + e i)
    (rank : ∀ i, i < t → ∀ x ∈ L i, ∀ w ∈ L i, D x w = true → h i x < h i w)
    (quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card + b v)
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (start : y ∈ L 0) (M : Finset ℕ) (Mt : M ⊆ L t)
    (far : ∀ z ∈ M, ¬ ∃ m, m ≤ max (t+1) r ∧ Walk D V y z m) :
    M.card ≤ (∑ j ∈ range (t+1), e j) + ∑ j ∈ range t, ∑ v ∈ L j, b v := by
  have F : Flat D V L h r t e b := ⟨fun i hi => (size i hi).le, rank, quota, step⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have inv : ∀ i, i ≤ u → Good D V L h r y i
      ((∑ j ∈ range (i+1), e j) + ∑ j ∈ range i, ∑ v ∈ L j, b v) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨y, start, ⟨0, le_rfl, .refl y⟩, ?_⟩)
      have := above_card_lt (h := h 0) start
      rw [size 0 (by omega)] at this
      simp
      omega
    | succ i ih =>
      intro hi
      have g := F.good_step (by omega : i < u + 1) (ih (by omega))
      refine g.mono (le_of_eq ?_)
      rw [sum_range_succ e (i+1), sum_range_succ (fun j => ∑ v ∈ L j, b v) i]
      ring
  have := F.final rfl (inv u le_rfl) M Mt far
  rw [sum_range_succ e (u+1), sum_range_succ (fun j => ∑ v ∈ L j, b v) u]
  omega

/-- **FL (rank form).** Widths `r`, out-degree `≥ r`: every `z ∈ L t` is reached from every
`y ∈ L 0` within `max (t+1) r` steps. -/
theorem flat_lemma {D : CH.Digraph} {V : Finset ℕ} {r t y : ℕ} (L : ℕ → Finset ℕ)
    (h : ℕ → ℕ → ℕ) (t1 : 1 ≤ t)
    (size : ∀ i, i ≤ t → (L i).card = r)
    (rank : ∀ i, i < t → ∀ x ∈ L i, ∀ w ∈ L i, D x w = true → h i x < h i w)
    (quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (start : y ∈ L 0) {z : ℕ} (goal : z ∈ L t) :
    ∃ m, m ≤ max (t+1) r ∧ Walk D V y z m := by
  by_contra no
  have := flat_excess L h (fun _ => 0) (fun _ => 0) t1 (fun i hi => size i hi) rank
    (fun i hi v vm => by simpa using quota i hi v vm) step start {z}
    (singleton_subset_iff.mpr goal) (fun w wm => by rw [mem_singleton.mp wm]; exact no)
  simp at this

/-- A set with no closed walk of length `1..q` inside it and at most `q` vertices has a rank
increasing along its arcs. -/
theorem exists_rank {D : CH.Digraph} {q : ℕ} : ∀ (W : Finset ℕ), QFree D W q → W.card ≤ q →
    ∃ h : ℕ → ℕ, ∀ x ∈ W, ∀ w ∈ W, D x w = true → h x < h w := by
  classical
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    intro free small
    rcases W.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨s, sm, stop⟩ := exists_sink free ne small
    obtain ⟨h', hh'⟩ := ih (W.erase s) (erase_ssubset sm) (free.mono_set (erase_subset _ _))
      ((card_le_card (erase_subset _ _)).trans small)
    refine ⟨fun x => if x = s then (W.erase s).sup h' + 1 else h' x, ?_⟩
    intro x xm w wm arc
    have xs : x ≠ s := by rintro rfl; exact stop w wm arc
    by_cases ws : w = s
    · simp only [xs, ws, ite_true, ite_false]
      have := le_sup (f := h') (mem_erase.mpr ⟨xs, xm⟩)
      omega
    · simp only [xs, ws, ite_false]
      exact hh' x (mem_erase.mpr ⟨xs, xm⟩) w (mem_erase.mpr ⟨ws, wm⟩) arc

/-- **FL_e** with acyclicity from `QFree D V q` and `|L i| ≤ q` for `i < t`. -/
theorem flat_excess_free {D : CH.Digraph} {V : Finset ℕ} {q r t y : ℕ} (L : ℕ → Finset ℕ)
    (e b : ℕ → ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (t1 : 1 ≤ t)
    (small : ∀ i, i < t → (L i).card ≤ q)
    (size : ∀ i, i ≤ t → (L i).card = r + e i)
    (quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card + b v)
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (start : y ∈ L 0) (M : Finset ℕ) (Mt : M ⊆ L t)
    (far : ∀ z ∈ M, ¬ ∃ m, m ≤ max (t+1) r ∧ Walk D V y z m) :
    M.card ≤ (∑ j ∈ range (t+1), e j) + ∑ j ∈ range t, ∑ v ∈ L j, b v := by
  classical
  have ranks : ∀ i, ∃ h : ℕ → ℕ, i < t → ∀ x ∈ L i, ∀ w ∈ L i, D x w = true → h x < h w := by
    intro i
    by_cases hi : i < t
    · obtain ⟨h, hh⟩ := exists_rank (L i) (free.mono_set (sub i)) (small i hi)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hi' => absurd hi' hi⟩
  choose h hh using ranks
  exact flat_excess L h e b t1 size (fun i hi => hh i hi) quota step start M Mt far

/-- **FL** with acyclicity from `QFree D V q` and `r ≤ q`. -/
theorem flat_lemma_free {D : CH.Digraph} {V : Finset ℕ} {q r t y : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (t1 : 1 ≤ t) (hq : r ≤ q)
    (size : ∀ i, i ≤ t → (L i).card = r)
    (quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (start : y ∈ L 0) {z : ℕ} (goal : z ∈ L t) :
    ∃ m, m ≤ max (t+1) r ∧ Walk D V y z m := by
  by_contra no
  have := flat_excess_free L (fun _ => 0) (fun _ => 0) free sub t1
    (fun i hi => by rw [size i (by omega)]; exact hq) (fun i hi => size i hi)
    (fun i hi v vm => by simpa using quota i hi v vm) step start {z}
    (singleton_subset_iff.mpr goal) (fun w wm => by rw [mem_singleton.mp wm]; exact no)
  simp at this

theorem walk_zero {D : CH.Digraph} {V : Finset ℕ} {a b : ℕ} (w : Walk D V a b 0) : a = b := by
  cases w; rfl

/-- FL between two layers `j < i` of a flat run whose arcs on `L j … L (i-1)` stay in
`L l ∪ L (l+1)`: distance at most `q - 1`. -/
theorem reach_of_keep {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) (kq : k < q)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    {i j : ℕ} (hj : 1 ≤ j) (ji : j < i) (ik : i ≤ k)
    (keep : ∀ l, j ≤ l → l < i → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l+1))
    {y z : ℕ} (hy : y ∈ L j) (hz : z ∈ L i) : ∃ m, m ≤ q - 1 ∧ Walk D V y z m := by
  obtain ⟨m, hm, w⟩ := flat_lemma_free (q := q) (r := r) (t := i - j) (y := y)
    (fun l => L (j + l)) free (fun l => sub _) (by omega) rq.le
    (fun l hl => size (j + l) (by omega) (by omega))
    (fun l hl v vm => quota (j + l) (by omega) (by omega) v vm)
    (fun l hl v vm => by
      have := keep (j + l) (by omega) (by omega) v vm
      simpa [Nat.add_assoc] using this)
    (by simpa using hy) (z := z) (by rw [show j + (i - j) = i by omega]; exact hz)
  exact ⟨m, by have := max_le_iff.mpr (⟨by omega, by omega⟩ : i - j + 1 ≤ q - 1 ∧ r ≤ q - 1); omega, w⟩

/-- **FlatNoBack.** On a flat BFS prefix of height `k < q` (with `r < q`), arcs out of
`L i`, `1 ≤ i < k`, stay in `L i ∪ L (i+1)`. -/
theorem flat_noBack {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi ik v vm x xm
    obtain ⟨j, ji, xj⟩ := step i hi ik v vm x xm
    have arc := (mem_outN.mp xm).2
    have xV := sub j xj
    by_cases big : i ≤ j
    · rcases (show j = i ∨ j = i + 1 by omega) with rfl | rfl
      · exact mem_union_left _ xj
      · exact mem_union_right _ xj
    exfalso
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · have := walk_zero (depth 0 (by omega) x xj)
      subst this
      exact free u (i+1) (by omega) (by omega) ((depth i (by omega) v vm).snoc xV arc)
    · obtain ⟨m, hm, w⟩ := reach_of_keep L free sub rq kq size quota jpos (by omega : j < i)
        (by omega) (fun l jl li => ih l li (by omega) (by omega)) xj vm
      exact free x (m+1) (by omega) (by omega) (w.snoc xV arc)

/-- **GSL at `E_k = 0`.** On a flat BFS prefix of height `k < q`, every `z ∈ L k` is reached
from every `y ∈ L 0 ∪ … ∪ L (k-1)` within `q - 1` steps: `F_k(z) = ∅`. -/
theorem flat_far_empty {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    {z : ℕ} (hz : z ∈ L k) {j y : ℕ} (jk : j < k) (hy : y ∈ L j) :
    ∃ m, m ≤ q - 1 ∧ Walk D V y z m := by
  rcases Nat.eq_zero_or_pos j with rfl | jpos
  · have := walk_zero (depth 0 (by omega) y hy)
    subst this
    exact ⟨k, by omega, depth k le_rfl z hz⟩
  · exact reach_of_keep L free sub rq kq size quota jpos jk le_rfl
      (fun l jl lk => flat_noBack L free sub rq kq depth size quota step l (by omega) lk) hy hz

/-- **GSL (all three forms) at `E_k = 0`**: a sink of `G[L k]` with empty far set. -/
theorem flat_good_sink {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r < q) (k1 : 1 ≤ k) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    ∃ s ∈ L k, (∀ w ∈ L k, ¬ D s w = true) ∧
      ∀ j, j < k → ∀ y ∈ L j, ∃ m, m ≤ q - 1 ∧ Walk D V y s m := by
  obtain ⟨s, sm, stop⟩ := exists_sink (free.mono_set (sub k))
    (card_pos.mp (by rw [size k k1 le_rfl]; omega)) (by rw [size k k1 le_rfl]; omega)
  exact ⟨s, sm, stop, fun j jk y hy =>
    flat_far_empty L free sub rq kq depth size quota step sm jk hy⟩

/-- **Payment at `E_k = 0`, height `k ≤ q - 1`.** -/
theorem flat_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r < q) (k1 : 1 ≤ k) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    r ≤ (L (k+1)).card := by
  obtain ⟨s, sm, stop, near⟩ := flat_good_sink L free sub r1 rq k1 kq depth size
    (fun i a b => quota i a b.le) (fun i a b => step i a b.le)
  have inside : outN D V s ⊆ L (k+1) := by
    intro x xm
    obtain ⟨j, jk, xj⟩ := step k k1 le_rfl s sm x xm
    have arc := (mem_outN.mp xm).2
    by_cases e : j = k + 1
    · exact e ▸ xj
    exfalso
    by_cases e' : j = k
    · subst e'; exact stop x xj arc
    obtain ⟨m, hm, w⟩ := near j (by omega) x xj
    exact free x (m+1) (by omega) (by omega) (w.snoc (sub j xj) arc)
  exact (quota k k1 le_rfl s sm).trans (card_le_card inside)




/-! ## New: the wide top layer -/

/-- FL between flat layers `j < i`, exposing the bound `max (i - j + 1) r`. -/
theorem reach_max {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) {i j : ℕ} (ji : j < i)
    (size : ∀ l, j ≤ l → l ≤ i → (L l).card = r)
    (quota : ∀ l, j ≤ l → l < i → ∀ v ∈ L l, r ≤ (outN D V v).card)
    (keep : ∀ l, j ≤ l → l < i → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l+1))
    {y z : ℕ} (hy : y ∈ L j) (hz : z ∈ L i) : ∃ m, m ≤ max (i - j + 1) r ∧ Walk D V y z m := by
  obtain ⟨m, hm, w⟩ := flat_lemma_free (q := q) (r := r) (t := i - j) (y := y)
    (fun l => L (j + l)) free (fun l => sub _) (by omega) rq.le
    (fun l hl => size (j + l) (by omega) (by omega))
    (fun l hl v vm => quota (j + l) (by omega) (by omega) v vm)
    (fun l hl v vm => by
      have := keep (j + l) (by omega) (by omega) v vm
      simpa [Nat.add_assoc] using this)
    (by simpa using hy) (z := z) (by rw [show j + (i - j) = i by omega]; exact hz)
  exact ⟨m, hm, w⟩

/-- `flat_noBack` needing widths `r` only on `L 1 … L (k-1)` (the top layer may be wide). -/
theorem noBack_lt {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi ik v vm x xm
    obtain ⟨j, ji, xj⟩ := step i hi ik v vm x xm
    have arc := (mem_outN.mp xm).2
    have xV := sub j xj
    by_cases big : i ≤ j
    · rcases (show j = i ∨ j = i + 1 by omega) with rfl | rfl
      · exact mem_union_left _ xj
      · exact mem_union_right _ xj
    exfalso
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · have := walk_zero (depth 0 (by omega) x xj)
      subst this
      exact free u (i+1) (by omega) (by omega) ((depth i (by omega) v vm).snoc xV arc)
    · obtain ⟨m, hm, w⟩ := reach_max L free sub rq (by omega : j < i)
        (fun l a b => size l (by omega) (by omega)) (fun l a b => quota l (by omega) (by omega))
        (fun l jl li => ih l li (by omega) (by omega)) xj vm
      have : max (i - j + 1) r ≤ q - 1 := max_le (by omega) (by omega)
      exact free x (m+1) (by omega) (by omega) (w.snoc xV arc)

/-- **Back heads of a wide top layer.** Flat `L 1 … L (k-1)`, any width on `L k`, every vertex of
`L k` with an in-neighbour in `L (k-1)`, `r + 2 ≤ q`: an arc from `L k` never lands in
`L 0 ∪ … ∪ L (k-2)`. -/
theorem top_back_low {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r + 2 ≤ q) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∀ s ∈ L k, ∀ j, j + 2 ≤ k → ∀ x ∈ L j, ¬ D s x = true := by
  have keep := noBack_lt L free sub (by omega) kq depth size quota step
  intro s sm j jk x xj arc
  have xV := sub j xj
  rcases Nat.eq_zero_or_pos j with rfl | jpos
  · have := walk_zero (depth 0 (by omega) x xj)
    subst this
    exact free u (k+1) (by omega) (by omega) ((depth k le_rfl s sm).snoc xV arc)
  · obtain ⟨p, pm, pa⟩ := pred s sm
    obtain ⟨m, hm, w⟩ := reach_max L free sub (by omega) (i := k-1) (j := j) (by omega)
      (fun l a b => size l (by omega) (by omega)) (fun l a b => quota l (by omega) (by omega))
      (fun l a b => keep l (by omega) (by omega)) xj pm
    have : max (k - 1 - j + 1) r ≤ q - 2 := max_le (by omega) (by omega)
    exact free x (m+1+1) (by omega) (by omega) ((w.snoc (sub k sm) pa).snoc xV arc)

/-- **FL_e at the top step.** Flat `L 1 … L (k-1)`, `|L k| = r + e`: from `x ∈ L (k-1)`, at most `e`
vertices of `L k` are not reached within `max 2 r`. -/
theorem top_far_le {D : CH.Digraph} {V : Finset ℕ} {q r k u e : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) (k2 : 2 ≤ k) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + e)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    {x : ℕ} (xm : x ∈ L (k-1)) (M : Finset ℕ) (Mk : M ⊆ L k)
    (far : ∀ z ∈ M, ¬ ∃ m, m ≤ max (1+1) r ∧ Walk D V x z m) : M.card ≤ e := by
  have keep := noBack_lt L free sub rq kq depth size quota step
  have := flat_excess_free (q := q) (r := r) (t := 1) (y := x) (fun l => L (k - 1 + l))
    (fun l => if l = 0 then 0 else e) (fun _ => 0) free (fun l => sub _) le_rfl
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      show (L (k - 1 + 0)).card ≤ q
      rw [Nat.add_zero, size (k-1) (by omega) (by omega)]; omega)
    (fun i hi => by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · show (L (k - 1 + 0)).card = r + (if 0 = 0 then 0 else e)
        rw [Nat.add_zero, size (k-1) (by omega) (by omega)]; simp
      · show (L (k - 1 + 1)).card = r + (if 1 = 0 then 0 else e)
        rw [show k - 1 + 1 = k by omega, wide]; simp)
    (fun i hi v vm => by
      obtain rfl : i = 0 := by omega
      have := quota (k-1) (by omega) (by omega) v (by simpa using vm)
      omega)
    (fun i hi v vm => by
      obtain rfl : i = 0 := by omega
      have := keep (k-1) (by omega) (by omega) v (by simpa using vm)
      simpa [show k - 1 + 1 = k by omega] using this)
    (by simpa using xm) M (by show M ⊆ L (k - 1 + 1); rw [show k - 1 + 1 = k by omega]; exact Mk)
    far
  simpa [sum_range_succ] using this

/-- **Back load.** Flat `L 1 … L (k-1)`, `|L k| = r + e`, `2 ≤ r`, `r + 2 ≤ q`: for
`x ∈ L (k-1)`, the vertices of `L k` with an arc to `x`, together with their in-neighbours
inside `L k`, number at most `e`. -/
theorem top_back_load {D : CH.Digraph} {V : Finset ℕ} {q r k u e : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + e)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    {x : ℕ} (xm : x ∈ L (k-1)) :
    ((L k).filter (fun s => D s x = true ∨ ∃ s' ∈ L k, D s s' = true ∧ D s' x = true)).card ≤ e := by
  classical
  apply top_far_le L free sub (by omega) k2 kq depth size wide quota step xm _ (filter_subset _ _)
  intro z zm ⟨m, hm, w⟩
  have hmax : max (1+1) r = r := max_eq_right (by omega)
  rw [hmax] at hm
  have xV := sub (k-1) xm
  rcases (mem_filter.mp zm).2 with arc | ⟨s', s'm, a1, a2⟩
  · exact free x (m+1) (by omega) (by omega) (w.snoc xV arc)
  · exact free x (m+1+1) (by omega) (by omega) ((w.snoc (sub k s'm) a1).snoc xV a2)

/-- **Clean top sink.** Flat `L 1 … L (k-1)`, `|L k| = r + 1`: some `z ∈ L k` has all its heads
in `L (k+1)`. -/
theorem wide_last_clean {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  have step' : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j :=
    fun i a b => step i a b.le
  have low := top_back_low L free sub rq kq depth size quota step' pred
  have load : ∀ x ∈ L (k-1), ((L k).filter
      (fun s => D s x = true ∨ ∃ s' ∈ L k, D s s' = true ∧ D s' x = true)).card ≤ 1 :=
    fun x xm => top_back_load L free sub r2 rq k2 kq depth size wide quota step' xm
  -- an arc `s → x` from `L k` to `L (k-1)` and an arc `w → s` inside `L k` cannot coexist
  have noIn : ∀ s ∈ L k, ∀ x ∈ L (k-1), D s x = true → ∀ w ∈ L k, ¬ D w s = true := by
    intro s sm x xm arc w wm ws
    have ne : w ≠ s := by
      rintro rfl
      exact free w 1 le_rfl (by omega) (.step (sub k wm) ws (.refl w))
    have sub2 : ({s, w} : Finset ℕ) ⊆ (L k).filter
        (fun s => D s x = true ∨ ∃ s' ∈ L k, D s s' = true ∧ D s' x = true) := by
      intro z zm
      rcases mem_insert.mp zm with rfl | zm
      · exact mem_filter.mpr ⟨sm, Or.inl arc⟩
      · rw [mem_singleton.mp zm]; exact mem_filter.mpr ⟨wm, Or.inr ⟨s, sm, ws, arc⟩⟩
    have := (card_le_card sub2).trans (load x xm)
    rw [card_pair ne.symm] at this
    omega
  -- each `x ∈ L (k-1)` is the head of at most one arc from `L k`
  have inj : ∀ x ∈ L (k-1), ∀ s₁ ∈ L k, ∀ s₂ ∈ L k, D s₁ x = true → D s₂ x = true → s₁ = s₂ := by
    intro x xm s₁ m₁ s₂ m₂ a₁ a₂
    by_contra ne
    have sub2 : ({s₁, s₂} : Finset ℕ) ⊆ (L k).filter
        (fun s => D s x = true ∨ ∃ s' ∈ L k, D s s' = true ∧ D s' x = true) := by
      intro z zm
      rcases mem_insert.mp zm with rfl | zm
      · exact mem_filter.mpr ⟨m₁, Or.inl a₁⟩
      · rw [mem_singleton.mp zm]; exact mem_filter.mpr ⟨m₂, Or.inl a₂⟩
    have := (card_le_card sub2).trans (load x xm)
    rw [card_pair ne] at this
    omega
  -- where the heads of a vertex of `L k` can go
  have heads : ∀ z ∈ L k, ∀ x ∈ outN D V z, x ∈ L (k+1) ∨ x ∈ L k ∨ x ∈ L (k-1) := by
    intro z zm x xm
    obtain ⟨j, jk, xj⟩ := step k (by omega) le_rfl z zm x xm
    by_cases a : j = k + 1
    · exact Or.inl (a ▸ xj)
    by_cases b : j = k
    · exact Or.inr (Or.inl (b ▸ xj))
    by_cases c : j = k - 1
    · exact Or.inr (Or.inr (c ▸ xj))
    exact absurd (mem_outN.mp xm).2 (low z zm j (by omega) x xj)
  by_cases hA : ∃ a ∈ L k, ∃ b ∈ L k, D a b = true
  · -- the top-ranked vertex with an in-neighbour inside `L k` is a clean sink
    obtain ⟨h, hh⟩ := exists_rank (L k) (free.mono_set (sub k)) (by rw [wide]; omega)
    obtain ⟨a, am, b, bm, ab⟩ := hA
    obtain ⟨z, zP, zmax⟩ := exists_max_image ((L k).filter (fun z => ∃ w ∈ L k, D w z = true)) h
      ⟨b, mem_filter.mpr ⟨bm, a, am, ab⟩⟩
    obtain ⟨zm, w, wm, wz⟩ := mem_filter.mp zP
    refine ⟨z, zm, fun x xm => ?_⟩
    rcases heads z zm x xm with h1 | h2 | h3
    · exact h1
    · exfalso
      have := zmax x (mem_filter.mpr ⟨h2, z, zm, (mem_outN.mp xm).2⟩)
      have := hh z zm x h2 (mem_outN.mp xm).2
      omega
    · exact absurd wz (noIn z zm x h3 (mem_outN.mp xm).2 w wm)
  · -- no arc inside `L k`: pigeonhole against `|L (k-1)| = r < r + 1`
    by_contra hno
    push Not at hno
    have back : ∀ z ∈ L k, ∃ x ∈ L (k-1), D z x = true := by
      intro z zm
      obtain ⟨x, xm, xn⟩ := not_subset.mp (hno z zm)
      rcases heads z zm x xm with h1 | h2 | h3
      · exact absurd h1 xn
      · exact absurd ⟨z, zm, x, h2, (mem_outN.mp xm).2⟩ hA
      · exact ⟨x, h3, (mem_outN.mp xm).2⟩
    choose f fm fa using back
    have := card_le_card_of_injOn (s := (L k).attach) (t := L (k-1)) (fun z => f z.1 z.2)
      (by intro z _; exact fm z.1 z.2)
      (by
        intro z₁ _ z₂ _ e
        exact Subtype.ext (inj _ (fm z₁.1 z₁.2) _ z₁.2 _ z₂.2 (fa z₁.1 z₁.2)
          (by simp only at e; rw [e]; exact fa z₂.1 z₂.2)))
    rw [card_attach, wide, size (k-1) (by omega) (by omega)] at this
    omega

/-- **PL_E at `E_k = 1`, wide layer on top**, with no loss: `r ≤ |L (k+1)|`. -/
theorem wide_last_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    r ≤ (L (k+1)).card := by
  obtain ⟨z, zm, hz⟩ := wide_last_clean L free sub r2 rq k2 kq depth size wide
    (fun i a b => quota i a b.le) step pred
  exact (quota k (by omega) le_rfl z zm).trans (card_le_card hz)



/-! ## Unit excess: the wide layer anywhere (PayExcess2) -/

/-- Strict form of `noBack_lt`: no arc from `L i` (`1 ≤ i < k`) into any earlier layer. -/
theorem noBack_strict {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ j, j < i → ∀ x ∈ L j, ¬ D v x = true := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi ik v vm j ji x xj arc
    have xV := sub j xj
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · have := walk_zero (depth 0 (by omega) x xj)
      subst this
      exact free u (i+1) (by omega) (by omega) ((depth i (by omega) v vm).snoc xV arc)
    have keep : ∀ l, j ≤ l → l < i → ∀ w ∈ L l, outN D V w ⊆ L l ∪ L (l+1) := by
      intro l jl li w wm y ym
      obtain ⟨j', j'l, yj'⟩ := step l (by omega) (by omega) w wm y ym
      by_cases big : l ≤ j'
      · rcases (show j' = l ∨ j' = l + 1 by omega) with rfl | rfl
        · exact mem_union_left _ yj'
        · exact mem_union_right _ yj'
      · exact absurd (mem_outN.mp ym).2 (ih l li (by omega) (by omega) w wm j' (by omega) y yj')
    obtain ⟨n, hn, w⟩ := reach_max L free sub rq ji
      (fun l a b => size l (by omega) (by omega)) (fun l a b => quota l (by omega) (by omega))
      keep xj vm
    have : max (i - j + 1) r ≤ q - 1 := max_le (by omega) (by omega)
    exact free x (n+1) (by omega) (by omega) (w.snoc xV arc)

/-- Heads of a vertex of the wide top layer: `L (k+1)`, `L k` or `L (k-1)`. -/
theorem top_heads {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∀ z ∈ L k, ∀ y ∈ outN D V z, y ∈ L (k+1) ∨ y ∈ L k ∨ y ∈ L (k-1) := by
  have low := top_back_low L free sub rq kq depth size quota (fun i a b => step i a b.le) pred
  intro z zm x xm
  obtain ⟨j, jk, xj⟩ := step k (by omega) le_rfl z zm x xm
  by_cases a : j = k + 1
  · exact Or.inl (a ▸ xj)
  by_cases b : j = k
  · exact Or.inr (Or.inl (b ▸ xj))
  by_cases c : j = k - 1
  · exact Or.inr (Or.inr (c ▸ xj))
  exact absurd (mem_outN.mp xm).2 (low z zm j (by omega) x xj)

/-- A vertex of `L k` with an arc to `L (k-1)` has no in-neighbour inside `L k`. -/
theorem top_noIn {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    ∀ s ∈ L k, ∀ x ∈ L (k-1), D s x = true → ∀ w ∈ L k, ¬ D w s = true := by
  classical
  intro s sm x xm arc w wm ws
  have load := top_back_load L free sub r2 rq k2 kq depth size wide quota
    (fun i a b => step i a b.le) xm
  have ne : w ≠ s := by
    rintro rfl
    exact free w 1 le_rfl (by omega) (.step (sub k wm) ws (.refl w))
  have sub2 : ({s, w} : Finset ℕ) ⊆ (L k).filter
      (fun s => D s x = true ∨ ∃ s' ∈ L k, D s s' = true ∧ D s' x = true) := by
    intro z zm
    rcases mem_insert.mp zm with rfl | zm
    · exact mem_filter.mpr ⟨sm, Or.inl arc⟩
    · rw [mem_singleton.mp zm]; exact mem_filter.mpr ⟨wm, Or.inr ⟨s, sm, ws, arc⟩⟩
  have := (card_le_card sub2).trans load
  rw [card_pair ne.symm] at this
  omega

/-- Each `x ∈ L (k-1)` is the head of at most one arc from `L k`. -/
theorem top_inj {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    ∀ x ∈ L (k-1), ∀ s₁ ∈ L k, ∀ s₂ ∈ L k, D s₁ x = true → D s₂ x = true → s₁ = s₂ := by
  classical
  intro x xm s₁ m₁ s₂ m₂ a₁ a₂
  have load := top_back_load L free sub r2 rq k2 kq depth size wide quota
    (fun i a b => step i a b.le) xm
  by_contra ne
  have sub2 : ({s₁, s₂} : Finset ℕ) ⊆ (L k).filter
      (fun s => D s x = true ∨ ∃ s' ∈ L k, D s s' = true ∧ D s' x = true) := by
    intro z zm
    rcases mem_insert.mp zm with rfl | zm
    · exact mem_filter.mpr ⟨m₁, Or.inl a₁⟩
    · rw [mem_singleton.mp zm]; exact mem_filter.mpr ⟨m₂, Or.inl a₂⟩
  have := (card_le_card sub2).trans load
  rw [card_pair ne] at this
  omega

/-- A sink of `L k` with an in-neighbour inside `L k` is clean: all its heads lie in `L (k+1)`. -/
theorem top_clean_of_in {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∀ s ∈ L k, (∀ w ∈ L k, ¬ D s w = true) → (∃ w ∈ L k, D w s = true) →
      outN D V s ⊆ L (k+1) := by
  intro s sm ss hin y ym
  obtain ⟨w, wm, ws⟩ := hin
  rcases top_heads L free sub r2 rq k2 kq depth size wide quota step pred s sm y ym with
    h1 | h1 | h1
  · exact h1
  · exact absurd (mem_outN.mp ym).2 (ss y h1)
  · exact absurd ws (top_noIn L free sub r2 rq k2 kq depth size wide quota step s sm y h1
      (mem_outN.mp ym).2 w wm)

/-- If `G[L k]` has an arc, the top-ranked vertex with an in-neighbour in `L k` is clean. -/
theorem top_clean_of_arc {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (hA : ∃ a ∈ L k, ∃ b ∈ L k, D a b = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ ∃ w ∈ L k, D w z = true := by
  classical
  obtain ⟨h, hh⟩ := exists_rank (L k) (free.mono_set (sub k)) (by rw [wide]; omega)
  obtain ⟨a, am, b, bm, ab⟩ := hA
  obtain ⟨z, zP, zmax⟩ := exists_max_image ((L k).filter (fun z => ∃ w ∈ L k, D w z = true)) h
    ⟨b, mem_filter.mpr ⟨bm, a, am, ab⟩⟩
  obtain ⟨zm, w, wm, wz⟩ := mem_filter.mp zP
  have sink : ∀ y ∈ L k, ¬ D z y = true := by
    intro y ym arc
    have := zmax y (mem_filter.mpr ⟨ym, z, zm, arc⟩)
    have := hh z zm y ym arc
    omega
  exact ⟨z, zm, top_clean_of_in L free sub r2 rq k2 kq depth size wide quota step pred z zm sink
    ⟨w, wm, wz⟩, w, wm, wz⟩

open Classical in
/-- From `x ∈ L (k-1)`, at most one vertex of `L k` is not reached within `r` steps. -/
theorem top_far {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    {x : ℕ} (xm : x ∈ L (k-1)) :
    ((L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V x z n)).card ≤ 1 := by
  classical
  have hmax : max (1+1) r = r := max_eq_right (by omega)
  exact top_far_le L free sub (by omega) k2 kq depth size wide quota (fun i a b => step i a b.le)
    xm _ (filter_subset _ _) (fun z zm ⟨n, hn, w⟩ => (mem_filter.mp zm).2 ⟨n, hmax ▸ hn, w⟩)

open Classical in
/-- A tail in `L k` of an arc into `x ∈ L (k-1)` is far from `x`. -/
theorem top_back_far {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r + 2 ≤ q)
    {x z : ℕ} (xm : x ∈ L (k-1)) (zm : z ∈ L k) (arc : D z x = true) :
    z ∈ (L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V x z n) :=
  mem_filter.mpr ⟨zm, fun ⟨n, hn, w⟩ =>
    free x (n+1) (by omega) (by omega) (w.snoc (sub (k-1) xm) arc)⟩

/-- **Clean sink from the layer below.** Every `x ∈ L (k-1)` reaches, within `r + 1` steps, a
`c ∈ L k` all of whose heads lie in `L (k+1)`. -/
theorem top_cs_prev {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    {x : ℕ} (xm : x ∈ L (k-1)) :
    ∃ c ∈ L k, outN D V c ⊆ L (k+1) ∧ ∃ n, n ≤ r + 1 ∧ Walk D V x c n := by
  classical
  obtain ⟨c0, c0m, c0c⟩ := wide_last_clean L free sub r2 rq k2 kq depth size wide quota step pred
  have hF := top_far L free sub r2 rq k2 kq depth size wide quota step xm
  have uniq := card_le_one.mp hF
  by_cases h1 : ∃ c ∈ L k, outN D V c ⊆ L (k+1) ∧
      c ∉ (L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V x z n)
  · obtain ⟨c, cm, cc, cF⟩ := h1
    have : ∃ n, n ≤ r ∧ Walk D V x c n := by
      by_contra hn; exact cF (mem_filter.mpr ⟨cm, hn⟩)
    obtain ⟨n, hn, w⟩ := this
    exact ⟨c, cm, cc, n, by omega, w⟩
  have h1 : ∀ c ∈ L k, outN D V c ⊆ L (k+1) →
      c ∈ (L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V x z n) :=
    fun c cm cc => by by_contra cF; exact h1 ⟨c, cm, cc, cF⟩
  have c0F := h1 c0 c0m c0c
  by_cases h2 : ∃ w ∈ L k, D w c0 = true
  · obtain ⟨w, wm, wc⟩ := h2
    have ne : w ≠ c0 := by
      rintro rfl
      exact free w 1 le_rfl (by omega) (.step (sub k wm) wc (.refl w))
    have : ∃ n, n ≤ r ∧ Walk D V x w n := by
      by_contra hn; exact ne (uniq w (mem_filter.mpr ⟨wm, hn⟩) c0 c0F)
    obtain ⟨n, hn, wk⟩ := this
    exact ⟨c0, c0m, c0c, n+1, by omega, wk.snoc (sub k c0m) wc⟩
  exfalso
  push Not at h2
  have noarc : ¬ ∃ a ∈ L k, ∃ b ∈ L k, D a b = true := by
    intro hA
    obtain ⟨z, zm, zc, w, wm, wz⟩ :=
      top_clean_of_arc L free sub r2 rq k2 kq depth size wide quota step pred hA
    have := uniq z (h1 z zm zc) c0 c0F
    subst this
    exact h2 w wm wz
  have back : ∀ z ∈ (L k).erase c0, ∃ y ∈ L (k-1), D z y = true := by
    intro z zm
    obtain ⟨zne, zk⟩ := mem_erase.mp zm
    have ncl : ¬ outN D V z ⊆ L (k+1) := fun cl => zne (uniq z (h1 z zk cl) c0 c0F)
    obtain ⟨y, ym, yn⟩ := not_subset.mp ncl
    rcases top_heads L free sub r2 rq k2 kq depth size wide quota step pred z zk y ym with
      h | h | h
    · exact absurd h yn
    · exact absurd ⟨z, zk, y, h, (mem_outN.mp ym).2⟩ noarc
    · exact ⟨y, h, (mem_outN.mp ym).2⟩
  choose g gm ga using back
  have inj := top_inj L free sub r2 rq k2 kq depth size wide quota step
  have surj := surj_on_of_inj_on_of_card_le (s := (L k).erase c0) (t := L (k-1)) g gm
    (fun a₁ a₂ h₁ h₂ e => inj (g a₁ h₁) (gm a₁ h₁) a₁ (mem_erase.mp h₁).2 a₂ (mem_erase.mp h₂).2
      (ga a₁ h₁) (by rw [e]; exact ga a₂ h₂))
    (by rw [card_erase_of_mem c0m, wide, size (k-1) (by omega) (by omega)]; omega)
  obtain ⟨b, bm, hb⟩ := surj x xm
  have bF := top_back_far L free sub rq xm (mem_erase.mp bm).2 (by rw [hb]; exact ga b bm)
  exact (mem_erase.mp bm).1 (uniq b bF c0 c0F)

/-- In a ranked set, every vertex reaches a sink within `above` steps; the sink is the vertex
itself or has an in-neighbour in the set. -/
theorem descend_rank {D : CH.Digraph} {V X : Finset ℕ} (h : ℕ → ℕ) (sub : X ⊆ V)
    (hh : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) :
    ∀ n, ∀ x ∈ X, (above h X x).card ≤ n → ∃ s ∈ X, (∀ w ∈ X, ¬ D s w = true) ∧
      (s = x ∨ ∃ w ∈ X, D w s = true) ∧ ∃ m, m ≤ (above h X x).card ∧ Walk D V x s m := by
  intro n
  induction n with
  | zero =>
    intro x xm hx
    refine ⟨x, xm, fun w wm arc => ?_, Or.inl rfl, 0, Nat.zero_le _, .refl x⟩
    have : w ∈ above h X x := mem_filter.mpr ⟨wm, hh x xm w wm arc⟩
    have := card_pos.mpr ⟨w, this⟩
    omega
  | succ n ih =>
    intro x xm hx
    by_cases hs : ∀ w ∈ X, ¬ D x w = true
    · exact ⟨x, xm, hs, Or.inl rfl, 0, Nat.zero_le _, .refl x⟩
    push Not at hs
    obtain ⟨w, wm, arc⟩ := hs
    obtain ⟨w', w'm, le⟩ := exists_head h (X := X) (H := {w}) (x := x)
      (singleton_subset_iff.mpr wm) (singleton_nonempty w)
      (fun w'' hw => by rw [mem_singleton.mp hw]; exact hh x xm w wm arc)
    rw [mem_singleton.mp w'm, card_singleton] at le
    obtain ⟨s, sm, ss, sx, m, hm, wk⟩ := ih w wm (by omega)
    refine ⟨s, sm, ss, Or.inr ?_, m+1, by omega, .step (sub wm) arc wk⟩
    rcases sx with sx | hin
    · exact ⟨x, xm, sx ▸ arc⟩
    · exact hin

/-- **Clean sink from the wide layer itself.** Every `x ∈ L k` reaches, within `r + 1` steps, a
`c ∈ L k` all of whose heads lie in `L (k+1)`. -/
theorem top_cs_cur {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    {x : ℕ} (xm : x ∈ L k) :
    ∃ c ∈ L k, outN D V c ⊆ L (k+1) ∧ ∃ n, n ≤ r + 1 ∧ Walk D V x c n := by
  classical
  obtain ⟨h, hh⟩ := exists_rank (L k) (free.mono_set (sub k)) (by rw [wide]; omega)
  have bound : (above h (L k) x).card ≤ r := by
    have := above_card_lt (h := h) xm; rw [wide] at this; omega
  obtain ⟨s, sm, ss, sx, n, hn, wk⟩ := descend_rank h (sub k) hh _ x xm le_rfl
  rcases sx with sx | hin
  · rw [← sx]
    by_cases cl : outN D V s ⊆ L (k+1)
    · exact ⟨s, sm, cl, 0, by omega, .refl s⟩
    obtain ⟨y, ym, yn⟩ := not_subset.mp cl
    rcases top_heads L free sub r2 rq k2 kq depth size wide quota step pred s sm y ym with
      h1 | h1 | h1
    · exact absurd h1 yn
    · exact absurd (mem_outN.mp ym).2 (ss y h1)
    · obtain ⟨c0, c0m, c0c⟩ :=
        wide_last_clean L free sub r2 rq k2 kq depth size wide quota step pred
      have sF := top_back_far L free sub rq h1 sm (mem_outN.mp ym).2
      have hF := top_far L free sub r2 rq k2 kq depth size wide quota step h1
      have ne : c0 ≠ s := by rintro rfl; exact cl c0c
      have : ∃ n, n ≤ r ∧ Walk D V y c0 n := by
        by_contra hn; exact ne (card_le_one.mp hF c0 (mem_filter.mpr ⟨c0m, hn⟩) s sF)
      obtain ⟨n', hn', wk'⟩ := this
      exact ⟨c0, c0m, c0c, n'+1, by omega, .step (sub (k-1) h1) (mem_outN.mp ym).2 wk'⟩
  · exact ⟨s, sm, top_clean_of_in L free sub r2 rq k2 kq depth size wide quota step pred s sm ss
      hin, n, by omega, wk⟩

/-- Predecessor chain: if `x` reaches all of `L l` within `a`, it reaches all of `L (l + d)`
within `a + d`. -/
theorem unit_chain {D : CH.Digraph} {V : Finset ℕ} {k : ℕ} (L : ℕ → Finset ℕ)
    (sub : ∀ i, L i ⊆ V)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true)
    {x a l : ℕ} (hl : 1 ≤ l) (base : ∀ z ∈ L l, ∃ n, n ≤ a ∧ Walk D V x z n) :
    ∀ d, l + d ≤ k → ∀ z ∈ L (l + d), ∃ n, n ≤ a + d ∧ Walk D V x z n := by
  intro d
  induction d with
  | zero => intro _ z zm; simpa using base z zm
  | succ d ih =>
    intro hd z zm
    obtain ⟨p, pm, pz⟩ := pred (l + (d+1)) (by omega) hd z zm
    rw [show l + (d+1) - 1 = l + d by omega] at pm
    obtain ⟨n, hn, w⟩ := ih (by omega) p pm
    exact ⟨n+1, by omega, w.snoc (sub _ zm) pz⟩

/-- `m = 1`: a vertex of a wide `L 1` reaches, within `r` steps, a sink of `L 1` with all heads
in `L 2` (an arc back to `L 0 = {u}` closes a 2-cycle). -/
theorem first_clean {D : CH.Digraph} {V : Finset ℕ} {q r u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r + 2 ≤ q)
    (depth1 : ∀ x ∈ L 1, Walk D V u x 1) (depth0 : ∀ x ∈ L 0, Walk D V u x 0)
    (wide : (L 1).card = r + 1)
    (step1 : ∀ v ∈ L 1, ∀ x ∈ outN D V v, ∃ j, j ≤ 1 + 1 ∧ x ∈ L j)
    {x : ℕ} (xm : x ∈ L 1) : ∃ s ∈ L 1, outN D V s ⊆ L 2 ∧ ∃ n, n ≤ r ∧ Walk D V x s n := by
  classical
  obtain ⟨h, hh⟩ := exists_rank (L 1) (free.mono_set (sub 1)) (by rw [wide]; omega)
  have bound : (above h (L 1) x).card ≤ r := by
    have := above_card_lt (h := h) xm; rw [wide] at this; omega
  obtain ⟨s, sm, ss, -, n, hn, wk⟩ := descend_rank h (sub 1) hh _ x xm le_rfl
  refine ⟨s, sm, fun y ym => ?_, n, by omega, wk⟩
  obtain ⟨j, j2, yj⟩ := step1 s sm y ym
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exfalso
    have := walk_zero (depth0 y yj)
    subst this
    exact free u (1+1) (by omega) (by omega) ((depth1 s sm).snoc (sub 0 yj) (mem_outN.mp ym).2)
  · exact absurd (mem_outN.mp ym).2 (ss y yj)
  · exact yj

/-- **Reach past the wide layer.** Every `x ∈ L j`, `1 ≤ j ≤ m`, reaches all of `L (m+1)` within
`max (m - j) r + 2` steps. -/
theorem unit_reach_next {D : CH.Digraph} {V : Finset ℕ} {q r k m u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (m1 : 1 ≤ m) (mk : m < k)
    (kq : k < q) (H : r + (k - m) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → i ≠ m → (L i).card = r) (wide : (L m).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true)
    {j x : ℕ} (j1 : 1 ≤ j) (jm : j ≤ m) (xm : x ∈ L j) :
    ∀ z ∈ L (m+1), ∃ n, n ≤ max (m - j) r + 2 ∧ Walk D V x z n := by
  have rq : r + 2 ≤ q := by omega
  have depthm : ∀ i, i ≤ m → ∀ x ∈ L i, Walk D V u x i := fun i hi => depth i (by omega)
  have sizem : ∀ i, 1 ≤ i → i < m → (L i).card = r := fun i a b => size i a (by omega) (by omega)
  have quotam : ∀ i, 1 ≤ i → i < m → ∀ v ∈ L i, r ≤ (outN D V v).card :=
    fun i a b => quota i a (by omega)
  have stepm : ∀ i, 1 ≤ i → i ≤ m → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j :=
    fun i a b => step i a (by omega)
  have predm : ∀ z ∈ L m, ∃ p ∈ L (m-1), D p z = true := pred m (by omega) (by omega)
  intro z zm
  by_cases m2 : 2 ≤ m
  swap
  · obtain rfl : m = 1 := by omega
    obtain rfl : j = 1 := by omega
    obtain ⟨s, sm, sc, n, hn, w⟩ := first_clean L free sub rq (depth 1 (by omega))
      (depth 0 (by omega)) wide (step 1 le_rfl (by omega)) xm
    have eq : outN D V s = L 2 := eq_of_subset_of_card_le sc
      (by rw [size 2 (by omega) (by omega) (by omega)]; exact quota 1 le_rfl (by omega) s sm)
    have zc : z ∈ outN D V s := by rw [eq]; exact zm
    exact ⟨n+1, by have := le_max_right (1 - 1) r; omega, w.snoc (sub _ zm) (mem_outN.mp zc).2⟩
  by_cases jlow : j + 2 ≤ m
  · have keep := noBack_lt (k := m) L free sub (by omega) (by omega) depthm sizem quotam
      (fun i a b => stepm i a b.le)
    obtain ⟨p, pm, pz⟩ := pred (m+1) (by omega) (by omega) z zm
    rw [show m + 1 - 1 = m by omega] at pm
    obtain ⟨p', p'm, p'p⟩ := predm p pm
    obtain ⟨n, hn, w⟩ := reach_max L free sub (by omega) (i := m-1) (j := j) (by omega)
      (fun l a b => size l (by omega) (by omega) (by omega))
      (fun l a b => quota l (by omega) (by omega))
      (fun l a b => keep l (by omega) (by omega)) xm p'm
    refine ⟨n+1+1, ?_, (w.snoc (sub m pm) p'p).snoc (sub (m+1) zm) pz⟩
    have : m - 1 - j + 1 = m - j := by omega
    rw [this] at hn; omega
  · obtain ⟨c, cm, cc, n, hn, w⟩ : ∃ c ∈ L m, outN D V c ⊆ L (m+1) ∧
        ∃ n, n ≤ r + 1 ∧ Walk D V x c n := by
      rcases (show j = m - 1 ∨ j = m by omega) with rfl | rfl
      · exact top_cs_prev L free sub r2 rq m2 (by omega) depthm sizem wide quotam stepm predm xm
      · exact top_cs_cur L free sub r2 rq m2 (by omega) depthm sizem wide quotam stepm predm xm
    have eq : outN D V c = L (m+1) := eq_of_subset_of_card_le cc
      (by rw [size (m+1) (by omega) (by omega) (by omega)]; exact quota m (by omega) (by omega) c cm)
    have zc : z ∈ outN D V c := eq ▸ zm
    exact ⟨n+1, by have := le_max_right (m - j) r; omega, w.snoc (sub (m+1) zm) (mem_outN.mp zc).2⟩

/-- **No back arcs above the wide layer** (needs `r + (k - m) + 2 ≤ q`). -/
theorem unit_above {D : CH.Digraph} {V : Finset ℕ} {q r k m u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (m1 : 1 ≤ m) (mk : m < k)
    (kq : k < q) (H : r + (k - m) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → i ≠ m → (L i).card = r) (wide : (L m).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    ∀ i, m < i → i ≤ k → ∀ v ∈ L i, ∀ j, j < i → ∀ x ∈ L j, ¬ D v x = true := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro mi ik v vm j ji x xj arc
    have xV := sub j xj
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · have := walk_zero (depth 0 (by omega) x xj)
      subst this
      exact free u (i+1) (by omega) (by omega) ((depth i ik v vm).snoc xV arc)
    by_cases hj : m + 1 ≤ j
    · have keep : ∀ l, j ≤ l → l < i → ∀ w ∈ L l, outN D V w ⊆ L l ∪ L (l+1) := by
        intro l jl li w wm y ym
        obtain ⟨j', j'l, yj'⟩ := step l (by omega) (by omega) w wm y ym
        by_cases big : l ≤ j'
        · rcases (show j' = l ∨ j' = l + 1 by omega) with rfl | rfl
          · exact mem_union_left _ yj'
          · exact mem_union_right _ yj'
        · exact absurd (mem_outN.mp ym).2
            (ih l li (by omega) (by omega) w wm j' (by omega) y yj')
      obtain ⟨n, hn, w⟩ := reach_max L free sub (by omega) ji
        (fun l a b => size l (by omega) (by omega) (by omega))
        (fun l a b => quota l (by omega) (by omega)) keep xj vm
      have : max (i - j + 1) r ≤ q - 1 := max_le (by omega) (by omega)
      exact free x (n+1) (by omega) (by omega) (w.snoc xV arc)
    · obtain ⟨n, hn, w⟩ := unit_chain L sub pred (l := m+1) (by omega)
        (unit_reach_next L free sub r2 m1 mk kq H depth size wide quota step pred jpos (by omega) xj)
        (i - (m+1)) (by omega) v (by rw [show m + 1 + (i - (m+1)) = i by omega]; exact vm)
      have h1 : max (m - j) r + 2 + (i - (m+1)) + 1 ≤ q := by
        rcases max_cases (m - j) r with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
      exact free x (n+1) (by omega) (by omega) (w.snoc xV arc)

/-- **Unit-excess law (i).** Widths `r` except `|L m| = r + 1`, `2 ≤ m ≤ k < q`, `2 ≤ r`,
`r + (k - m) + 2 ≤ q` (`1 ≤ m`): every back arc goes from `L m` to `L (m-1)`. -/
theorem unit_back {D : CH.Digraph} {V : Finset ℕ} {q r k m u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (m1 : 1 ≤ m) (mk : m ≤ k)
    (kq : k < q) (H : r + (k - m) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → i ≠ m → (L i).card = r) (wide : (L m).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ j, j < i → ∀ x ∈ L j, D v x = true →
      i = m ∧ j = m - 1 := by
  intro i hi ik v vm j ji x xj arc
  have sizem : ∀ i, 1 ≤ i → i < m → (L i).card = r := fun i a b => size i a (by omega) (by omega)
  have quotam : ∀ i, 1 ≤ i → i < m → ∀ v ∈ L i, r ≤ (outN D V v).card :=
    fun i a b => quota i a (by omega)
  have depthm : ∀ i, i ≤ m → ∀ x ∈ L i, Walk D V u x i := fun i hi => depth i (by omega)
  rcases lt_trichotomy i m with lt | eq | gt
  · exact absurd arc (noBack_strict (k := m) L free sub (by omega) (by omega) depthm sizem quotam
      (fun i a b => step i a (by omega)) i hi lt v vm j ji x xj)
  · refine ⟨eq, ?_⟩
    by_contra ne
    have vm' : v ∈ L m := eq ▸ vm
    exact top_back_low (k := m) L free sub (by omega) (by omega) depthm sizem quotam
      (fun i a b => step i a (by omega)) (pred m (by omega) mk) v vm' j (by omega) x xj arc
  · exact absurd arc (unit_above L free sub r2 m1 (by omega) kq H depth size wide quota step pred
      i gt ik v vm j ji x xj)

/-- **Unit-excess law (ii).** Same hypotheses: `r ≤ |L (k+1)|`. -/
theorem unit_payment {D : CH.Digraph} {V : Finset ℕ} {q r k m u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (m1 : 1 ≤ m) (mk : m ≤ k)
    (kq : k < q) (H : r + (k - m) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → i ≠ m → (L i).card = r) (wide : (L m).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    r ≤ (L (k+1)).card := by
  rcases eq_or_lt_of_le mk with e | lt
  · subst e
    by_cases m2 : 2 ≤ m
    · exact wide_last_payment L free sub r2 (by omega) m2 kq depth
        (fun i a b => size i a b.le (by omega)) wide quota step (pred m (by omega) le_rfl)
    obtain rfl : m = 1 := by omega
    obtain ⟨x, xm⟩ := card_pos.mp (by rw [wide]; omega : 0 < (L 1).card)
    obtain ⟨s, sm, sc, -⟩ := first_clean L free sub (by omega) (depth 1 (by omega))
      (depth 0 (by omega)) wide (step 1 le_rfl le_rfl) xm
    exact (quota 1 le_rfl le_rfl s sm).trans (card_le_card sc)
  · have sk := size k (by omega) le_rfl (by omega)
    obtain ⟨s, sm, stop⟩ := exists_sink (free.mono_set (sub k))
      (card_pos.mp (by rw [sk]; omega)) (by rw [sk]; omega)
    have inside : outN D V s ⊆ L (k+1) := by
      intro y ym
      obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl s sm y ym
      by_cases e1 : j = k + 1
      · exact e1 ▸ yj
      exfalso
      by_cases e2 : j = k
      · subst e2; exact stop y yj (mem_outN.mp ym).2
      exact unit_above L free sub r2 m1 lt kq H depth size wide quota step pred k lt le_rfl s sm j
        (by omega) y yj (mem_outN.mp ym).2
    exact (quota k (by omega) le_rfl s sm).trans (card_le_card inside)



/-! ## PayExcess3, part 1: the FL invariant restarted at any layer -/

/-- **Restartable FL.** If the invariant `Good … o 0` holds at some index `o < t` of a flat
framework with no excess and no defect, every vertex of `L t` is reached within `max (t+1) r`. -/
theorem good_from {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {h : ℕ → ℕ → ℕ}
    {r t o y : ℕ} (F : Flat D V L h r t (fun _ => 0) (fun _ => 0)) (ot : o < t)
    (g : Good D V L h r y o 0) {z : ℕ} (hz : z ∈ L t) : Near D V y (max (t+1) r) z := by
  have inv : ∀ d, o + d < t → Good D V L h r y (o + d) 0 := by
    intro d
    induction d with
    | zero => intro _; simpa using g
    | succ d ih =>
      intro hd
      exact (F.good_step (by omega : o + d < t) (ih (by omega))).mono (by simp)
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have g' := inv (u - o) (by omega)
  rw [show o + (u - o) = u by omega] at g'
  by_contra far
  have := F.final rfl g' {z} (singleton_subset_iff.mpr hz)
    (fun w wm => by rw [mem_singleton.mp wm]; exact far)
  simp at this

/-- Layers shifted to start at index `o`, empty below `o`. -/
def shiftL (L : ℕ → Finset ℕ) (a o : ℕ) : ℕ → Finset ℕ :=
  fun l => if l < o then ∅ else L (a + (l - o))

theorem shiftL_lt {L : ℕ → Finset ℕ} {a o l : ℕ} (hl : l < o) : shiftL L a o l = ∅ := by
  simp [shiftL, hl]

theorem shiftL_ge {L : ℕ → Finset ℕ} {a o l : ℕ} (hl : o ≤ l) :
    shiftL L a o l = L (a + (l - o)) := by
  simp [shiftL, not_lt.mpr hl]

/-- **FL restarted at `L a` with offset `o`.** Flat forward-closed layers `L a … L t`; if `y`
reaches the top vertex (in rank `h a`) of `L a` within `o + 1`, then `y` reaches every vertex of
`L t` within `max (o + (t - a) + 1) r`. -/
theorem flat_restart {D : CH.Digraph} {V : Finset ℕ} {r : ℕ} (L : ℕ → Finset ℕ)
    (h : ℕ → ℕ → ℕ) {a t o y : ℕ} (hat : a < t)
    (size : ∀ l, a ≤ l → l ≤ t → (L l).card ≤ r)
    (rank : ∀ l, a ≤ l → l < t → ∀ x ∈ L l, ∀ w ∈ L l, D x w = true → h l x < h l w)
    (quota : ∀ l, a ≤ l → l < t → ∀ v ∈ L l, r ≤ (outN D V v).card)
    (step : ∀ l, a ≤ l → l < t → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l+1))
    (start : ∃ z ∈ L a, Near D V y (o+1) z ∧ (above (h a) (L a) z).card = 0)
    {z : ℕ} (hz : z ∈ L t) : Near D V y (max (o + (t - a) + 1) r) z := by
  classical
  have F : Flat D V (shiftL L a o) (fun l => h (a + (l - o))) r (o + (t - a))
      (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i _ => ?_, fun i hi x xm w wm arc => ?_, fun i hi v vm => ?_,
      fun i hi v vm => ?_⟩
    · by_cases hio : i < o
      · rw [shiftL_lt hio]; simp
      · rw [shiftL_ge (by omega)]
        have := size (a + (i - o)) (by omega) (by omega)
        show _ ≤ r + 0; omega
    · by_cases hio : i < o
      · rw [shiftL_lt hio] at xm; simp at xm
      · rw [shiftL_ge (by omega)] at xm wm
        exact rank _ (by omega) (by omega) x xm w wm arc
    · by_cases hio : i < o
      · rw [shiftL_lt hio] at vm; simp at vm
      · rw [shiftL_ge (by omega)] at vm
        have := quota _ (by omega) (by omega) v vm
        show r ≤ _ + 0; omega
    · by_cases hio : i < o
      · rw [shiftL_lt hio] at vm; simp at vm
      · rw [shiftL_ge (by omega)] at vm
        rw [shiftL_ge (by omega), shiftL_ge (by omega),
          show a + (i + 1 - o) = a + (i - o) + 1 by omega]
        exact step _ (by omega) (by omega) v vm
  have g : Good D V (shiftL L a o) (fun l => h (a + (l - o))) r y o 0 := by
    obtain ⟨z0, z0m, n0, a0⟩ := start
    refine Or.inr (Or.inr ⟨z0, ?_, n0, ?_⟩)
    · rw [shiftL_ge le_rfl, Nat.sub_self, Nat.add_zero]; exact z0m
    · rw [shiftL_ge le_rfl]
      show (above (h (a + (o - o))) (L (a + (o - o))) z0).card ≤ 0
      rw [Nat.sub_self, Nat.add_zero]; omega
  exact good_from F (by omega) g
    (by rw [shiftL_ge (by omega), show a + (o + (t - a) - o) = t by omega]; exact hz)

/-- `flat_restart` with ranks from `QFree` and the start "all of `L a` within `o + 1`". -/
theorem flat_restart_free {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (hr : r ≤ q) {a t o y : ℕ}
    (hat : a < t)
    (size : ∀ l, a ≤ l → l ≤ t → (L l).card = r)
    (quota : ∀ l, a ≤ l → l < t → ∀ v ∈ L l, r ≤ (outN D V v).card)
    (step : ∀ l, a ≤ l → l < t → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l+1))
    (all : ∀ z ∈ L a, Near D V y (o+1) z)
    {z : ℕ} (hz : z ∈ L t) : Near D V y (max (o + (t - a) + 1) r) z := by
  classical
  have ranks : ∀ l, ∃ h : ℕ → ℕ, (a ≤ l ∧ l ≤ t) →
      ∀ x ∈ L l, ∀ w ∈ L l, D x w = true → h x < h w := by
    intro l
    by_cases hl : a ≤ l ∧ l ≤ t
    · obtain ⟨h, hh⟩ := exists_rank (L l) (free.mono_set (sub l))
        (by rw [size l hl.1 hl.2]; exact hr)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hl' => absurd hl' hl⟩
  choose h hh using ranks
  have ne : (L a).Nonempty := card_pos.mp (by rw [size a le_rfl hat.le]; omega)
  obtain ⟨z0, z0m, top⟩ := exists_max_image (L a) (h a) ne
  refine flat_restart L h hat (fun l a1 a2 => (size l a1 a2).le)
    (fun l a1 a2 => hh l ⟨a1, a2.le⟩) quota step ⟨z0, z0m, all z0 z0m, ?_⟩ hz
  rw [card_eq_zero]
  unfold above
  rw [filter_eq_empty_iff]
  intro w wm lt
  have := top w wm
  omega


/-- **Easy half of the band (unit setting, `r + 2 ≤ q` only).** If no arcs out of
`L (m+1) … L (i-1)` go backwards, no arc from `L i` (`i > m`) lands in `L j` with
`1 ≤ j ≤ m - r`. -/
theorem unit_low_band {D : CH.Digraph} {V : Finset ℕ} {q r k m u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (mk : m < k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → i ≠ m → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true)
    {i : ℕ} (mi : m < i) (ik : i ≤ k)
    (clean : ∀ l, m < l → l < i → ∀ w ∈ L l, outN D V w ⊆ L l ∪ L (l+1))
    {v j x : ℕ} (vm : v ∈ L i) (j1 : 1 ≤ j) (jr : j + r ≤ m) (xj : x ∈ L j) :
    ¬ D v x = true := by
  intro arc
  have keep := noBack_lt (k := m) L free sub (by omega) (by omega) (fun i hi => depth i (by omega))
    (fun i a b => size i a (by omega) (by omega)) (fun i a b => quota i a (by omega))
    (fun i a b => step i a (by omega))
  -- `x` reaches all of `L (m+1)` within `m - j + 2`
  have all : ∀ z ∈ L (m+1), Near D V x (m + 1 - j + 1) z := by
    intro z zm
    obtain ⟨p, pm, pz⟩ := pred (m+1) (by omega) (by omega) z zm
    rw [show m + 1 - 1 = m by omega] at pm
    obtain ⟨p', p'm, p'p⟩ := pred m (by omega) (by omega) p pm
    obtain ⟨n, hn, w⟩ := reach_max L free sub (by omega) (i := m-1) (j := j) (by omega)
      (fun l a b => size l (by omega) (by omega) (by omega))
      (fun l a b => quota l (by omega) (by omega))
      (fun l a b => keep l (by omega) (by omega)) xj p'm
    refine ⟨n+1+1, ?_, (w.snoc (sub m pm) p'p).snoc (sub (m+1) zm) pz⟩
    have : max (m - 1 - j + 1) r = m - j := by rw [max_eq_left (by omega)]; omega
    omega
  have xV := sub j xj
  by_cases e : i = m + 1
  · subst e
    obtain ⟨n, hn, w⟩ := all v vm
    exact free x (n+1) (by omega) (by omega) (w.snoc xV arc)
  · obtain ⟨n, hn, w⟩ := flat_restart_free L free sub (by omega) (by omega) (a := m+1) (t := i)
      (o := m + 1 - j) (by omega) (fun l a b => size l (by omega) (by omega) (by omega))
      (fun l a b => quota l (by omega) (by omega)) (fun l a b => clean l (by omega) b) all vm
    have : max (m + 1 - j + (i - (m+1)) + 1) r ≤ q - 1 := max_le (by omega) (by omega)
    exact free x (n+1) (by omega) (by omega) (w.snoc xV arc)

/-! ## PayExcess3, part 2: wide-layer lemmas with local hypotheses only

`LOC(k)`: `|L (k-1)| = r`, `|L k| = r + 1`, `L (k-1)` forward-closed with out-degree `≥ r`,
arcs from `L k` never land in `L 0 … L (k-2)`, and heads of `L k` lie in `L 0 … L (k+1)`. -/

theorem loc_far_le {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    {x : ℕ} (xm : x ∈ L (k-1)) (M : Finset ℕ) (Mk : M ⊆ L k)
    (far : ∀ z ∈ M, ¬ ∃ m, m ≤ max (1+1) r ∧ Walk D V x z m) : M.card ≤ 1 := by
  have := flat_excess_free (q := q) (r := r) (t := 1) (y := x) (fun l => L (k - 1 + l))
    (fun l => if l = 0 then 0 else 1) (fun _ => 0) free (fun l => sub _) le_rfl
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      show (L (k - 1 + 0)).card ≤ q
      rw [Nat.add_zero, prev]; omega)
    (fun i hi => by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · show (L (k - 1 + 0)).card = r + (if 0 = 0 then 0 else 1)
        rw [Nat.add_zero, prev]; simp
      · show (L (k - 1 + 1)).card = r + (if 1 = 0 then 0 else 1)
        rw [show k - 1 + 1 = k by omega, wide]; simp)
    (fun i hi v vm => by
      obtain rfl : i = 0 := by omega
      have := qprev v (by simpa using vm)
      omega)
    (fun i hi v vm => by
      obtain rfl : i = 0 := by omega
      have := keep v (by simpa using vm)
      simpa [show k - 1 + 1 = k by omega] using this)
    (by simpa using xm) M (by show M ⊆ L (k - 1 + 1); rw [show k - 1 + 1 = k by omega]; exact Mk)
    far
  simpa [sum_range_succ] using this

open Classical in
theorem loc_far {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    {x : ℕ} (xm : x ∈ L (k-1)) :
    ((L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V x z n)).card ≤ 1 := by
  have hmax : max (1+1) r = r := max_eq_right (by omega)
  exact loc_far_le L free sub r2 rq k2 prev wide qprev keep xm _ (filter_subset _ _)
    (fun z zm ⟨n, hn, w⟩ => (mem_filter.mp zm).2 ⟨n, hmax ▸ hn, w⟩)

theorem loc_load {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    {x : ℕ} (xm : x ∈ L (k-1)) :
    ((L k).filter (fun s => D s x = true ∨ ∃ s' ∈ L k, D s s' = true ∧ D s' x = true)).card ≤ 1 := by
  classical
  apply loc_far_le L free sub r2 rq k2 prev wide qprev keep xm _ (filter_subset _ _)
  intro z zm ⟨m, hm, w⟩
  have hmax : max (1+1) r = r := max_eq_right (by omega)
  rw [hmax] at hm
  have xV := sub (k-1) xm
  rcases (mem_filter.mp zm).2 with arc | ⟨s', s'm, a1, a2⟩
  · exact free x (m+1) (by omega) (by omega) (w.snoc xV arc)
  · exact free x (m+1+1) (by omega) (by omega) ((w.snoc (sub k s'm) a1).snoc xV a2)

theorem loc_noIn {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k) :
    ∀ s ∈ L k, ∀ x ∈ L (k-1), D s x = true → ∀ w ∈ L k, ¬ D w s = true := by
  classical
  intro s sm x xm arc w wm ws
  have load := loc_load L free sub r2 rq k2 prev wide qprev keep xm
  have ne : w ≠ s := by
    rintro rfl
    exact free w 1 le_rfl (by omega) (.step (sub k wm) ws (.refl w))
  have sub2 : ({s, w} : Finset ℕ) ⊆ (L k).filter
      (fun s => D s x = true ∨ ∃ s' ∈ L k, D s s' = true ∧ D s' x = true) := by
    intro z zm
    rcases mem_insert.mp zm with rfl | zm
    · exact mem_filter.mpr ⟨sm, Or.inl arc⟩
    · rw [mem_singleton.mp zm]; exact mem_filter.mpr ⟨wm, Or.inr ⟨s, sm, ws, arc⟩⟩
  have := (card_le_card sub2).trans load
  rw [card_pair ne.symm] at this
  omega

theorem loc_inj {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k) :
    ∀ x ∈ L (k-1), ∀ s₁ ∈ L k, ∀ s₂ ∈ L k, D s₁ x = true → D s₂ x = true → s₁ = s₂ := by
  classical
  intro x xm s₁ m₁ s₂ m₂ a₁ a₂
  have load := loc_load L free sub r2 rq k2 prev wide qprev keep xm
  by_contra ne
  have sub2 : ({s₁, s₂} : Finset ℕ) ⊆ (L k).filter
      (fun s => D s x = true ∨ ∃ s' ∈ L k, D s s' = true ∧ D s' x = true) := by
    intro z zm
    rcases mem_insert.mp zm with rfl | zm
    · exact mem_filter.mpr ⟨m₁, Or.inl a₁⟩
    · rw [mem_singleton.mp zm]; exact mem_filter.mpr ⟨m₂, Or.inl a₂⟩
  have := (card_le_card sub2).trans load
  rw [card_pair ne] at this
  omega

theorem loc_heads {D : CH.Digraph} {V : Finset ℕ} {k : ℕ} (L : ℕ → Finset ℕ)
    (low : ∀ s ∈ L k, ∀ j, j + 2 ≤ k → ∀ x ∈ L j, ¬ D s x = true)
    (stepk : ∀ v ∈ L k, ∀ x ∈ outN D V v, ∃ j, j ≤ k + 1 ∧ x ∈ L j) :
    ∀ z ∈ L k, ∀ y ∈ outN D V z, y ∈ L (k+1) ∨ y ∈ L k ∨ y ∈ L (k-1) := by
  intro z zm x xm
  obtain ⟨j, jk, xj⟩ := stepk z zm x xm
  by_cases a : j = k + 1
  · exact Or.inl (a ▸ xj)
  by_cases b : j = k
  · exact Or.inr (Or.inl (b ▸ xj))
  by_cases c : j = k - 1
  · exact Or.inr (Or.inr (c ▸ xj))
  exact absurd (mem_outN.mp xm).2 (low z zm j (by omega) x xj)

theorem loc_clean_of_in {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    (low : ∀ s ∈ L k, ∀ j, j + 2 ≤ k → ∀ x ∈ L j, ¬ D s x = true)
    (stepk : ∀ v ∈ L k, ∀ x ∈ outN D V v, ∃ j, j ≤ k + 1 ∧ x ∈ L j) :
    ∀ s ∈ L k, (∀ w ∈ L k, ¬ D s w = true) → (∃ w ∈ L k, D w s = true) →
      outN D V s ⊆ L (k+1) := by
  intro s sm ss hin y ym
  obtain ⟨w, wm, ws⟩ := hin
  rcases loc_heads L low stepk s sm y ym with h1 | h1 | h1
  · exact h1
  · exact absurd (mem_outN.mp ym).2 (ss y h1)
  · exact absurd ws (loc_noIn L free sub r2 rq k2 prev wide qprev keep s sm y h1
      (mem_outN.mp ym).2 w wm)

theorem loc_clean_of_arc {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    (low : ∀ s ∈ L k, ∀ j, j + 2 ≤ k → ∀ x ∈ L j, ¬ D s x = true)
    (stepk : ∀ v ∈ L k, ∀ x ∈ outN D V v, ∃ j, j ≤ k + 1 ∧ x ∈ L j)
    (hA : ∃ a ∈ L k, ∃ b ∈ L k, D a b = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ ∃ w ∈ L k, D w z = true := by
  classical
  obtain ⟨h, hh⟩ := exists_rank (L k) (free.mono_set (sub k)) (by rw [wide]; omega)
  obtain ⟨a, am, b, bm, ab⟩ := hA
  obtain ⟨z, zP, zmax⟩ := exists_max_image ((L k).filter (fun z => ∃ w ∈ L k, D w z = true)) h
    ⟨b, mem_filter.mpr ⟨bm, a, am, ab⟩⟩
  obtain ⟨zm, w, wm, wz⟩ := mem_filter.mp zP
  have sink : ∀ y ∈ L k, ¬ D z y = true := by
    intro y ym arc
    have := zmax y (mem_filter.mpr ⟨ym, z, zm, arc⟩)
    have := hh z zm y ym arc
    omega
  exact ⟨z, zm, loc_clean_of_in L free sub r2 rq k2 prev wide qprev keep low stepk z zm sink
    ⟨w, wm, wz⟩, w, wm, wz⟩

/-- **Clean vertex in a unit-wide layer** (local hypotheses only). -/
theorem loc_clean_exists {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    (low : ∀ s ∈ L k, ∀ j, j + 2 ≤ k → ∀ x ∈ L j, ¬ D s x = true)
    (stepk : ∀ v ∈ L k, ∀ x ∈ outN D V v, ∃ j, j ≤ k + 1 ∧ x ∈ L j) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_cases hA : ∃ a ∈ L k, ∃ b ∈ L k, D a b = true
  · obtain ⟨z, zm, zc, -⟩ := loc_clean_of_arc L free sub r2 rq k2 prev wide qprev keep low stepk hA
    exact ⟨z, zm, zc⟩
  by_contra hno
  push Not at hno
  have back : ∀ z ∈ L k, ∃ x ∈ L (k-1), D z x = true := by
    intro z zm
    obtain ⟨x, xm, xn⟩ := not_subset.mp (hno z zm)
    rcases loc_heads L low stepk z zm x xm with h1 | h2 | h3
    · exact absurd h1 xn
    · exact absurd ⟨z, zm, x, h2, (mem_outN.mp xm).2⟩ hA
    · exact ⟨x, h3, (mem_outN.mp xm).2⟩
  choose f fm fa using back
  have inj := loc_inj L free sub r2 rq k2 prev wide qprev keep
  have := card_le_card_of_injOn (s := (L k).attach) (t := L (k-1)) (fun z => f z.1 z.2)
    (by intro z _; exact fm z.1 z.2)
    (by
      intro z₁ _ z₂ _ e
      exact Subtype.ext (inj _ (fm z₁.1 z₁.2) _ z₁.2 _ z₂.2 (fa z₁.1 z₁.2)
        (by simp only at e; rw [e]; exact fa z₂.1 z₂.2)))
  rw [card_attach, wide, prev] at this
  omega

theorem loc_cs_prev {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    (low : ∀ s ∈ L k, ∀ j, j + 2 ≤ k → ∀ x ∈ L j, ¬ D s x = true)
    (stepk : ∀ v ∈ L k, ∀ x ∈ outN D V v, ∃ j, j ≤ k + 1 ∧ x ∈ L j)
    {x : ℕ} (xm : x ∈ L (k-1)) :
    ∃ c ∈ L k, outN D V c ⊆ L (k+1) ∧ ∃ n, n ≤ r + 1 ∧ Walk D V x c n := by
  classical
  obtain ⟨c0, c0m, c0c⟩ := loc_clean_exists L free sub r2 rq k2 prev wide qprev keep low stepk
  have hF := loc_far L free sub r2 rq k2 prev wide qprev keep xm
  have uniq := card_le_one.mp hF
  by_cases h1 : ∃ c ∈ L k, outN D V c ⊆ L (k+1) ∧
      c ∉ (L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V x z n)
  · obtain ⟨c, cm, cc, cF⟩ := h1
    have : ∃ n, n ≤ r ∧ Walk D V x c n := by
      by_contra hn; exact cF (mem_filter.mpr ⟨cm, hn⟩)
    obtain ⟨n, hn, w⟩ := this
    exact ⟨c, cm, cc, n, by omega, w⟩
  have h1 : ∀ c ∈ L k, outN D V c ⊆ L (k+1) →
      c ∈ (L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V x z n) :=
    fun c cm cc => by by_contra cF; exact h1 ⟨c, cm, cc, cF⟩
  have c0F := h1 c0 c0m c0c
  by_cases h2 : ∃ w ∈ L k, D w c0 = true
  · obtain ⟨w, wm, wc⟩ := h2
    have ne : w ≠ c0 := by
      rintro rfl
      exact free w 1 le_rfl (by omega) (.step (sub k wm) wc (.refl w))
    have : ∃ n, n ≤ r ∧ Walk D V x w n := by
      by_contra hn; exact ne (uniq w (mem_filter.mpr ⟨wm, hn⟩) c0 c0F)
    obtain ⟨n, hn, wk⟩ := this
    exact ⟨c0, c0m, c0c, n+1, by omega, wk.snoc (sub k c0m) wc⟩
  exfalso
  push Not at h2
  have noarc : ¬ ∃ a ∈ L k, ∃ b ∈ L k, D a b = true := by
    intro hA
    obtain ⟨z, zm, zc, w, wm, wz⟩ :=
      loc_clean_of_arc L free sub r2 rq k2 prev wide qprev keep low stepk hA
    have := uniq z (h1 z zm zc) c0 c0F
    subst this
    exact h2 w wm wz
  have back : ∀ z ∈ (L k).erase c0, ∃ y ∈ L (k-1), D z y = true := by
    intro z zm
    obtain ⟨zne, zk⟩ := mem_erase.mp zm
    have ncl : ¬ outN D V z ⊆ L (k+1) := fun cl => zne (uniq z (h1 z zk cl) c0 c0F)
    obtain ⟨y, ym, yn⟩ := not_subset.mp ncl
    rcases loc_heads L low stepk z zk y ym with h | h | h
    · exact absurd h yn
    · exact absurd ⟨z, zk, y, h, (mem_outN.mp ym).2⟩ noarc
    · exact ⟨y, h, (mem_outN.mp ym).2⟩
  choose g gm ga using back
  have inj := loc_inj L free sub r2 rq k2 prev wide qprev keep
  have surj := surj_on_of_inj_on_of_card_le (s := (L k).erase c0) (t := L (k-1)) g gm
    (fun a₁ a₂ h₁ h₂ e => inj (g a₁ h₁) (gm a₁ h₁) a₁ (mem_erase.mp h₁).2 a₂ (mem_erase.mp h₂).2
      (ga a₁ h₁) (by rw [e]; exact ga a₂ h₂))
    (by rw [card_erase_of_mem c0m, wide, prev]; omega)
  obtain ⟨b, bm, hb⟩ := surj x xm
  have bF := top_back_far L free sub rq xm (mem_erase.mp bm).2 (by rw [hb]; exact ga b bm)
  exact (mem_erase.mp bm).1 (uniq b bF c0 c0F)

theorem loc_cs_cur {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k-1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    (low : ∀ s ∈ L k, ∀ j, j + 2 ≤ k → ∀ x ∈ L j, ¬ D s x = true)
    (stepk : ∀ v ∈ L k, ∀ x ∈ outN D V v, ∃ j, j ≤ k + 1 ∧ x ∈ L j)
    {x : ℕ} (xm : x ∈ L k) :
    ∃ c ∈ L k, outN D V c ⊆ L (k+1) ∧ ∃ n, n ≤ r + 1 ∧ Walk D V x c n := by
  classical
  obtain ⟨h, hh⟩ := exists_rank (L k) (free.mono_set (sub k)) (by rw [wide]; omega)
  have bound : (above h (L k) x).card ≤ r := by
    have := above_card_lt (h := h) xm; rw [wide] at this; omega
  obtain ⟨s, sm, ss, sx, n, hn, wk⟩ := descend_rank h (sub k) hh _ x xm le_rfl
  rcases sx with sx | hin
  · rw [← sx]
    by_cases cl : outN D V s ⊆ L (k+1)
    · exact ⟨s, sm, cl, 0, by omega, .refl s⟩
    obtain ⟨y, ym, yn⟩ := not_subset.mp cl
    rcases loc_heads L low stepk s sm y ym with h1 | h1 | h1
    · exact absurd h1 yn
    · exact absurd (mem_outN.mp ym).2 (ss y h1)
    · obtain ⟨c0, c0m, c0c⟩ :=
        loc_clean_exists L free sub r2 rq k2 prev wide qprev keep low stepk
      have sF := top_back_far L free sub rq h1 sm (mem_outN.mp ym).2
      have hF := loc_far L free sub r2 rq k2 prev wide qprev keep h1
      have ne : c0 ≠ s := by rintro rfl; exact cl c0c
      have : ∃ n, n ≤ r ∧ Walk D V y c0 n := by
        by_contra hn; exact ne (card_le_one.mp hF c0 (mem_filter.mpr ⟨c0m, hn⟩) s sF)
      obtain ⟨n', hn', wk'⟩ := this
      exact ⟨c0, c0m, c0c, n'+1, by omega, .step (sub (k-1) h1) (mem_outN.mp ym).2 wk'⟩
  · exact ⟨s, sm, loc_clean_of_in L free sub r2 rq k2 prev wide qprev keep low stepk s sm ss
      hin, n, by omega, wk⟩

/-- **Reach past a unit-wide layer `L m`** (local hypotheses): `x ∈ L j`, `1 ≤ j ≤ m`, with the
block `L j … L (m-1)` flat and forward-closed, reaches all of `L (m+1)` within
`max (m - j) r + 2`. -/
theorem loc_reach_next {D : CH.Digraph} {V : Finset ℕ} {q r m : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (m2 : 2 ≤ m)
    (prev : (L (m-1)).card = r) (wide : (L m).card = r + 1)
    (qprev : ∀ v ∈ L (m-1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (m-1), outN D V v ⊆ L (m-1) ∪ L m)
    (low : ∀ s ∈ L m, ∀ j, j + 2 ≤ m → ∀ x ∈ L j, ¬ D s x = true)
    (stepm : ∀ v ∈ L m, ∀ x ∈ outN D V v, ∃ j, j ≤ m + 1 ∧ x ∈ L j)
    (qm : ∀ v ∈ L m, r ≤ (outN D V v).card) (next : (L (m+1)).card = r)
    (predm : ∀ z ∈ L m, ∃ p ∈ L (m-1), D p z = true)
    (predn : ∀ z ∈ L (m+1), ∃ p ∈ L m, D p z = true)
    {j x : ℕ} (j1 : 1 ≤ j) (jm : j ≤ m)
    (blockS : ∀ l, j ≤ l → l < m → (L l).card = r)
    (blockQ : ∀ l, j ≤ l → l < m → ∀ v ∈ L l, r ≤ (outN D V v).card)
    (blockK : ∀ l, j ≤ l → l < m → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l+1))
    (xm : x ∈ L j) :
    ∀ z ∈ L (m+1), ∃ n, n ≤ max (m - j) r + 2 ∧ Walk D V x z n := by
  intro z zm
  by_cases jlow : j + 2 ≤ m
  · obtain ⟨p, pm, pz⟩ := predn z zm
    obtain ⟨p', p'm, p'p⟩ := predm p pm
    obtain ⟨n, hn, w⟩ := reach_max L free sub (by omega) (i := m-1) (j := j) (by omega)
      (fun l a b => blockS l a (by omega)) (fun l a b => blockQ l a (by omega))
      (fun l a b => blockK l a (by omega)) xm p'm
    refine ⟨n+1+1, ?_, (w.snoc (sub m pm) p'p).snoc (sub (m+1) zm) pz⟩
    have : m - 1 - j + 1 = m - j := by omega
    rw [this] at hn; omega
  · obtain ⟨c, cm, cc, n, hn, w⟩ : ∃ c ∈ L m, outN D V c ⊆ L (m+1) ∧
        ∃ n, n ≤ r + 1 ∧ Walk D V x c n := by
      rcases (show j = m - 1 ∨ j = m by omega) with rfl | rfl
      · exact loc_cs_prev L free sub r2 rq m2 prev wide qprev keep low stepm xm
      · exact loc_cs_cur L free sub r2 rq m2 prev wide qprev keep low stepm xm
    have eq : outN D V c = L (m+1) := eq_of_subset_of_card_le cc (by rw [next]; exact qm c cm)
    have zc : z ∈ outN D V c := eq ▸ zm
    exact ⟨n+1, by have := le_max_right (m - j) r; omega, w.snoc (sub (m+1) zm) (mem_outN.mp zc).2⟩

/-! ## PayExcess3, part 3: several unit-wide layers -/

/-- **Multi-unit law (i).** Widths `|L i| = r + e i` with `e i ≤ 1` on `L 1 … L k`; a wide layer
`L i` has `2 ≤ i`, a flat layer below it, and `r + (k - i) + 2 ≤ q`. Then every back arc goes
from a wide layer `L i` to `L (i-1)`. -/
theorem multi_back {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (kq : k < q)
    (e : ℕ → ℕ) (unit : ∀ i, e i ≤ 1)
    (sep : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → 2 ≤ i ∧ e (i-1) = 0)
    (slackW : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → r + (k - i) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r + e i)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ j, j < i → ∀ x ∈ L j, D v x = true →
      e i = 1 ∧ j = i - 1 := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi ik v vm j ji x xj arc
    have xV := sub j xj
    -- consequences of the induction hypothesis
    have keepF : ∀ l, 1 ≤ l → l < i → e l = 0 → ∀ w ∈ L l, outN D V w ⊆ L l ∪ L (l+1) := by
      intro l l1 li el w wm y ym
      obtain ⟨j', j'l, yj'⟩ := step l l1 (by omega) w wm y ym
      by_cases big : l ≤ j'
      · rcases (show j' = l ∨ j' = l + 1 by omega) with rfl | rfl
        · exact mem_union_left _ yj'
        · exact mem_union_right _ yj'
      · have := (ih l li l1 (by omega) w wm j' (by omega) y yj' (mem_outN.mp ym).2).1
        omega
    have lowW : ∀ l, 1 ≤ l → l < i → ∀ s ∈ L l, ∀ j', j' + 2 ≤ l → ∀ y ∈ L j', ¬ D s y = true := by
      intro l l1 li s sm j' jl y yj' a
      have := (ih l li l1 (by omega) s sm j' (by omega) y yj' a).2
      omega
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exfalso
      have := walk_zero (depth 0 (by omega) x xj)
      subst this
      exact free u (i+1) (by omega) (by omega) ((depth i ik v vm).snoc xV arc)
    by_cases hw : ∃ m, j ≤ m ∧ m < i ∧ e m = 1
    · -- a wide layer below `i`: the first one, `m`, is crossed by the clean-sink lemmas
      exfalso
      obtain ⟨m, ⟨jm, mi, em⟩, before⟩ : ∃ m, (j ≤ m ∧ m < i ∧ e m = 1) ∧
          ∀ l, j ≤ l → l < m → e l = 0 := by
        refine ⟨Nat.find hw, Nat.find_spec hw, fun l jl lm => ?_⟩
        have hmin := Nat.find_min hw lm
        have hs := Nat.find_spec hw
        have := unit l
        by_contra hne
        exact hmin ⟨jl, by omega, by omega⟩
      obtain ⟨m2, em1⟩ := sep m (by omega) (by omega) em
      have en : e (m+1) = 0 := by
        have := unit (m+1)
        by_contra hne
        have := (sep (m+1) (by omega) (by omega) (by omega)).2
        rw [show m + 1 - 1 = m by omega] at this
        omega
      have R := loc_reach_next L free sub r2 rq m2
        (by rw [size (m-1) (by omega) (by omega), em1, Nat.add_zero])
        (by rw [size m (by omega) (by omega), em])
        (quota (m-1) (by omega) (by omega))
        (by have := keepF (m-1) (by omega) (by omega) em1
            rwa [show m - 1 + 1 = m by omega] at this)
        (lowW m (by omega) mi) (step m (by omega) (by omega)) (quota m (by omega) (by omega))
        (by rw [size (m+1) (by omega) (by omega), en, Nat.add_zero])
        (pred m (by omega) (by omega))
        (fun z zm => by
          obtain ⟨p, pm, pz⟩ := pred (m+1) (by omega) (by omega) z zm
          rw [show m + 1 - 1 = m by omega] at pm
          exact ⟨p, pm, pz⟩)
        jpos jm
        (fun l a b => by rw [size l (by omega) (by omega), before l a b, Nat.add_zero])
        (fun l a b => quota l (by omega) (by omega))
        (fun l a b => keepF l (by omega) (by omega) (before l a b)) xj
      obtain ⟨n, hn, w⟩ := unit_chain L sub pred (l := m+1) (by omega) R (i - (m+1)) (by omega) v
        (by rw [show m + 1 + (i - (m+1)) = i by omega]; exact vm)
      have sl := slackW m (by omega) (by omega) em
      have h1 : max (m - j) r + 2 + (i - (m+1)) + 1 ≤ q := by
        rcases max_cases (m - j) r with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] <;> omega
      exact free x (n+1) (by omega) (by omega) (w.snoc xV arc)
    · have flat : ∀ l, j ≤ l → l < i → e l = 0 := by
        intro l jl li
        have := unit l
        by_contra hne
        exact hw ⟨l, jl, li, by omega⟩
      by_cases jlow : j + 2 ≤ i
      · exfalso
        obtain ⟨p, pm, pv⟩ := pred i hi ik v vm
        obtain ⟨n, hn, w⟩ := reach_max L free sub (by omega) (i := i-1) (j := j) (by omega)
          (fun l a b => by rw [size l (by omega) (by omega), flat l a (by omega), Nat.add_zero])
          (fun l a b => quota l (by omega) (by omega))
          (fun l a b => keepF l (by omega) (by omega) (flat l a (by omega))) xj pm
        have : max (i - 1 - j + 1) r + 2 ≤ q := by
          rcases max_cases (i - 1 - j + 1) r with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] <;> omega
        exact free x (n+1+1) (by omega) (by omega) ((w.snoc (sub i vm) pv).snoc xV arc)
      · by_cases ei : e i = 1
        · exact ⟨ei, by omega⟩
        exfalso
        have ei0 : e i = 0 := by have := unit i; omega
        obtain ⟨n, hn, w⟩ := reach_max L free sub (by omega) ji
          (fun l a b => by
            rcases (show l = j ∨ l = i by omega) with rfl | rfl
            · rw [size l (by omega) (by omega), flat l le_rfl ji, Nat.add_zero]
            · rw [size l (by omega) (by omega), ei0, Nat.add_zero])
          (fun l a b => quota l (by omega) (by omega))
          (fun l a b => keepF l (by omega) (by omega) (flat l a b)) xj vm
        have : max (i - j + 1) r ≤ q - 1 := max_le (by omega) (by omega)
        exact free x (n+1) (by omega) (by omega) (w.snoc xV arc)

/-- **Multi-unit law (ii).** Same hypotheses, `1 ≤ k`: `r ≤ |L (k+1)|`. -/
theorem multi_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k1 : 1 ≤ k)
    (kq : k < q)
    (e : ℕ → ℕ) (unit : ∀ i, e i ≤ 1)
    (sep : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → 2 ≤ i ∧ e (i-1) = 0)
    (slackW : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → r + (k - i) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r + e i)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    r ≤ (L (k+1)).card := by
  have mb := multi_back L free sub r2 rq kq e unit sep slackW depth size quota step pred
  by_cases ek : e k = 1
  · obtain ⟨k2, ek1⟩ := sep k k1 le_rfl ek
    have keep : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k := by
      intro v vm y ym
      obtain ⟨j', j'l, yj'⟩ := step (k-1) (by omega) (by omega) v vm y ym
      by_cases big : k - 1 ≤ j'
      · rcases (show j' = k - 1 ∨ j' = k by omega) with rfl | rfl
        · exact mem_union_left _ yj'
        · exact mem_union_right _ yj'
      · have := (mb (k-1) (by omega) (by omega) v vm j' (by omega) y yj' (mem_outN.mp ym).2).1
        omega
    obtain ⟨z, zm, zc⟩ := loc_clean_exists L free sub r2 rq k2
      (by rw [size (k-1) (by omega) (by omega), ek1, Nat.add_zero])
      (by rw [size k k1 le_rfl, ek]) (quota (k-1) (by omega) (by omega)) keep
      (fun s sm j jk y yj a => by
        have := (mb k k1 le_rfl s sm j (by omega) y yj a).2
        omega)
      (step k k1 le_rfl)
    exact (quota k k1 le_rfl z zm).trans (card_le_card zc)
  · have ek0 : e k = 0 := by have := unit k; omega
    have sk : (L k).card = r := by rw [size k k1 le_rfl, ek0, Nat.add_zero]
    obtain ⟨s, sm, stop⟩ := exists_sink (free.mono_set (sub k))
      (card_pos.mp (by rw [sk]; omega)) (by rw [sk]; omega)
    have inside : outN D V s ⊆ L (k+1) := by
      intro y ym
      obtain ⟨j, jk, yj⟩ := step k k1 le_rfl s sm y ym
      by_cases e1 : j = k + 1
      · exact e1 ▸ yj
      exfalso
      by_cases e2 : j = k
      · subst e2; exact stop y yj (mem_outN.mp ym).2
      have := (mb k k1 le_rfl s sm j (by omega) y yj (mem_outN.mp ym).2).1
      omega
    exact (quota k k1 le_rfl s sm).trans (card_le_card inside)



/-! ## PayExcess4: tails of a wide top layer of any excess `e` -/

open Classical in
/-- Along a walk inside a ranked set `X`, the vertices of rank `≥ h a` that reach the end within
`p` steps number at least `p + 1`. -/
theorem rank_walk_card {D : CH.Digraph} {X : Finset ℕ} (h : ℕ → ℕ)
    (hh : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) {a s p : ℕ} (w : Walk D X a s p) :
    a ∈ X → p + 1 ≤ (X.filter (fun z => h a ≤ h z ∧ ∃ p', p' ≤ p ∧ Walk D X z s p')).card := by
  induction w with
  | refl a =>
    intro am
    apply Nat.succ_le_of_lt
    apply card_pos.mpr
    exact ⟨a, mem_filter.mpr ⟨am, le_rfl, 0, le_rfl, .refl a⟩⟩
  | @step a b c k hb hab w ih =>
    intro am
    have IH := ih hb
    have hab' := hh a am b hb hab
    have notin : a ∉ X.filter (fun z => h b ≤ h z ∧ ∃ p', p' ≤ k ∧ Walk D X z c p') := by
      intro m
      have := (mem_filter.mp m).2.1
      omega
    have sub : insert a (X.filter (fun z => h b ≤ h z ∧ ∃ p', p' ≤ k ∧ Walk D X z c p')) ⊆
        X.filter (fun z => h a ≤ h z ∧ ∃ p', p' ≤ k + 1 ∧ Walk D X z c p') := by
      intro z zm
      rcases mem_insert.mp zm with rfl | zm
      · exact mem_filter.mpr ⟨am, le_rfl, k+1, le_rfl, .step hb hab w⟩
      · obtain ⟨zX, hz, p', hp', wz⟩ := mem_filter.mp zm
        exact mem_filter.mpr ⟨zX, by omega, p', by omega, wz⟩
    have := card_le_card sub
    rw [card_insert_of_notMem notin] at this
    omega

open Classical in
/-- **Tail ancestry (any excess).** Flat `L 1 … L (k-1)`, `|L k| = r + e`, `r + e + 1 ≤ q`. If
`s ∈ L k` has an arc to `x ∈ L (k-1)`, the vertices of `L k` reaching `s` inside `L k` within
`e` steps (including `s`) number at most `e`. For `e = 1` this is `top_back_load`/`top_noIn`. -/
theorem top_tail_anc {D : CH.Digraph} {V : Finset ℕ} {q r k u e : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (hq : r + e + 1 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + e)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    {x s : ℕ} (xm : x ∈ L (k-1)) (arc : D s x = true) :
    ((L k).filter (fun z => ∃ p', p' ≤ e ∧ Walk D (L k) z s p')).card ≤ e := by
  apply top_far_le L free sub (by omega) k2 kq depth size wide quota step xm _ (filter_subset _ _)
  intro z zm ⟨n, hn, w⟩
  obtain ⟨p', hp', w'⟩ := (mem_filter.mp zm).2
  have hmax : max (1+1) r = r := max_eq_right (by omega)
  rw [hmax] at hn
  exact free x (n + p' + 1) (by omega) (by omega)
    ((w.append (w'.mono (sub k))).snoc (sub (k-1) xm) arc)

/-- **Short tails (any excess).** Same setting: no walk of length `e` inside `L k` ends at a
vertex of `L k` that has an arc into `L (k-1)`. For `e = 1`: a tail has no in-layer
in-neighbour. -/
theorem top_tail_short {D : CH.Digraph} {V : Finset ℕ} {q r k u e : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (hq : r + e + 1 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + e)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    {x s : ℕ} (xm : x ∈ L (k-1)) (arc : D s x = true) :
    ∀ w ∈ L k, ¬ Walk D (L k) w s e := by
  classical
  intro w wm wk
  obtain ⟨h, hh⟩ := exists_rank (L k) (free.mono_set (sub k)) (by rw [wide]; omega)
  have lo := rank_walk_card h hh wk wm
  have hi := top_tail_anc L free sub r2 hq k2 kq depth size wide quota step xm arc
  have : (L k).filter (fun z => h w ≤ h z ∧ ∃ p', p' ≤ e ∧ Walk D (L k) z s p') ⊆
      (L k).filter (fun z => ∃ p', p' ≤ e ∧ Walk D (L k) z s p') :=
    fun z zm => mem_filter.mpr ⟨(mem_filter.mp zm).1, (mem_filter.mp zm).2.2⟩
  have := card_le_card this
  omega



/-! ## PayExcess5: clean sink from a close common descendant -/

/-- A walk of length `≥ e` inside `X` (starting in `X`) has a suffix of length exactly `e`
starting in `X`. -/
theorem walk_suffix {D : CH.Digraph} {X : Finset ℕ} {e a s p : ℕ} (w : Walk D X a s p) :
    a ∈ X → e ≤ p → ∃ z ∈ X, Walk D X z s e := by
  induction w with
  | refl a =>
    intro am hp
    obtain rfl : e = 0 := by omega
    exact ⟨a, am, .refl a⟩
  | @step a b c k hb hab w ih =>
    intro am hp
    by_cases hk : e ≤ k
    · exact ih hb hk
    · obtain rfl : e = k + 1 := by omega
      exact ⟨a, am, .step hb hab w⟩

/-- **Clean sink from a close common descendant.** Flat `L 1 … L (k-1)`, `|L k| = r + e`,
`r + e + 1 ≤ q`, `r + 2 ≤ q`. If some `σ ∈ L (k-1)` is reached within `q - r - e` steps from
every vertex of `L (k-1)` that receives an arc from `L k`, some `z ∈ L k` has all its heads in
`L (k+1)`. -/
theorem top_clean_close {D : CH.Digraph} {V : Finset ℕ} {q r k u e : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q)
    (hq : r + e + 1 ≤ q) (k2 : 2 ≤ k) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + e)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (close : ∃ σ ∈ L (k-1), ∀ y ∈ L (k-1), (∃ s ∈ L k, D s y = true) →
      ∃ n, n ≤ q - r - e ∧ Walk D V y σ n) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  have step' : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j :=
    fun i a b => step i a b.le
  have low := top_back_low L free sub rq kq depth size quota step' pred
  obtain ⟨σ, σm, hσ⟩ := close
  by_contra hno
  push Not at hno
  have hmax : max (1+1) r = r := max_eq_right (by omega)
  have hF := top_far_le L free sub (by omega) k2 kq depth size wide quota step' σm
    ((L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V σ z n)) (filter_subset _ _)
    (fun z zm ⟨n, hn, w⟩ => (mem_filter.mp zm).2 ⟨n, hmax ▸ hn, w⟩)
  obtain ⟨h, hh⟩ := exists_rank (L k) (free.mono_set (sub k)) (by rw [wide]; omega)
  have all : L k ⊆ (L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V σ z n) := by
    intro w wm
    refine mem_filter.mpr ⟨wm, ?_⟩
    rintro ⟨n', hn', wσ⟩
    obtain ⟨s, sm, ss, -, p, -, ws⟩ := descend_rank (V := L k) h subset_rfl hh _ w wm le_rfl
    -- the sink `s` is not clean, so it has an arc into `L (k-1)`
    obtain ⟨y, ym, yn⟩ := not_subset.mp (hno s sm)
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl s sm y ym
    have arc := (mem_outN.mp ym).2
    have ykm : y ∈ L (k-1) := by
      by_cases a : j = k + 1
      · exact absurd (a ▸ yj) yn
      by_cases b : j = k
      · exact absurd arc (ss y (b ▸ yj))
      by_cases c : j = k - 1
      · exact c ▸ yj
      exact absurd arc (low s sm j (by omega) y yj)
    -- the in-layer walk `w ⇝ s` is shorter than `e`
    have pe : p < e := by
      by_contra hpe
      obtain ⟨z, zm, wz⟩ := walk_suffix (e := e) ws wm (by omega)
      exact top_tail_short L free sub r2 hq k2 kq depth size wide quota step' ykm arc z zm wz
    obtain ⟨n, hn, wy⟩ := hσ y ykm ⟨s, sm, arc⟩
    exact free y (n + n' + p + 1) (by omega) (by omega)
      ((((wy.append wσ).append (ws.mono (sub k))).snoc (sub (k-1) ykm) arc))
  have := (card_le_card all).trans hF
  rw [wide] at this
  omega

/-- **Single back head.** If all arcs from `L k` into `L (k-1)` land on one vertex `y₀`, the
hypothesis `close` holds with `σ = y₀`, so `L k` has a clean vertex and `r ≤ |L (k+1)|`. -/
theorem top_clean_single {D : CH.Digraph} {V : Finset ℕ} {q r k u e : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q)
    (hq : r + e + 1 ≤ q) (k2 : 2 ≤ k) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + e)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (one : ∃ y₀ ∈ L (k-1), ∀ s ∈ L k, ∀ y ∈ L (k-1), D s y = true → y = y₀) :
    r ≤ (L (k+1)).card := by
  obtain ⟨y₀, y₀m, hy₀⟩ := one
  obtain ⟨z, zm, hz⟩ := top_clean_close L free sub r2 rq hq k2 kq depth size wide
    (fun i a b => quota i a b.le) step pred
    ⟨y₀, y₀m, fun y ym ⟨s, sm, arc⟩ => ⟨0, Nat.zero_le _, by rw [hy₀ s sm y ym arc]; exact .refl y₀⟩⟩
  exact (quota k (by omega) le_rfl z zm).trans (card_le_card hz)



/-! ## PayExcess6: back-arc averaging and the Hamiltonian top layer -/

/-- **Back-arc averaging.** Flat `L 1 … L (k-1)`, `|L k| = r + e`, `1 ≤ e`, `2 ≤ r`,
`r + 2 ≤ q`: some `v ∈ L k` has at most `e - 1` heads in `L (k-1)`. (Each `x ∈ L (k-1)`
receives at most `e` arcs from `L k`, by `top_back_load`; double count.) -/
theorem back_average {D : CH.Digraph} {V : Finset ℕ} {q r k u e : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q) (e1 : 1 ≤ e)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + e)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    ∃ v ∈ L k, ((L (k-1)).filter (fun x => D v x = true)).card + 1 ≤ e := by
  classical
  by_contra hno
  push Not at hno
  have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v x => D v x = true)
    (s := L k) (t := L (k-1))
  simp only [bipartiteAbove, bipartiteBelow] at dc
  have lo : (L k).card • e ≤ ∑ v ∈ L k, ((L (k-1)).filter (fun x => D v x = true)).card :=
    card_nsmul_le_sum _ _ _ (fun v vm => by have := hno v vm; omega)
  have hi : ∑ x ∈ L (k-1), ((L k).filter (fun v => D v x = true)).card ≤ (L (k-1)).card • e := by
    apply sum_le_card_nsmul
    intro x xm
    have load := top_back_load L free sub r2 rq k2 kq depth size wide quota step xm
    refine (card_le_card ?_).trans load
    intro z zm
    exact mem_filter.mpr ⟨(mem_filter.mp zm).1, Or.inl (mem_filter.mp zm).2⟩
  rw [wide, smul_eq_mul] at lo
  rw [size (k-1) (by omega) (by omega), smul_eq_mul] at hi
  have := lo.trans (dc.le.trans hi)
  nlinarith

/-- **Payment from bounded in-layer degree.** Same setting plus the degree rule and heads rule
on `L k` and BFS predecessors on `L k`. If every vertex of `L k` has at most `d` heads inside
`L k`, then `r + 1 ≤ |L (k+1)| + d + e`. -/
theorem degree_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u e d : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q) (e1 : 1 ≤ e)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + e)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (deg : ∀ v ∈ L k, (outN D (L k) v).card ≤ d) :
    r + 1 ≤ (L (k+1)).card + d + e := by
  classical
  have quota' : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card :=
    fun i a b => quota i a b.le
  have step' : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j :=
    fun i a b => step i a b.le
  obtain ⟨v, vm, hv⟩ := back_average L free sub r2 rq k2 kq e1 depth size wide quota' step'
  have low := top_back_low L free sub rq kq depth size quota' step' pred
  have split : outN D V v ⊆ (L (k+1) ∪ outN D (L k) v) ∪
      (L (k-1)).filter (fun x => D v x = true) := by
    intro y ym
    have arc := (mem_outN.mp ym).2
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl v vm y ym
    by_cases a : j = k + 1
    · exact mem_union_left _ (mem_union_left _ (a ▸ yj))
    by_cases b : j = k
    · exact mem_union_left _ (mem_union_right _ (mem_outN.mpr ⟨b ▸ yj, arc⟩))
    by_cases c : j = k - 1
    · exact mem_union_right _ (mem_filter.mpr ⟨c ▸ yj, arc⟩)
    exact absurd arc (low v vm j (by omega) y yj)
  have h1 := (card_le_card split).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have := quota k (by omega) le_rfl v vm
  have := deg v vm
  omega

/-- **Hamiltonian top layer.** If every vertex of `L k` has exactly one head inside `L k` (the
non-sink branch of the `q + 1` dichotomy), PL holds at `E_k = e`: `r ≤ |L (k+1)| + e`. -/
theorem ham_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u e : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q) (e1 : 1 ≤ e)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card = r + e)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (cyc : ∀ v ∈ L k, (outN D (L k) v).card = 1) :
    r ≤ (L (k+1)).card + e := by
  have := degree_payment (d := 1) L free sub r2 rq k2 kq e1 depth size wide quota step pred
    (fun v vm => (cyc v vm).le)
  omega



/-! ## PayExcess7: the clean-vertex lemma via a shortest cycle -/

section Cycle
variable {D : CH.Digraph} {W : Finset ℕ} {F : ℕ → ℕ} {g : ℕ}

/-- Along a periodic arc sequence `F`, a walk of length `d` from `F n` to `F (n + d)`. -/
theorem F_walk (arcF : ∀ n, F (n+1) ∈ W ∧ D (F n) (F (n+1)) = true) :
    ∀ n d, Walk D W (F n) (F (n + d)) d := by
  intro n d
  induction d with
  | zero => simpa using (Walk.refl (D := D) (W := W) (F n))
  | succ d ih =>
    have := ih.snoc (arcF (n + d)).1 (arcF (n + d)).2
    simpa [Nat.add_assoc] using this

/-- `F` is injective on windows shorter than the minimal closed-walk length `g`. -/
theorem F_inj (arcF : ∀ n, F (n+1) ∈ W ∧ D (F n) (F (n+1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) {x y : ℕ} (xy : x < y) (yx : y < x + g) :
    F x ≠ F y := by
  intro e
  have w := F_walk arcF x (y - x)
  rw [show x + (y - x) = y by omega, ← e] at w
  exact minw _ _ (by omega) (by omega) w

/-- Equal values of `F` at indices `≤ g + 1` differ by `0` or `g`. -/
theorem F_eq (arcF : ∀ n, F (n+1) ∈ W ∧ D (F n) (F (n+1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n) (g2 : 2 ≤ g)
    {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) :
    x = y ∨ x = y + g ∨ y = x + g := by
  have key : ∀ a b, a < b → b ≤ g + 1 → F a = F b → b = a + g := by
    intro a b ab hb hab
    by_cases h : b < a + g
    · exact absurd hab (F_inj arcF minw ab h)
    · have pb : F b = F (b - g) := by
        have := per (b - g); rwa [show b - g + g = b by omega] at this
      rw [pb] at hab
      rcases lt_trichotomy a (b - g) with h1 | h1 | h1
      · exact absurd hab (F_inj arcF minw h1 (by omega))
      · omega
      · exact absurd hab.symm (F_inj arcF minw h1 (by omega))
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inr (Or.inr (key x y h hy e))
  · exact Or.inl h
  · exact Or.inr (Or.inl (key y x h hx e.symm))

/-- **Reach along the cycle.** If `F i` reaches a cycle vertex `w` by a walk of length `ℓ ≥ 1`,
then `w = F (i + d)` for some `1 ≤ d ≤ ℓ`. -/
theorem F_reach (arcF : ∀ n, F (n+1) ∈ W ∧ D (F n) (F (n+1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n)
    {i ℓ w : ℕ} (ig : i < g) (wc : ∃ j, j < g ∧ F j = w) (wk : Walk D W (F i) w ℓ) (l1 : 1 ≤ ℓ) :
    ∃ d, 1 ≤ d ∧ d ≤ ℓ ∧ F (i + d) = w := by
  obtain ⟨j, jg, rfl⟩ := wc
  obtain ⟨j', ij', j'i, e⟩ : ∃ j', i < j' ∧ j' ≤ i + g ∧ F j' = F j := by
    by_cases h : i < j
    · exact ⟨j, h, by omega, rfl⟩
    · exact ⟨j + g, by omega, by omega, per j⟩
  have back := F_walk arcF j' (i + g - j')
  rw [show j' + (i + g - j') = i + g by omega, per i, e] at back
  have cl := back.append wk
  refine ⟨j' - i, by omega, ?_, by rw [show i + (j' - i) = j' by omega, e]⟩
  by_contra h
  exact minw _ _ (by omega) (by omega) cl

end Cycle

/-- **Local clean-vertex lemma.** No digraph on `A ∪ B` (disjoint) has: no closed walk of length
`1..q`, `|A| = r`, `3 ≤ r ≤ q`, `|B| ≤ q`, every `a ∈ A` with `≥ r` heads in `A ∪ B`, and every
`b ∈ B` with a head in `A ∪ B`. -/
theorem local_cv {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r3 : 3 ≤ r) (rq : r ≤ q) (hA : A.card = r) (hB : B.card ≤ q)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, (outN D (A ∪ B) b).Nonempty) : False := by
  classical
  have hWc : (A ∪ B).card = r + B.card := by rw [card_union_of_disjoint disj, hA]
  have nosink : ∀ v ∈ A ∪ B, ∃ z ∈ A ∪ B, D v z = true := by
    intro v vm
    rcases mem_union.mp vm with h | h
    · obtain ⟨z, zm⟩ := card_pos.mp (by have := degA v h; omega : 0 < (outN D (A ∪ B) v).card)
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
    · obtain ⟨z, zm⟩ := degB v h
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
  have hne : (A ∪ B).Nonempty := by
    obtain ⟨a, am⟩ := card_pos.mp (by omega : 0 < A.card)
    exact ⟨a, mem_union_left _ am⟩
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g := by
    by_contra hno
    have fr : QFree D (A ∪ B) (A ∪ B).card := fun a ℓ h1 _ w => hno ⟨ℓ, a, h1, w⟩
    obtain ⟨t, tm, ht⟩ := exists_sink fr hne le_rfl
    obtain ⟨z, zm, hz⟩ := nosink t tm
    exact ht z zm hz
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk D (A ∪ B) c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) wc
  have g2 : 2 ≤ g := by omega
  obtain ⟨f, f0, fg, hf⟩ := wc.toFun
  set F : ℕ → ℕ := fun n => f (n % g) with hFdef
  have per : ∀ n, F (n + g) = F n := by intro n; simp [hFdef, Nat.add_mod_right]
  have arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true := by
    intro n
    have hlt : n % g < g := Nat.mod_lt _ (by omega)
    have h1 : (n + 1) % g = (n % g + 1) % g := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega)]
    by_cases h : n % g + 1 < g
    · have e : (n + 1) % g = n % g + 1 := by rw [h1, Nat.mod_eq_of_lt h]
      simp only [hFdef, e]
      exact hf (n % g) hlt
    · have e1 : n % g + 1 = g := by omega
      have e : (n + 1) % g = 0 := by rw [h1, e1, Nat.mod_self]
      simp only [hFdef, e]
      have := hf (n % g) hlt
      rw [e1, fg, ← f0] at this
      exact this
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  have memF : ∀ n, F n ∈ A ∪ B := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have Feq := fun {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) =>
    F_eq arcF minw per g2 e hx hy
  -- the cycle `C`
  set C := (range g).image F with hC
  have Csub : C ⊆ A ∪ B := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  have memC : ∀ w, w ∈ C ↔ ∃ j, j < g ∧ F j = w := by
    intro w; simp [hC, mem_image, mem_range]
  have Ccard : C.card = g := by
    rw [hC, card_image_of_injOn, card_range]
    intro x hx y hy e
    have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
    rcases Feq e (by omega) (by omega) with h | h | h <;> omega
  set O := (A ∪ B) \ C with hO
  have Ocard : O.card + g = r + B.card := by
    rw [hO, card_sdiff_of_subset Csub, Ccard]; have := card_le_card Csub; omega
  -- the cycle meets `A`
  have meetA : ∃ a ∈ A, a ∈ C := by
    by_contra h
    push Not at h
    have : C ⊆ B := by
      intro w wm
      rcases mem_union.mp (Csub wm) with h1 | h1
      · exact absurd wm (h w h1)
      · exact h1
    have := card_le_card this
    omega
  -- each vertex of `A` on the cycle has all of `O` among its heads, and `|O| = r - 1`
  have Oin : ∀ a ∈ A, a ∈ C → O ⊆ outN D (A ∪ B) a ∧ O.card + 1 = r := by
    intro a am ac
    obtain ⟨i, ig, rfl⟩ := (memC _).mp ac
    have one : outN D (A ∪ B) (F i) ∩ C ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig ((memC w).mp wC)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    have c1 := (card_le_card one).trans (card_singleton _).le
    have split := card_inter_add_card_sdiff (outN D (A ∪ B) (F i)) C
    have sd : outN D (A ∪ B) (F i) \ C ⊆ O := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
      exact mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩
    have dA := degA _ am
    have hOle : O.card ≤ r - 1 := by omega
    have eqO : outN D (A ∪ B) (F i) \ C = O :=
      eq_of_subset_of_card_le sd (by omega)
    refine ⟨fun w wm => (mem_sdiff.mp (eqO ▸ wm : w ∈ outN D (A ∪ B) (F i) \ C)).1, ?_⟩
    have := card_le_card sd
    omega
  obtain ⟨a0, a0A, a0C⟩ := meetA
  have Ocr : O.card + 1 = r := (Oin a0 a0A a0C).2
  -- a sink `o` of `G[O]`
  have Osub : O ⊆ A ∪ B := sdiff_subset
  obtain ⟨o, om, ostop⟩ := exists_sink (free.mono_set Osub)
    (card_pos.mp (by omega)) (by omega)
  have oW := Osub om
  -- two-step law: a head `w ∈ C` of a vertex `x ∈ O` lies one or two steps after every
  -- vertex of `A` on the cycle
  have two : ∀ i, i < g → F i ∈ A → ∀ x ∈ O, ∀ w ∈ outN D (A ∪ B) x, w ∈ C →
      ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ F (i + d) = w := by
    intro i ig iA x xm w wo wC
    have ax : D (F i) x = true :=
      (mem_outN.mp ((Oin _ iA ((memC _).mpr ⟨i, ig, rfl⟩)).1 xm)).2
    exact F_reach arcF minw per ig ((memC w).mp wC)
      (.step (Osub xm) ax (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w))) (by omega)
  have oC : ∀ w ∈ outN D (A ∪ B) o, w ∈ C := by
    intro w wo
    by_contra wC
    exact ostop w (mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩) (mem_outN.mp wo).2
  have AC := card_inter_add_card_sdiff A C
  have AsubO : A \ C ⊆ O := by
    intro x xm
    obtain ⟨xA, xC⟩ := mem_sdiff.mp xm
    exact mem_sdiff.mpr ⟨mem_union_left _ xA, xC⟩
  obtain ⟨i0, i0g, hi0⟩ := (memC _).mp a0C
  by_cases hp1 : (A \ C).card = r - 1
  · -- `O ⊆ A`, so the sink `o` has `≥ r ≥ 3` heads, all one or two steps after `a0`
    have eqO : A \ C = O := eq_of_subset_of_card_le AsubO (by omega)
    have oA : o ∈ A := (mem_sdiff.mp (eqO ▸ om : o ∈ A \ C)).1
    have sub2 : outN D (A ∪ B) o ⊆ {F (i0 + 1), F (i0 + 2)} := by
      intro w wo
      obtain ⟨d, d1, d2, e⟩ := two i0 i0g (hi0 ▸ a0A) o om w wo (oC w wo)
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · rw [← e]; exact mem_insert_self _ _
      · rw [← e]; exact mem_insert_of_mem (mem_singleton_self _)
    have := (card_le_card sub2).trans card_le_two
    have := degA o oA
    omega
  · have p2 : 1 < (A ∩ C).card := by have := card_le_card AsubO; omega
    obtain ⟨a1, a1m, a2, a2m, a12⟩ := one_lt_card.mp p2
    obtain ⟨i1, i1g, h1⟩ := (memC _).mp (mem_inter.mp a1m).2
    obtain ⟨i2, i2g, h2⟩ := (memC _).mp (mem_inter.mp a2m).2
    have i12 : i1 ≠ i2 := by rintro rfl; exact a12 (h1 ▸ h2)
    have A1 : F i1 ∈ A := h1 ▸ (mem_inter.mp a1m).1
    have A2 : F i2 ∈ A := h2 ▸ (mem_inter.mp a2m).1
    by_cases hx : (A \ C).Nonempty
    · -- a vertex `x ∈ A` off the cycle has two heads on the cycle, each one or two steps after
      -- both `a1` and `a2`: impossible
      obtain ⟨x, xm⟩ := hx
      have xO := AsubO xm
      have xA := (mem_sdiff.mp xm).1
      have noloop : ¬ D x x = true := fun h =>
        free x 1 le_rfl (by omega) (.step (Osub xO) h (.refl x))
      have inO : outN D (A ∪ B) x \ C ⊆ O.erase x := by
        intro w wm
        obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
        refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩⟩
        rintro rfl; exact noloop (mem_outN.mp wo).2
      have c2 := card_le_card inO
      rw [card_erase_of_mem xO] at c2
      have sp := card_inter_add_card_sdiff (outN D (A ∪ B) x) C
      have dx := degA x xA
      obtain ⟨w1, w1m, w2, w2m, w12⟩ := one_lt_card.mp (show 1 < (outN D (A ∪ B) x ∩ C).card by
        omega)
      obtain ⟨w1o, w1C⟩ := mem_inter.mp w1m
      obtain ⟨w2o, w2C⟩ := mem_inter.mp w2m
      obtain ⟨d11, a11, b11, e11⟩ := two i1 i1g A1 x xO w1 w1o w1C
      obtain ⟨d21, a21, b21, e21⟩ := two i2 i2g A2 x xO w1 w1o w1C
      obtain ⟨d12, a12', b12, e12⟩ := two i1 i1g A1 x xO w2 w2o w2C
      obtain ⟨d22, a22, b22, e22⟩ := two i2 i2g A2 x xO w2 w2o w2C
      have r1 := Feq (e11.trans e21.symm) (by omega) (by omega)
      have r2 := Feq (e12.trans e22.symm) (by omega) (by omega)
      have dne : d11 ≠ d12 := by
        rintro rfl; exact w12 (e11.symm.trans e12)
      omega
    · -- `A ⊆ C`: three vertices of `A` on the cycle all lie one or two steps before a head of `o`
      have AC' : A ⊆ C := by
        intro a am
        by_contra h
        exact hx ⟨a, mem_sdiff.mpr ⟨am, h⟩⟩
      have p3 : 2 < (A ∩ C).card := by
        rw [inter_eq_left.mpr AC']; omega
      obtain ⟨b1, b1m, b2, b2m, b3, b3m, b12, b13, b23⟩ := two_lt_card.mp p3
      obtain ⟨j1, j1g, k1⟩ := (memC _).mp (mem_inter.mp b1m).2
      obtain ⟨j2, j2g, k2⟩ := (memC _).mp (mem_inter.mp b2m).2
      obtain ⟨j3, j3g, k3⟩ := (memC _).mp (mem_inter.mp b3m).2
      have j12 : j1 ≠ j2 := by rintro rfl; exact b12 (k1 ▸ k2)
      have j13 : j1 ≠ j3 := by rintro rfl; exact b13 (k1 ▸ k3)
      have j23 : j2 ≠ j3 := by rintro rfl; exact b23 (k2 ▸ k3)
      obtain ⟨w, wW, ow⟩ := nosink o oW
      have wo : w ∈ outN D (A ∪ B) o := mem_outN.mpr ⟨wW, ow⟩
      obtain ⟨d1, x1, y1, e1⟩ := two j1 j1g (k1 ▸ (mem_inter.mp b1m).1) o om w wo (oC w wo)
      obtain ⟨d2, x2, y2, e2⟩ := two j2 j2g (k2 ▸ (mem_inter.mp b2m).1) o om w wo (oC w wo)
      obtain ⟨d3, x3, y3, e3⟩ := two j3 j3g (k3 ▸ (mem_inter.mp b3m).1) o om w wo (oC w wo)
      have r12 := Feq (e1.trans e2.symm) (by omega) (by omega)
      have r13 := Feq (e1.trans e3.symm) (by omega) (by omega)
      have r23 := Feq (e2.trans e3.symm) (by omega) (by omega)
      omega

/-- **CV (clean vertex), any excess.** Flat `L 1 … L (k-1)` (width `r`), `|L k| ≤ q`,
`L (k-1)` and `L k` disjoint, `3 ≤ r`, `r + 2 ≤ q`, `2 ≤ k < q`, BFS predecessors on `L k`:
some `z ∈ L k` has all its heads in `L (k+1)`. -/
theorem clean_vertex {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_contra hno
  push Not at hno
  have step' : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j :=
    fun i a b => step i a b.le
  have keep := noBack_lt L free sub (by omega) kq depth size quota step'
  have low := top_back_low L free sub rq kq depth size quota step' pred
  have Wsub : L (k-1) ∪ L k ⊆ V := union_subset (sub _) (sub _)
  refine local_cv disj (free.mono_set Wsub) r3 (by omega) (size (k-1) (by omega) (by omega))
    narrow ?_ ?_
  · intro a am
    have ka := keep (k-1) (by omega) (by omega) a am
    rw [show k - 1 + 1 = k by omega] at ka
    refine (quota (k-1) (by omega) (by omega) a am).trans (card_le_card ?_)
    intro z zm
    exact mem_outN.mpr ⟨ka zm, (mem_outN.mp zm).2⟩
  · intro b bm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (hno b bm)
    have arc := (mem_outN.mp ym).2
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl b bm y ym
    have yW : y ∈ L (k-1) ∪ L k := by
      by_cases a : j = k + 1
      · exact absurd (a ▸ yj) yn
      by_cases b' : j = k
      · exact mem_union_right _ (b' ▸ yj)
      by_cases c : j = k - 1
      · exact mem_union_left _ (c ▸ yj)
      exact absurd arc (low b bm j (by omega) y yj)
    exact ⟨y, mem_outN.mpr ⟨yW, arc⟩⟩

/-- **Law U on a flat prefix** (`|L k| ≤ q`): `r ≤ |L (k+1)|`. -/
theorem clean_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    r ≤ (L (k+1)).card := by
  obtain ⟨z, zm, hz⟩ := clean_vertex L free sub r3 rq k2 kq depth size narrow disj
    (fun i a b => quota i a b.le) step pred
  exact (quota k (by omega) le_rfl z zm).trans (card_le_card hz)



/-! ## PayExcess8: the local lemma over a wide lower layer -/

/-- **LCV(a).** `A ∪ B` (disjoint) with no closed walk of length `1..q`, `|A| = r + a ≤ q`,
`3 ≤ r`, `|B| ≤ q`, every vertex of `A` with `≥ r` heads in `A ∪ B`, every vertex of `B` with
`≥ a + 1` heads in `A ∪ B`: impossible. -/
theorem local_lcv {D : CH.Digraph} {q r : ℕ} {B : Finset ℕ} (r3 : 3 ≤ r) (rq : r ≤ q)
    (hB : B.card ≤ q) :
    ∀ a (A : Finset ℕ), Disjoint A B → QFree D (A ∪ B) q → A.card = r + a → A.card ≤ q →
      (∀ x ∈ A, r ≤ (outN D (A ∪ B) x).card) →
      (∀ b ∈ B, a + 1 ≤ (outN D (A ∪ B) b).card) → False := by
  classical
  intro a
  induction a with
  | zero =>
    intro A disj free hA _ degA degB
    exact local_cv disj free r3 rq (by simpa using hA) hB degA
      (fun b bm => card_pos.mp (by have := degB b bm; omega))
  | succ a ih =>
    intro A disj free hA hAq degA degB
    -- a source `z` of `G[A]`: no arc from `A` into `z`
    obtain ⟨h, hh⟩ := exists_rank A (free.mono_set subset_union_left) hAq
    obtain ⟨z, zm, zmin⟩ := exists_min_image A h (card_pos.mp (by omega))
    have noin : ∀ x ∈ A, ¬ D x z = true := by
      intro x xm arc
      have := hh x xm z zm arc
      have := zmin x xm
      omega
    have sub' : A.erase z ∪ B ⊆ A ∪ B := union_subset_union (erase_subset _ _) subset_rfl
    refine ih (A.erase z) (disjoint_of_subset_left (erase_subset _ _) disj)
      (free.mono_set sub') (by rw [card_erase_of_mem zm]; omega)
      ((card_le_card (erase_subset _ _)).trans hAq) ?_ ?_
    · intro x xm
      have xA := mem_of_mem_erase xm
      refine (degA x xA).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yW, arc⟩ := mem_outN.mp ym
      refine mem_outN.mpr ⟨?_, arc⟩
      rcases mem_union.mp yW with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noin x xA arc
      · exact mem_union_right _ h1
    · intro b bm
      have := degB b bm
      have sub2 : (outN D (A ∪ B) b).erase z ⊆ outN D (A.erase z ∪ B) b := by
        intro y ym
        obtain ⟨yz, yo⟩ := mem_erase.mp ym
        obtain ⟨yW, arc⟩ := mem_outN.mp yo
        refine mem_outN.mpr ⟨?_, arc⟩
        rcases mem_union.mp yW with h1 | h1
        · exact mem_union_left _ (mem_erase.mpr ⟨yz, h1⟩)
        · exact mem_union_right _ h1
      have := card_le_card sub2
      have := pred_card_le_card_erase (s := outN D (A ∪ B) b) (a := z)
      omega

/-- **Law U over a wide lower layer (local hypotheses).** `|L (k-1)| = r + a ≤ q`,
`|L k| ≤ q`, disjoint, `L (k-1)` forward-closed with out-degree `≥ r`, heads of `L k` in
`L (k-1) ∪ L k ∪ L (k+1)` with out-degree `≥ r`: `r ≤ |L (k+1)| + a`. -/
theorem wide_below_payment {D : CH.Digraph} {V : Finset ℕ} {q r k a : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q)
    (wideP : (L (k-1)).card = r + a) (hAq : (L (k-1)).card ≤ q) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quotaP : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (keepP : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    (quotaK : ∀ v ∈ L k, r ≤ (outN D V v).card)
    (headsK : ∀ v ∈ L k, outN D V v ⊆ (L (k-1) ∪ L k) ∪ L (k+1)) :
    r ≤ (L (k+1)).card + a := by
  classical
  by_contra hlt
  have Wsub : L (k-1) ∪ L k ⊆ V := union_subset (sub _) (sub _)
  refine local_lcv r3 rq narrow a (L (k-1)) disj (free.mono_set Wsub) wideP hAq ?_ ?_
  · intro x xm
    refine (quotaP x xm).trans (card_le_card ?_)
    intro y ym
    exact mem_outN.mpr ⟨keepP x xm ym, (mem_outN.mp ym).2⟩
  · intro b bm
    have sp : outN D V b ⊆ outN D (L (k-1) ∪ L k) b ∪ L (k+1) := by
      intro y ym
      rcases mem_union.mp (headsK b bm ym) with h1 | h1
      · exact mem_union_left _ (mem_outN.mpr ⟨h1, (mem_outN.mp ym).2⟩)
      · exact mem_union_right _ h1
    have := (quotaK b bm).trans ((card_le_card sp).trans (card_union_le _ _))
    omega



/-! ## PayExcess9: Law U from CH on smaller vertex sets -/

/-- Heads outside `S` go to `X`: then they split into heads inside `S` and `X`. -/
theorem outN_split {D : CH.Digraph} {V S X : Finset ℕ} {v : ℕ}
    (h : outN D V v ⊆ S ∪ X) : outN D V v ⊆ outN D S v ∪ X := by
  intro y ym
  rcases mem_union.mp (h ym) with h1 | h1
  · exact mem_union_left _ (mem_outN.mpr ⟨h1, (mem_outN.mp ym).2⟩)
  · exact mem_union_right _ h1

/-- **Law U from CH on smaller sets.** Hypothesis `ch`: every vertex set `S ⊆ V` smaller than
`V` with induced minimum out-degree `d ≥ 1` has a closed walk inside `S` of length
`ℓ ≤ ⌈|S| / d⌉` (written `ℓ * d < |S| + d`). With pairwise disjoint layers, `u ∈ L 0`,
`|L (k-2)| = r`, `|L (k-1)| = r + a`, `a + 1 ≤ r`, the BA′ closure of
`L (k-2) ∪ L (k-1) ∪ L k`, and `2r + a + |L k| ≤ q (a + 1)`: `r ≤ |L (k+1)| + a`. -/
theorem ch_lawU {D : CH.Digraph} {V : Finset ℕ} {q r k u a : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (ch : ∀ S : Finset ℕ, S ⊆ V → S.card < V.card → ∀ d, 1 ≤ d → S.Nonempty →
      (∀ v ∈ S, d ≤ (outN D S v).card) → ∃ c ℓ, 1 ≤ ℓ ∧ ℓ * d < S.card + d ∧ Walk D S c c ℓ)
    (k3 : 3 ≤ k) (ar : a + 1 ≤ r)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)) (u0 : u ∈ L 0)
    (sizeP : (L (k-2)).card = r) (sizeW : (L (k-1)).card = r + a)
    (slack : 2 * r + a + (L k).card ≤ q * (a + 1))
    (quotaP : ∀ v ∈ L (k-2), r ≤ (outN D V v).card)
    (quotaW : ∀ v ∈ L (k-1), r ≤ (outN D V v).card)
    (quotaK : ∀ v ∈ L k, r ≤ (outN D V v).card)
    (closeP : ∀ v ∈ L (k-2), outN D V v ⊆ L (k-2) ∪ L (k-1))
    (closeW : ∀ v ∈ L (k-1), outN D V v ⊆ (L (k-2) ∪ L (k-1)) ∪ L k)
    (closeK : ∀ v ∈ L k, outN D V v ⊆ ((L (k-2) ∪ L (k-1)) ∪ L k) ∪ L (k+1)) :
    r ≤ (L (k+1)).card + a := by
  classical
  by_contra hlt
  push Not at hlt
  set S := (L (k-2) ∪ L (k-1)) ∪ L k with hS
  have Ssub : S ⊆ V := union_subset (union_subset (sub _) (sub _)) (sub _)
  have Scard : S.card = r + (r + a) + (L k).card := by
    rw [hS, card_union_of_disjoint (disjoint_union_left.mpr
        ⟨disj _ _ (by omega), disj _ _ (by omega)⟩),
      card_union_of_disjoint (disj _ _ (by omega)), sizeP, sizeW]
  have uS : u ∉ S := by
    intro h
    rcases mem_union.mp h with h1 | h1
    · rcases mem_union.mp h1 with h2 | h2
      · exact disjoint_left.mp (disj 0 (k-2) (by omega)) u0 h2
      · exact disjoint_left.mp (disj 0 (k-1) (by omega)) u0 h2
    · exact disjoint_left.mp (disj 0 k (by omega)) u0 h1
  have Slt : S.card < V.card :=
    card_lt_card ((ssubset_iff_of_subset Ssub).mpr ⟨u, sub 0 u0, uS⟩)
  have deg : ∀ v ∈ S, a + 1 ≤ (outN D S v).card := by
    intro v vm
    rcases mem_union.mp vm with h1 | h1
    · rcases mem_union.mp h1 with h2 | h2
      · have sp : outN D V v ⊆ S ∪ ∅ := by
          intro y ym
          exact mem_union_left _ (mem_union_left _ (closeP v h2 ym))
        have := (quotaP v h2).trans ((card_le_card (outN_split sp)).trans (card_union_le _ _))
        simp at this; omega
      · have sp : outN D V v ⊆ S ∪ ∅ := by
          intro y ym
          exact mem_union_left _ (closeW v h2 ym)
        have := (quotaW v h2).trans ((card_le_card (outN_split sp)).trans (card_union_le _ _))
        simp at this; omega
    · have := (quotaK v h1).trans ((card_le_card (outN_split (closeK v h1))).trans
        (card_union_le _ _))
      omega
  have ne : S.Nonempty := by
    obtain ⟨x, xm⟩ := card_pos.mp (by omega : 0 < (L (k-2)).card)
    exact ⟨x, mem_union_left _ (mem_union_left _ xm)⟩
  obtain ⟨c, ℓ, l1, lb, w⟩ := ch S Ssub Slt (a + 1) (by omega) ne deg
  have lq : ℓ ≤ q := by
    have h1 : ℓ * (a + 1) < (q + 1) * (a + 1) := by
      rw [add_mul, one_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  exact free c ℓ l1 lq (w.mono Ssub)

/-- **End-to-end instance.** Flat prefix with one unit-wide layer `L (k-1)` (width `r + 1`) and
`|L k| = r`; BA′ is supplied by `multi_back` (needs `r + 3 ≤ q`). With CH on smaller sets and
`3r + 1 ≤ 2q`: `r ≤ |L (k+1)| + 1`. -/
theorem ch_lawU_unit {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (ch : ∀ S : Finset ℕ, S ⊆ V → S.card < V.card → ∀ d, 1 ≤ d → S.Nonempty →
      (∀ v ∈ S, d ≤ (outN D S v).card) → ∃ c ℓ, 1 ≤ ℓ ∧ ℓ * d < S.card + d ∧ Walk D S c c ℓ)
    (r2 : 2 ≤ r) (rq : r + 3 ≤ q) (k3 : 3 ≤ k) (kq : k < q) (slack : 3 * r + 1 ≤ q * 2)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)) (u0 : u ∈ L 0)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r + (if i = k - 1 then 1 else 0))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    r ≤ (L (k+1)).card + 1 := by
  classical
  set e : ℕ → ℕ := fun i => if i = k - 1 then 1 else 0 with he
  have unit : ∀ i, e i ≤ 1 := by intro i; simp only [he]; split_ifs <;> omega
  have sep : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → 2 ≤ i ∧ e (i-1) = 0 := by
    intro i _ _ h
    simp only [he] at h ⊢
    split_ifs at h with h1
    · subst h1; refine ⟨by omega, ?_⟩; rw [if_neg (by omega)]
  have slackW : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → r + (k - i) + 2 ≤ q := by
    intro i _ _ h
    simp only [he] at h
    split_ifs at h with h1
    · omega
  have mb := multi_back L free sub r2 (by omega) kq e unit sep slackW depth size quota step pred
  -- no back arcs out of a flat layer `L i`, `1 ≤ i ≤ k`, `i ≠ k - 1`
  have flatClose : ∀ i, 1 ≤ i → i ≤ k → i ≠ k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := by
    intro i i1 ik ine v vm y ym
    obtain ⟨j, ji, yj⟩ := step i i1 ik v vm y ym
    by_cases big : i ≤ j
    · rcases (show j = i ∨ j = i + 1 by omega) with rfl | rfl
      · exact mem_union_left _ yj
      · exact mem_union_right _ yj
    · have := (mb i i1 ik v vm j (by omega) y yj (mem_outN.mp ym).2).1
      simp only [he, if_neg ine] at this
      omega
  have sz : ∀ i, 1 ≤ i → i ≤ k → i ≠ k - 1 → (L i).card = r := by
    intro i a b c; rw [size i a b, if_neg c]; rfl
  refine ch_lawU (a := 1) L free sub ch k3 (by omega) disj u0
    (sz (k-2) (by omega) (by omega) (by omega))
    (by rw [size (k-1) (by omega) (by omega), if_pos rfl])
    (by rw [sz k (by omega) le_rfl (by omega)]; omega)
    (quota (k-2) (by omega) (by omega)) (quota (k-1) (by omega) (by omega))
    (quota k (by omega) le_rfl) ?_ ?_ ?_
  · intro v vm
    have := flatClose (k-2) (by omega) (by omega) (by omega) v vm
    rwa [show k - 2 + 1 = k - 1 by omega] at this
  · intro v vm y ym
    obtain ⟨j, jk, yj⟩ := step (k-1) (by omega) (by omega) v vm y ym
    by_cases a1 : j = k - 1
    · exact mem_union_left _ (mem_union_right _ (a1 ▸ yj))
    by_cases a2 : j = k
    · exact mem_union_right _ (a2 ▸ yj)
    have hj := (mb (k-1) (by omega) (by omega) v vm j (by omega) y yj (mem_outN.mp ym).2).2
    rw [show k - 1 - 1 = k - 2 by omega] at hj
    exact mem_union_left _ (mem_union_left _ (hj ▸ yj))
  · intro v vm y ym
    rcases mem_union.mp (flatClose k (by omega) le_rfl (by omega) v vm ym) with h1 | h1
    · exact mem_union_left _ (mem_union_right _ h1)
    · exact mem_union_right _ h1



/-! ## PayExcess10: BA′ for one wide layer of any excess, and Law U from CH -/

/-- **BA′₁ (ii).** Flat `L 1 … L (k-2)`, any widths on `L (k-1)`, `L k`, BFS predecessors on
`L (k-1)` and `L k`, `r + 3 ≤ q`, `3 ≤ k < q`: no arc from `L k` lands in `L 0 ∪ … ∪ L (k-3)`. -/
theorem top2_back_low {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r + 3 ≤ q) (k3 : 3 ≤ k) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i + 1 < k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i + 1 < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i + 1 < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    ∀ v ∈ L k, ∀ j, j + 3 ≤ k → ∀ x ∈ L j, ¬ D v x = true := by
  have keep := noBack_lt (k := k - 1) L free sub (by omega) (by omega)
    (fun i hi => depth i (by omega)) (fun i a b => size i a (by omega))
    (fun i a b => quota i a (by omega)) (fun i a b => step i a (by omega))
  intro v vm j jk x xj arc
  have xV := sub j xj
  rcases Nat.eq_zero_or_pos j with rfl | jpos
  · have := walk_zero (depth 0 (by omega) x xj)
    subst this
    exact free u (k+1) (by omega) (by omega) ((depth k le_rfl v vm).snoc xV arc)
  · obtain ⟨p, pm, pv⟩ := pred k (by omega) le_rfl v vm
    obtain ⟨p', p'm, p'p⟩ := pred (k-1) (by omega) (by omega) p pm
    rw [show k - 1 - 1 = k - 2 by omega] at p'm
    obtain ⟨n, hn, w⟩ := reach_max L free sub (by omega) (i := k-2) (j := j) (by omega)
      (fun l a b => size l (by omega) (by omega)) (fun l a b => quota l (by omega) (by omega))
      (fun l a b => keep l (by omega) (by omega)) xj p'm
    have : max (k - 2 - j + 1) r + 3 ≤ q := by
      rcases max_cases (k - 2 - j + 1) r with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
    exact free x (n+1+1+1) (by omega) (by omega)
      (((w.snoc (sub (k-1) pm) p'p).snoc (sub k vm) pv).snoc xV arc)

/-- **ch_lawU_wide.** CH on smaller vertex sets (`ch`), pairwise disjoint layers, `u ∈ L 0`,
flat `L 1 … L (k-2)`, one wide layer `|L (k-1)| = r + a` (`a + 1 ≤ r`), `r + 3 ≤ q`,
`3 ≤ k < q`, out-degree, heads and BFS predecessor rules on `L 1 … L k`, and
`2r + a + |L k| ≤ q (a + 1)`: `r ≤ |L (k+1)| + a`. -/
theorem ch_lawU_wide {D : CH.Digraph} {V : Finset ℕ} {q r k u a : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (ch : ∀ S : Finset ℕ, S ⊆ V → S.card < V.card → ∀ d, 1 ≤ d → S.Nonempty →
      (∀ v ∈ S, d ≤ (outN D S v).card) → ∃ c ℓ, 1 ≤ ℓ ∧ ℓ * d < S.card + d ∧ Walk D S c c ℓ)
    (ar : a + 1 ≤ r) (rq : r + 3 ≤ q) (k3 : 3 ≤ k) (kq : k < q)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)) (u0 : u ∈ L 0)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i + 1 < k → (L i).card = r) (sizeW : (L (k-1)).card = r + a)
    (slack : 2 * r + a + (L k).card ≤ q * (a + 1))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    r ≤ (L (k+1)).card + a := by
  have keep := noBack_lt (k := k - 1) L free sub (by omega) (by omega)
    (fun i hi => depth i (by omega)) (fun i a b => size i a (by omega))
    (fun i a b => quota i a (by omega)) (fun i a b => step i a (by omega))
  -- (i): arcs out of `L (k-1)` never land below `L (k-2)`
  have lowW := top_back_low (k := k - 1) L free sub (by omega) (by omega)
    (fun i hi => depth i (by omega)) (fun i a b => size i a (by omega))
    (fun i a b => quota i a (by omega)) (fun i a b => step i a (by omega))
    (pred (k-1) (by omega) (by omega))
  -- (ii): arcs out of `L k` never land below `L (k-2)`
  have lowK := top2_back_low L free sub rq k3 kq depth size
    (fun i a b => quota i a (by omega)) (fun i a b => step i a (by omega)) pred
  refine ch_lawU (a := a) L free sub ch k3 ar disj u0 (size (k-2) (by omega) (by omega)) sizeW
    slack (quota (k-2) (by omega) (by omega)) (quota (k-1) (by omega) (by omega))
    (quota k (by omega) le_rfl) ?_ ?_ ?_
  · intro v vm
    have := keep (k-2) (by omega) (by omega) v vm
    rwa [show k - 2 + 1 = k - 1 by omega] at this
  · intro v vm y ym
    obtain ⟨j, jk, yj⟩ := step (k-1) (by omega) (by omega) v vm y ym
    by_cases a1 : j = k - 2
    · exact mem_union_left _ (mem_union_left _ (a1 ▸ yj))
    by_cases a2 : j = k - 1
    · exact mem_union_left _ (mem_union_right _ (a2 ▸ yj))
    by_cases a3 : j = k
    · exact mem_union_right _ (a3 ▸ yj)
    exact absurd (mem_outN.mp ym).2 (lowW v vm j (by omega) y yj)
  · intro v vm y ym
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl v vm y ym
    by_cases a1 : j = k - 2
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (a1 ▸ yj)))
    by_cases a2 : j = k - 1
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (a2 ▸ yj)))
    by_cases a3 : j = k
    · exact mem_union_left _ (mem_union_right _ (a3 ▸ yj))
    by_cases a4 : j = k + 1
    · exact mem_union_right _ (a4 ▸ yj)
    exact absurd (mem_outN.mp ym).2 (lowK v vm j (by omega) y yj)



/-! ## PayExcess11: BA′ for wide runs, and Law U from CH -/

/-- Predecessor chain: a vertex of `L (l + d)` is reached from some vertex of `L l` by a walk of
length `d`. -/
theorem pred_chain {D : CH.Digraph} {V : Finset ℕ} {k : ℕ} (L : ℕ → Finset ℕ)
    (sub : ∀ i, L i ⊆ V)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) (l : ℕ) :
    ∀ d, l + d ≤ k → ∀ z ∈ L (l + d), ∃ p ∈ L l, Walk D V p z d := by
  intro d
  induction d with
  | zero => intro _ z zm; exact ⟨z, by simpa using zm, .refl z⟩
  | succ d ih =>
    intro hd z zm
    obtain ⟨p1, p1m, arc⟩ := pred (l + (d+1)) (by omega) hd z zm
    rw [show l + (d+1) - 1 = l + d by omega] at p1m
    obtain ⟨p, pm, w⟩ := ih (by omega) p1 p1m
    exact ⟨p, pm, w.snoc (sub _ zm) arc⟩

/-- **BA′ for a wide run.** Flat `L 1 … L (m-1)` (width `r`), any widths on `L m … L k`,
BFS predecessors on `L 1 … L k`, `2 ≤ m ≤ k < q`, `r + (k - m) + 2 ≤ q`: no arc from `L i`
(`m ≤ i ≤ k`) lands in `L 0 ∪ … ∪ L (m-2)`. -/
theorem run_back_low {D : CH.Digraph} {V : Finset ℕ} {q r k m u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (m2 : 2 ≤ m) (mk : m ≤ k) (kq : k < q)
    (rq : r + (k - m) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < m → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < m → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < m → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    ∀ i, m ≤ i → i ≤ k → ∀ v ∈ L i, ∀ j, j + 2 ≤ m → ∀ x ∈ L j, ¬ D v x = true := by
  have keep := noBack_lt (k := m) L free sub (by omega) (by omega)
    (fun i hi => depth i (by omega)) size quota step
  intro i mi ik v vm j jm x xj arc
  have xV := sub j xj
  rcases Nat.eq_zero_or_pos j with rfl | jpos
  · have := walk_zero (depth 0 (by omega) x xj)
    subst this
    exact free u (i+1) (by omega) (by omega) ((depth i ik v vm).snoc xV arc)
  · obtain ⟨p, pm, wp⟩ := pred_chain L sub pred (m-1) (i - (m-1)) (by omega) v
      (by rw [show m - 1 + (i - (m-1)) = i by omega]; exact vm)
    obtain ⟨n, hn, wx⟩ := reach_max L free sub (by omega) (i := m-1) (j := j) (by omega)
      (fun l a b => size l (by omega) (by omega)) (fun l a b => quota l (by omega) (by omega))
      (fun l a b => keep l (by omega) (by omega)) xj pm
    have : max (m - 1 - j + 1) r + (i - (m-1)) + 1 ≤ q := by
      rcases max_cases (m - 1 - j + 1) r with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
    exact free x (n + (i - (m-1)) + 1) (by omega) (by omega) ((wx.append wp).snoc xV arc)

/-- CH core: a smaller set with induced minimum out-degree `d ≥ 1` and `|S| ≤ q d` contradicts
`QFree`. -/
theorem ch_core {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (free : QFree D V q)
    (ch : ∀ S : Finset ℕ, S ⊆ V → S.card < V.card → ∀ d, 1 ≤ d → S.Nonempty →
      (∀ v ∈ S, d ≤ (outN D S v).card) → ∃ c ℓ, 1 ≤ ℓ ∧ ℓ * d < S.card + d ∧ Walk D S c c ℓ)
    {S : Finset ℕ} (Ssub : S ⊆ V) (Slt : S.card < V.card) {d : ℕ} (d1 : 1 ≤ d)
    (ne : S.Nonempty) (deg : ∀ v ∈ S, d ≤ (outN D S v).card) (small : S.card ≤ q * d) : False := by
  obtain ⟨c, ℓ, l1, lb, w⟩ := ch S Ssub Slt d d1 ne deg
  have lq : ℓ ≤ q := by
    have h1 : ℓ * d < (q + 1) * d := by rw [add_mul, one_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  exact free c ℓ l1 lq (w.mono Ssub)

/-- **ch_lawU_run.** CH on smaller vertex sets, pairwise disjoint layers, `u ∈ L 0`, flat
`L 1 … L (m-1)`, any widths on the run `L m … L k`, `2 ≤ m ≤ k < q`, `r + (k - m) + 2 ≤ q`,
out-degree, heads and BFS-predecessor rules on `L 1 … L k`. For any `E` with `E + 1 ≤ r` and
`|L (m-1) ∪ … ∪ L k| ≤ q (E + 1)`: `r ≤ |L (k+1)| + E`. -/
theorem ch_lawU_run {D : CH.Digraph} {V : Finset ℕ} {q r k m u E : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (ch : ∀ S : Finset ℕ, S ⊆ V → S.card < V.card → ∀ d, 1 ≤ d → S.Nonempty →
      (∀ v ∈ S, d ≤ (outN D S v).card) → ∃ c ℓ, 1 ≤ ℓ ∧ ℓ * d < S.card + d ∧ Walk D S c c ℓ)
    (m2 : 2 ≤ m) (mk : m ≤ k) (kq : k < q) (rq : r + (k - m) + 2 ≤ q) (Er : E + 1 ≤ r)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)) (u0 : u ∈ L 0)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < m → (L i).card = r)
    (slack : ((Icc (m-1) k).biUnion L).card ≤ q * (E + 1))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i-1), D p z = true) :
    r ≤ (L (k+1)).card + E := by
  classical
  by_contra hlt
  push Not at hlt
  set S := (Icc (m-1) k).biUnion L with hS
  have memS : ∀ y j, m - 1 ≤ j → j ≤ k → y ∈ L j → y ∈ S := fun y j a b h =>
    mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨a, b⟩, h⟩
  have Ssub : S ⊆ V := by
    intro y ym
    obtain ⟨j, -, yj⟩ := mem_biUnion.mp ym
    exact sub j yj
  have uS : u ∉ S := by
    intro h
    obtain ⟨j, jm, yj⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (disj 0 j (by have := (mem_Icc.mp jm).1; omega)) u0 yj
  have Slt : S.card < V.card :=
    card_lt_card ((ssubset_iff_of_subset Ssub).mpr ⟨u, sub 0 u0, uS⟩)
  have keep := noBack_lt (k := m) L free sub (by omega) (by omega)
    (fun i hi => depth i (by omega)) size (fun i a b => quota i a (by omega))
    (fun i a b => step i a (by omega))
  have low := run_back_low L free sub m2 mk kq rq depth size
    (fun i a b => quota i a (by omega)) (fun i a b => step i a (by omega)) pred
  -- heads of a vertex of `L i`, `m - 1 ≤ i ≤ k`, lie in `S ∪ L (k+1)`
  have heads : ∀ i, m - 1 ≤ i → i ≤ k → ∀ v ∈ L i, outN D V v ⊆ S ∪ L (k+1) := by
    intro i mi ik v vm y ym
    by_cases hi : i = m - 1
    · subst hi
      rcases mem_union.mp (keep (m-1) (by omega) (by omega) v vm ym) with h1 | h1
      · exact mem_union_left _ (memS y (m-1) le_rfl (by omega) h1)
      · exact mem_union_left _ (memS y (m-1+1) (by omega) (by omega) h1)
    · obtain ⟨j, ji, yj⟩ := step i (by omega) ik v vm y ym
      by_cases jk : j = k + 1
      · exact mem_union_right _ (jk ▸ yj)
      by_cases jl : j + 2 ≤ m
      · exact absurd (mem_outN.mp ym).2 (low i (by omega) ik v vm j jl y yj)
      · exact mem_union_left _ (memS y j (by omega) (by omega) yj)
  have deg : ∀ v ∈ S, E + 1 ≤ (outN D S v).card := by
    intro v vm
    obtain ⟨i, im, vi⟩ := mem_biUnion.mp vm
    obtain ⟨i1, i2⟩ := mem_Icc.mp im
    have sp := outN_split (heads i i1 i2 v vi)
    have := (quota i (by omega) i2 v vi).trans ((card_le_card sp).trans (card_union_le _ _))
    by_cases ik : i = k
    · omega
    · -- below the top, no head reaches `L (k+1)`
      have sp2 : outN D V v ⊆ outN D S v := by
        intro y ym
        rcases mem_union.mp (sp ym) with h1 | h1
        · exact h1
        · exfalso
          by_cases hi : i = m - 1
          · subst hi
            rcases mem_union.mp (keep (m-1) (by omega) (by omega) v vi ym) with h2 | h2
            · exact disjoint_left.mp (disj (m-1) (k+1) (by omega)) h2 h1
            · exact disjoint_left.mp (disj (m-1+1) (k+1) (by omega)) h2 h1
          · obtain ⟨j, ji, yj⟩ := step i (by omega) i2 v vi y ym
            exact disjoint_left.mp (disj j (k+1) (by omega)) yj h1
      have := (quota i (by omega) i2 v vi).trans (card_le_card sp2)
      omega
  have ne : S.Nonempty := by
    obtain ⟨x, xm⟩ := card_pos.mp (by rw [size (m-1) (by omega) (by omega)]; omega :
      0 < (L (m-1)).card)
    exact ⟨x, memS x (m-1) le_rfl (by omega) xm⟩
  exact ch_core free ch Ssub Slt (by omega) ne deg slack



/-! ## PayExcess12: out-regularisation -/

/-- A walk for a sub-relation is a walk for the relation. -/
theorem walk_of_sub {D D' : CH.Digraph} {V : Finset ℕ} (h : ∀ a b, D' a b = true → D a b = true)
    {a b m : ℕ} (w : Walk D' V a b m) : Walk D V a b m := by
  induction w with
  | refl a => exact .refl a
  | step hb hab _ ih => exact .step hb (h _ _ hab) ih

/-- **Out-regularisation.** If `D` is `q`-free on `V` with out-degree `≥ r` on `V`, some
sub-relation `D'` is `q`-free on `V` with out-degree exactly `r` on `V`. -/
theorem exists_out_regular {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} (free : QFree D V q)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    ∃ D' : CH.Digraph, (∀ a b, D' a b = true → D a b = true) ∧ QFree D' V q ∧
      ∀ v ∈ V, (outN D' V v).card = r := by
  classical
  have hT : ∀ v, ∃ T : Finset ℕ, T ⊆ outN D V v ∧ (v ∈ V → T.card = r) := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (deg v hv)
      exact ⟨T, hT, fun _ => hc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hv⟩
  choose T hTs hTc using hT
  refine ⟨fun a b => decide (b ∈ T a), ?_, ?_, ?_⟩
  · intro a b h
    exact (mem_outN.mp (hTs a (of_decide_eq_true h))).2
  · intro a ℓ h1 h2 w
    exact free a ℓ h1 h2 (walk_of_sub (fun x y h => (mem_outN.mp (hTs x (of_decide_eq_true h))).2) w)
  · intro v vm
    have : outN (fun a b => decide (b ∈ T a)) V v = T v := by
      ext z
      simp only [mem_outN, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨(mem_outN.mp (hTs v h)).1, h⟩⟩
    rw [this, hTc v vm]



/-! ## PayExcess13: clean vertex at slack ≥ 1, modulo deep-only tails -/

/-- **Deep-tail reduction.** Flat `L 1 … L (k-1)`, `3 ≤ r < q`, `2 ≤ k < q`, `|L k| ≤ q`,
`L (k-1)` and `L k` disjoint. If every vertex of `L k` that is not clean has a head in
`L (k-1) ∪ L k`, some `z ∈ L k` is clean. -/
theorem cv_no_deep {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r < q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (nodeep : ∀ b ∈ L k, ¬ outN D V b ⊆ L (k+1) → ∃ y ∈ outN D V b, y ∈ L (k-1) ∪ L k) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_contra hno
  push Not at hno
  have keep := noBack_lt L free sub rq kq depth size quota step
  have Wsub : L (k-1) ∪ L k ⊆ V := union_subset (sub _) (sub _)
  refine local_cv disj (free.mono_set Wsub) r3 rq.le (size (k-1) (by omega) (by omega))
    narrow ?_ ?_
  · intro a am
    have ka := keep (k-1) (by omega) (by omega) a am
    rw [show k - 1 + 1 = k by omega] at ka
    refine (quota (k-1) (by omega) (by omega) a am).trans (card_le_card ?_)
    intro z zm
    exact mem_outN.mpr ⟨ka zm, (mem_outN.mp zm).2⟩
  · intro b bm
    obtain ⟨y, ym, yW⟩ := nodeep b bm (hno b bm)
    exact ⟨y, mem_outN.mpr ⟨yW, (mem_outN.mp ym).2⟩⟩

/-- **Rigidity of a deep tail.** If `b → x` and `p → b`, then `x` does not reach `p` within
`q - 2` steps. -/
theorem deep_rigid {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (free : QFree D V q)
    {x p b : ℕ} (bV : b ∈ V) (xV : x ∈ V) (pb : D p b = true) (bx : D b x = true) :
    ¬ ∃ n, n + 2 ≤ q ∧ Walk D V x p n := by
  rintro ⟨n, hn, w⟩
  exact free x (n+1+1) (by omega) (by omega) ((w.snoc bV pb).snoc xV bx)


/-! ## PayExcess13: local clean-vertex lemma with defects (LCV_β, β ≤ r - 1) -/

theorem local_cvb {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (hA : A.card = r) (hB : B.card + 1 ≤ q) (b : ℕ → ℕ)
    (hβ : ∑ a ∈ A, b a + 1 ≤ r)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card + b a)
    (degB : ∀ x ∈ B, (outN D (A ∪ B) x).Nonempty) : False := by
  classical
  have hWc : (A ∪ B).card = r + B.card := by rw [card_union_of_disjoint disj, hA]
  have nosink : ∀ v ∈ A ∪ B, ∃ z ∈ A ∪ B, D v z = true := by
    intro v vm
    rcases mem_union.mp vm with h | h
    · have bv : b v ≤ ∑ a ∈ A, b a := single_le_sum (fun _ _ => Nat.zero_le _) h
      obtain ⟨z, zm⟩ := card_pos.mp (by have := degA v h; omega : 0 < (outN D (A ∪ B) v).card)
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
    · obtain ⟨z, zm⟩ := degB v h
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
  have hne : (A ∪ B).Nonempty := by
    obtain ⟨a, am⟩ := card_pos.mp (by omega : 0 < A.card)
    exact ⟨a, mem_union_left _ am⟩
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g := by
    by_contra hno
    have fr : QFree D (A ∪ B) (A ∪ B).card := fun a ℓ h1 _ w => hno ⟨ℓ, a, h1, w⟩
    obtain ⟨t, tm, ht⟩ := exists_sink fr hne le_rfl
    obtain ⟨z, zm, hz⟩ := nosink t tm
    exact ht z zm hz
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk D (A ∪ B) c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) wc
  have g2 : 2 ≤ g := by omega
  obtain ⟨f, f0, fg, hf⟩ := wc.toFun
  set F : ℕ → ℕ := fun n => f (n % g) with hFdef
  have per : ∀ n, F (n + g) = F n := by intro n; simp [hFdef, Nat.add_mod_right]
  have arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true := by
    intro n
    have hlt : n % g < g := Nat.mod_lt _ (by omega)
    have h1 : (n + 1) % g = (n % g + 1) % g := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega)]
    by_cases h : n % g + 1 < g
    · have e : (n + 1) % g = n % g + 1 := by rw [h1, Nat.mod_eq_of_lt h]
      simp only [hFdef, e]
      exact hf (n % g) hlt
    · have e1 : n % g + 1 = g := by omega
      have e : (n + 1) % g = 0 := by rw [h1, e1, Nat.mod_self]
      simp only [hFdef, e]
      have := hf (n % g) hlt
      rw [e1, fg, ← f0] at this
      exact this
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  have memF : ∀ n, F n ∈ A ∪ B := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have Feq := fun {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) =>
    F_eq arcF minw per g2 e hx hy
  -- the cycle `C`
  set C := (range g).image F with hC
  have Csub : C ⊆ A ∪ B := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  have memC : ∀ w, w ∈ C ↔ ∃ j, j < g ∧ F j = w := by
    intro w; simp [hC, mem_image, mem_range]
  have Ccard : C.card = g := by
    rw [hC, card_image_of_injOn, card_range]
    intro x hx y hy e
    have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
    rcases Feq e (by omega) (by omega) with h | h | h <;> omega
  set O := (A ∪ B) \ C with hO
  have Ocard : O.card + g = r + B.card := by
    rw [hO, card_sdiff_of_subset Csub, Ccard]; have := card_le_card Csub; omega
  -- the cycle meets `A`
  have meetA : ∃ a ∈ A, a ∈ C := by
    by_contra h
    push Not at h
    have : C ⊆ B := by
      intro w wm
      rcases mem_union.mp (Csub wm) with h1 | h1
      · exact absurd wm (h w h1)
      · exact h1
    have := card_le_card this
    omega
  -- `|O| + 2 ≤ r`, and the cycle splits `A` into `A ∩ C` and `A ∩ O`
  have Osmall : O.card + 2 ≤ r := by omega
  have Osub : O ⊆ A ∪ B := sdiff_subset
  have COdisj : Disjoint C O := by
    rw [hO]; exact disjoint_sdiff
  have Asplit : (A ∩ C).card + (A ∩ O).card = r := by
    have h1 := card_inter_add_card_sdiff A C
    have h2 : A \ C = A ∩ O := by
      ext y; simp only [mem_sdiff, mem_inter, hO, mem_union]; tauto
    rw [← h2]; omega
  have AOle : (A ∩ O).card ≤ O.card := card_le_card inter_subset_right
  -- the two-step law
  have two : ∀ i, i < g → ∀ x ∈ A ∪ B, D (F i) x = true → ∀ w ∈ outN D (A ∪ B) x, w ∈ C →
      ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ F (i + d) = w := by
    intro i ig x xW ax w wo wC
    exact F_reach arcF minw per ig ((memC w).mp wC)
      (.step xW ax (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w))) (by omega)
  -- `Y0`: vertices of `A ∩ O` with small defect; each has `≥ 3` heads on the cycle
  set Y0 := (A ∩ O).filter (fun y => b y + O.card + 2 ≤ r) with hY0
  have Y0sub : Y0 ⊆ A ∩ O := filter_subset _ _
  have noA : ∀ a ∈ A ∩ C, ∀ y ∈ Y0, ¬ D a y = true := by
    intro a am y ym ay
    obtain ⟨i, ig, rfl⟩ := (memC _).mp (mem_inter.mp am).2
    obtain ⟨yAO, yb⟩ := mem_filter.mp ym
    have yb' : b y + O.card + 2 ≤ r := yb
    have yA := (mem_inter.mp yAO).1
    have yO := (mem_inter.mp yAO).2
    have noloop : ¬ D y y = true := fun h =>
      free y 1 le_rfl (by omega) (.step (Osub yO) h (.refl y))
    have inO : outN D (A ∪ B) y \ C ⊆ O.erase y := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
      refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩⟩
      rintro rfl; exact noloop (mem_outN.mp wo).2
    have c2 := card_le_card inO
    rw [card_erase_of_mem yO] at c2
    have sp := card_inter_add_card_sdiff (outN D (A ∪ B) y) C
    have dy : r ≤ (outN D (A ∪ B) y).card + b y := degA y yA
    have c2' : (outN D (A ∪ B) y \ C).card ≤ O.card - 1 := c2
    have Opos : 1 ≤ O.card := card_pos.mpr ⟨y, yO⟩
    obtain ⟨w1, w1m, w2, w2m, w3, w3m, h12, h13, h23⟩ :=
      two_lt_card.mp (show 2 < (outN D (A ∪ B) y ∩ C).card by omega)
    obtain ⟨d1, a1, b1, e1⟩ :=
      two i ig y (Osub yO) ay w1 (mem_inter.mp w1m).1 (mem_inter.mp w1m).2
    obtain ⟨d2, a2, b2, e2⟩ :=
      two i ig y (Osub yO) ay w2 (mem_inter.mp w2m).1 (mem_inter.mp w2m).2
    obtain ⟨d3, a3, b3, e3⟩ :=
      two i ig y (Osub yO) ay w3 (mem_inter.mp w3m).1 (mem_inter.mp w3m).2
    rcases (show d1 = d2 ∨ d1 = d3 ∨ d2 = d3 by omega) with h | h | h
    · exact h12 (e1.symm.trans (h ▸ e2))
    · exact h13 (e1.symm.trans (h ▸ e3))
    · exact h23 (e2.symm.trans (h ▸ e3))
  -- defect lower bounds
  have bC : ∀ a ∈ A ∩ C, r + Y0.card ≤ b a + O.card + 1 := by
    intro a am
    obtain ⟨i, ig, rfl⟩ := (memC _).mp (mem_inter.mp am).2
    have one : outN D (A ∪ B) (F i) ∩ C ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig ((memC w).mp wC)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    have c1 := (card_le_card one).trans (card_singleton _).le
    have split := card_inter_add_card_sdiff (outN D (A ∪ B) (F i)) C
    have sd : outN D (A ∪ B) (F i) \ C ⊆ O \ Y0 := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩, fun wy => ?_⟩
      exact noA (F i) am w wy (mem_outN.mp wo).2
    have c3 := card_le_card sd
    rw [card_sdiff_of_subset (Y0sub.trans inter_subset_right)] at c3
    have := degA (F i) (mem_inter.mp am).1
    have := card_le_card (Y0sub.trans inter_subset_right)
    omega
  have bO : ∀ y ∈ (A ∩ O) \ Y0, r ≤ b y + O.card + 1 := by
    intro y ym
    obtain ⟨yAO, yY⟩ := mem_sdiff.mp ym
    by_contra h
    exact yY (mem_filter.mpr ⟨yAO, by omega⟩)
  -- sum the defects
  obtain ⟨a0, a0A, a0C⟩ := meetA
  set δ := r - (O.card + 2) + 1 with hδ
  have S1 : (A ∩ C).card * (δ + Y0.card) ≤ ∑ a ∈ A ∩ C, b a := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun a am => by have := bC a am; omega)
  have S2 : ((A ∩ O) \ Y0).card * δ ≤ ∑ y ∈ (A ∩ O) \ Y0, b y := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun y ym => by have := bO y ym; omega)
  have S2' : ∑ y ∈ (A ∩ O) \ Y0, b y ≤ ∑ y ∈ A ∩ O, b y :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have Ssplit : ∑ a ∈ A ∩ C, b a + ∑ y ∈ A ∩ O, b y ≤ ∑ a ∈ A, b a := by
    rw [← sum_union (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right COdisj))]
    exact sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_left inter_subset_left)
      (fun _ _ _ => Nat.zero_le _)
  have cY : ((A ∩ O) \ Y0).card + Y0.card = (A ∩ O).card := card_sdiff_add_card_eq_card Y0sub
  -- `|A ∩ C| ≥ δ`, so the defects total at least `δ r ≥ r`
  have pδ : δ ≤ (A ∩ C).card := by omega
  have key : δ * r ≤ (A ∩ C).card * (δ + Y0.card) + ((A ∩ O) \ Y0).card * δ := by
    have h2 : δ * Y0.card ≤ (A ∩ C).card * Y0.card := Nat.mul_le_mul_right _ pδ
    have h3 : δ * r = δ * (A ∩ C).card + δ * ((A ∩ O) \ Y0).card + δ * Y0.card := by
      rw [← Asplit, ← cY]; ring
    rw [h3]; nlinarith
  have δ1 : 1 ≤ δ := by omega
  have : r ≤ δ * r := Nat.le_mul_of_pos_left r δ1
  omega


/-- **CV with deep-only tails.** Flat `L 1 … L (k-1)`, `3 ≤ r < q`, `2 ≤ k < q`, `|L k| ≤ q`,
`L (k-1)`, `L k` disjoint. Let `T ⊆ L k` be the vertices with no head in `L (k-1) ∪ L k`. If the
arcs from `L (k-1)` into `T` number at most `r - 1`, and every vertex of `L k \ T` that is not
clean has a head in `L (k-1) ∪ (L k \ T)`, then `L k` has a clean vertex. -/
theorem cv_deep {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r < q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (T : Finset ℕ) (hT : T = (L k).filter (fun z => ∀ y ∈ outN D V z, y ∉ L (k-1) ∪ L k))
    (hdef : ∑ a ∈ L (k-1), (outN D V a ∩ T).card + 1 ≤ r)
    (hin : ∀ z ∈ L k \ T, ¬ outN D V z ⊆ L (k+1) →
      ∃ y ∈ outN D V z, y ∈ L (k-1) ∪ (L k \ T)) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_contra hno
  push Not at hno
  have keep := noBack_lt L free sub rq kq depth size quota step
  have Tsub : T ⊆ L k := by rw [hT]; exact filter_subset _ _
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · -- no deep-only tail: `cv_no_deep`
    refine absurd (cv_no_deep L free sub r3 rq k2 kq depth size narrow disj quota step ?_) ?_
    · intro b bm _
      have bT : b ∉ T := by rw [hTe]; exact notMem_empty b
      rw [hT] at bT
      simp only [mem_filter, not_and, not_forall, not_not] at bT
      obtain ⟨y, ym, yW⟩ := bT bm
      exact ⟨y, ym, yW⟩
    · push Not; exact hno
  · have Bsub : L k \ T ⊆ L k := sdiff_subset
    have hB : (L k \ T).card + 1 ≤ q := by
      have := card_sdiff_add_card_eq_card Tsub
      have := card_pos.mpr hTne
      omega
    have disj' : Disjoint (L (k-1)) (L k \ T) := disjoint_of_subset_right Bsub disj
    have Wsub : L (k-1) ∪ (L k \ T) ⊆ V := union_subset (sub _) (Bsub.trans (sub _))
    refine local_cvb disj' (free.mono_set Wsub) (size (k-1) (by omega) (by omega)) hB
      (fun a => (outN D V a ∩ T).card) hdef ?_ ?_
    · intro a am
      have ka := keep (k-1) (by omega) (by omega) a am
      rw [show k - 1 + 1 = k by omega] at ka
      have sp : outN D V a ⊆ outN D (L (k-1) ∪ (L k \ T)) a ∪ (outN D V a ∩ T) := by
        intro y ym
        by_cases yT : y ∈ T
        · exact mem_union_right _ (mem_inter.mpr ⟨ym, yT⟩)
        · refine mem_union_left _ (mem_outN.mpr ⟨?_, (mem_outN.mp ym).2⟩)
          rcases mem_union.mp (ka ym) with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yT⟩)
      exact (quota (k-1) (by omega) (by omega) a am).trans
        ((card_le_card sp).trans (card_union_le _ _))
    · intro z zm
      obtain ⟨y, ym, yW⟩ := hin z zm (hno z (Bsub zm))
      exact ⟨y, mem_outN.mpr ⟨yW, (mem_outN.mp ym).2⟩⟩


/-- **CV via closed tail sets.** Flat `L 1 … L (k-1)`, `3 ≤ r < q`, `2 ≤ k < q`, `|L k| ≤ q`,
`L (k-1)`, `L k` disjoint. Call `T ⊆ L k` *closed* if no vertex of `T` is clean and every head of
a vertex of `T` lies outside `L (k-1) ∪ (L k \ T)`. If every closed `T` receives at most `r - 1`
arcs from `L (k-1)`, then `L k` has a clean vertex. -/
theorem cv_closed {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r < q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (H1 : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) →
      ∑ a ∈ L (k-1), (outN D V a ∩ T).card + 1 ≤ r) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_contra hno
  push Not at hno
  -- a closed set of maximal size
  let P : Finset ℕ → Prop := fun T => (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) ∧
    (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T))
  have hne : ((L k).powerset.filter P).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp [P], by simp [P]⟩⟩
  obtain ⟨T, Tm, Tmax⟩ := exists_max_image ((L k).powerset.filter P) Finset.card hne
  obtain ⟨Tp, TP⟩ := mem_filter.mp Tm
  have Tsub : T ⊆ L k := mem_powerset.mp Tp
  have keep := noBack_lt L free sub rq kq depth size quota step
  have Bsub : L k \ T ⊆ L k := sdiff_subset
  -- (H2) by maximality
  have H2 : ∀ z ∈ L k \ T, ∃ y ∈ outN D V z, y ∈ L (k-1) ∪ (L k \ T) := by
    intro z zm
    obtain ⟨zk, zT⟩ := mem_sdiff.mp zm
    by_contra h
    push Not at h
    have PT' : P (insert z T) := by
      refine ⟨?_, ?_⟩
      · intro t tm
        rcases mem_insert.mp tm with rfl | tm
        · exact hno t zk
        · exact TP.1 t tm
      · intro t tm y ym yW
        rcases mem_union.mp yW with h1 | h1
        · rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_left _ h1)
          · exact TP.2 t tm y ym (mem_union_left _ h1)
        · obtain ⟨yk, yzT⟩ := mem_sdiff.mp h1
          have yT : y ∉ T := fun h' => yzT (mem_insert_of_mem h')
          have yz : y ≠ z := fun h' => yzT (h' ▸ mem_insert_self _ _)
          rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
          · exact TP.2 t tm y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
    have := Tmax (insert z T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset zk Tsub), PT'⟩)
    rw [card_insert_of_notMem zT] at this
    omega
  have hdef := H1 T Tsub TP.1 TP.2
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine absurd (cv_no_deep L free sub r3 rq k2 kq depth size narrow disj quota step ?_) ?_
    · intro b bm _
      obtain ⟨y, ym, yW⟩ := H2 b (by rw [hTe, sdiff_empty]; exact bm)
      rw [hTe, sdiff_empty] at yW
      exact ⟨y, ym, yW⟩
    · push Not; exact hno
  · have hB : (L k \ T).card + 1 ≤ q := by
      have := card_sdiff_add_card_eq_card Tsub
      have := card_pos.mpr hTne
      omega
    have disj' : Disjoint (L (k-1)) (L k \ T) := disjoint_of_subset_right Bsub disj
    have Wsub : L (k-1) ∪ (L k \ T) ⊆ V := union_subset (sub _) (Bsub.trans (sub _))
    refine local_cvb disj' (free.mono_set Wsub) (size (k-1) (by omega) (by omega)) hB
      (fun a => (outN D V a ∩ T).card) hdef ?_ ?_
    · intro a am
      have ka := keep (k-1) (by omega) (by omega) a am
      rw [show k - 1 + 1 = k by omega] at ka
      have sp : outN D V a ⊆ outN D (L (k-1) ∪ (L k \ T)) a ∪ (outN D V a ∩ T) := by
        intro y ym
        by_cases yT : y ∈ T
        · exact mem_union_right _ (mem_inter.mpr ⟨ym, yT⟩)
        · refine mem_union_left _ (mem_outN.mpr ⟨?_, (mem_outN.mp ym).2⟩)
          rcases mem_union.mp (ka ym) with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yT⟩)
      exact (quota (k-1) (by omega) (by omega) a am).trans
        ((card_le_card sp).trans (card_union_le _ _))
    · intro z zm
      obtain ⟨y, ym, yW⟩ := H2 z zm
      exact ⟨y, mem_outN.mpr ⟨yW, (mem_outN.mp ym).2⟩⟩


/-- **Forward walks through a flat block.** Flat forward-closed `L 1 … L (k-1)`: every vertex of
`L j` (`1 ≤ j`) has a forward walk of length `d` into `L (j + d)` whenever `j + d ≤ k - 1`. -/
theorem forward_walk {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (q1 : 1 ≤ q) (r1 : 1 ≤ r)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    {j : ℕ} (j1 : 1 ≤ j) :
    ∀ d, j + d ≤ k - 1 → ∀ x ∈ L j, ∃ y ∈ L (j + d), Walk D V x y d := by
  classical
  intro d
  induction d with
  | zero => intro _ x xm; exact ⟨x, by simpa using xm, .refl x⟩
  | succ d ih =>
    intro hd x xm
    obtain ⟨y, ym, w⟩ := ih (by omega) x xm
    -- `y` has a head in the next layer
    have hy : ∃ z ∈ outN D V y, z ∈ L (j + d + 1) := by
      by_contra h
      push Not at h
      have sub : outN D V y ⊆ (L (j + d)).erase y := by
        intro z zm
        rcases mem_union.mp (keep (j+d) (by omega) (by omega) y ym zm) with h1 | h1
        · refine mem_erase.mpr ⟨?_, h1⟩
          rintro rfl
          exact free z 1 le_rfl q1 (.step (mem_outN.mp zm).1 (mem_outN.mp zm).2 (.refl z))
        · exact absurd h1 (h z zm)
      have := card_le_card sub
      rw [card_erase_of_mem ym, size (j+d) (by omega) (by omega)] at this
      have := quota (j+d) (by omega) (by omega) y ym
      omega
    obtain ⟨z, zm, zl⟩ := hy
    exact ⟨z, by simpa [Nat.add_assoc] using zl, w.snoc (mem_outN.mp zm).1 (mem_outN.mp zm).2⟩

/-- **CV at slack ≥ 1, small closed sets.** Flat `L 1 … L (k-1)`, `3 ≤ r < q`, `2 ≤ k < q`,
`|L k| ≤ q`, `L (k-1)`, `L k` disjoint, heads of `L k` in `L 0 … L (k+1)`. If every closed set of
non-clean vertices of `L k` has at most one element, `L k` has a clean vertex. -/
theorem cv_s1 {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r < q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (Tsmall : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) → T.card ≤ 1) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  have step' : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j :=
    fun i a b => step i a b.le
  have keep := noBack_lt L free sub rq kq depth size quota step'
  refine cv_closed L free sub r3 rq k2 kq depth size narrow disj quota step' ?_
  intro T Tsub Tnc Tcl
  rcases Finset.card_le_one_iff_subset_singleton.mp (Tsmall T Tsub Tnc Tcl) with ⟨t, hTt⟩
  rcases (subset_singleton_iff.mp hTt) with hT | hT
  · subst hT; simp; omega
  · subst hT
    have tk := Tsub (mem_singleton_self t)
    -- a deep head `x` of `t`
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc t (mem_singleton_self t))
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl t tk y ym
    have yW := Tcl t (mem_singleton_self t) y ym
    have jlow : j + 2 ≤ k := by
      by_contra h
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · have : y ≠ t := by
          rintro rfl
          exact free y 1 le_rfl (by omega) (.step (mem_outN.mp ym).1 (mem_outN.mp ym).2 (.refl y))
        exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, by simpa using this⟩))
      · exact yn (h1 ▸ yj)
    -- some `a₀ ∈ L (k-1)` is reached from `y` within `q - 2`
    obtain ⟨a0, a0m, n, hn, w⟩ : ∃ a0 ∈ L (k-1), ∃ n, n + 2 ≤ q ∧ Walk D V y a0 n := by
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · have := walk_zero (depth 0 (by omega) y yj)
        subst this
        obtain ⟨a0, a0m⟩ := card_pos.mp (by rw [size (k-1) (by omega) (by omega)]; omega :
          0 < (L (k-1)).card)
        exact ⟨a0, a0m, k-1, by omega, depth (k-1) (by omega) a0 a0m⟩
      · obtain ⟨a0, a0m, w⟩ := forward_walk L free (by omega) (by omega) size quota keep jpos (k-1-j)
          (by omega) y yj
        rw [show j + (k - 1 - j) = k - 1 by omega] at a0m
        exact ⟨a0, a0m, k-1-j, by omega, w⟩
    have na0 : ¬ D a0 t = true := fun h =>
      deep_rigid free (sub k tk) (mem_outN.mp ym).1 h (mem_outN.mp ym).2 ⟨n, hn, w⟩
    -- count
    have f1 : ∀ a ∈ (L (k-1)).erase a0, (outN D V a ∩ {t}).card ≤ 1 :=
      fun a _ => (card_le_card inter_subset_right).trans (card_singleton t).le
    have f0 : (outN D V a0 ∩ {t}).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z zm
      obtain ⟨zo, zt⟩ := mem_inter.mp zm
      rw [mem_singleton.mp zt] at zo
      exact na0 (mem_outN.mp zo).2
    rw [← sum_erase_add _ _ a0m, f0]
    have := sum_le_card_nsmul _ _ _ f1
    rw [smul_eq_mul, mul_one, card_erase_of_mem a0m, size (k-1) (by omega) (by omega)] at this
    omega


/-- **No closed tail sets at slack ≥ 2.** Flat `L 1 … L (k-1)`, `r + 2 ≤ q`, `2 ≤ k < q`,
`|L k| ≤ q`, BFS predecessors on `L k`: every closed set of non-clean vertices of `L k` is
empty. (A sink of `G[T]` would need a deep head, which `top_back_low` forbids.) -/
theorem tclosed_empty {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r + 2 ≤ q) (k2 : 2 ≤ k) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) : T = ∅ := by
  classical
  by_contra hne
  have low := top_back_low L free sub rq kq depth size quota (fun i a b => step i a b.le) pred
  obtain ⟨s, sm, ss⟩ := exists_sink (free.mono_set (Tsub.trans (sub k)))
    (nonempty_iff_ne_empty.mpr hne) ((card_le_card Tsub).trans narrow)
  obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc s sm)
  obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl s (Tsub sm) y ym
  have yW := Tcl s sm y ym
  have arc := (mem_outN.mp ym).2
  by_cases a1 : j = k + 1
  · exact yn (a1 ▸ yj)
  by_cases a2 : j = k
  · subst a2
    by_cases yT : y ∈ T
    · exact ss y yT arc
    · exact yW (mem_union_right _ (mem_sdiff.mpr ⟨yj, yT⟩))
  by_cases a3 : j = k - 1
  · exact yW (mem_union_left _ (a3 ▸ yj))
  exact low s (Tsub sm) j (by omega) y yj arc


/-- **Tight set (TS).** Flat forward-closed block `L j … L (k-1)` (width `r`, out-degree `≥ r`),
`1 ≤ r ≤ q`, `j + 2 ≤ k`, `k - j + 1 ≤ r`. From `x ∈ L j`, all but at most one vertex of `L (k-1)`
are reached within `r - 1` steps. -/
theorem tight_set {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (kj : k - j + 1 ≤ r)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    {x : ℕ} (xm : x ∈ L j) :
    ∃ M ⊆ L (k-1), M.card ≤ 1 ∧ ∀ p ∈ L (k-1), p ∉ M → ∃ n, n ≤ r - 1 ∧ Walk D V x p n := by
  classical
  set t := k - 1 - j with ht
  have t1 : 1 ≤ t := by omega
  have ranks : ∀ l, ∃ h : ℕ → ℕ, l < t →
      ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h a < h w := by
    intro l
    by_cases hl : l < t
    · obtain ⟨h, hh⟩ := exists_rank (L (j + l)) (free.mono_set (sub _))
        (by rw [size (j+l) (by omega) (by omega)]; exact rq)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hl' => absurd hl' hl⟩
  choose h hh using ranks
  have F : Flat D V (fun l => L (j + l)) h r t (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i hi => ?_, fun i hi a am w wm arc => hh i hi a am w wm arc,
      fun i hi v vm => ?_, fun i hi v vm => ?_⟩
    · show (L (j + i)).card ≤ r + 0
      rw [size (j+i) (by omega) (by omega)]; omega
    · show r ≤ _ + 0
      have := quota (j+i) (by omega) (by omega) v vm
      omega
    · show outN D V v ⊆ L (j + i) ∪ L (j + (i + 1))
      rw [show j + (i + 1) = j + i + 1 by omega]
      exact keep (j+i) (by omega) (by omega) v vm
  -- the FL invariant with no slack, up to layer `k - 2`
  have inv : ∀ i, i < t → Good D V (fun l => L (j + l)) h r x i 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨x, by simpa using xm, ⟨0, le_rfl, .refl x⟩, ?_⟩)
      have := above_card_lt (h := h 0) (X := L (j + 0)) (by simpa using xm)
      rw [size (j+0) (by omega) (by omega)] at this
      omega
    | succ i ih =>
      intro hi
      exact (F.good_step (by omega) (ih (by omega))).mono (by simp)
  set i0 := t - 1 with hi0
  have i0t : i0 < t := by omega
  have Lk2 : j + i0 = k - 2 := by omega
  have Lk1 : j + (i0 + 1) = k - 1 := by omega
  -- a vertex of `L (k-2)` reached within `r - 2` with at most one in-layer head
  obtain ⟨z, zm, nz, cz⟩ : ∃ z ∈ L (j + i0), Near D V x (r - 2) z ∧
      (outN D V z ∩ L (j + i0)).card ≤ 1 := by
    rcases inv i0 i0t with g | ⟨x', xm', n', c⟩ | ⟨x', xm', n', c⟩
    · exact absurd g (by omega)
    · rcases F.iterate i0t xm' n' (r - 2 - i0) with ⟨z, zm, nz, cz⟩ | ⟨z, zm, nz, cz⟩
      · dsimp only at c cz zm ⊢
        exact ⟨z, zm, nz.mono (by omega), by omega⟩
      · dsimp only at c cz zm ⊢
        exact ⟨z, zm, nz.mono (by omega), by omega⟩
    · have := F.in_le i0t xm'
      dsimp only at c this xm' ⊢
      exact ⟨x', xm', n'.mono (by omega), by omega⟩
  have sp := F.split i0t zm
  try dsimp only at sp
  rw [Lk1] at sp
  refine ⟨L (k-1) \ (outN D V z ∩ L (k-1)), sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset inter_subset_right, size (k-1) (by omega) le_rfl]
    omega
  · intro p pm pM
    have pz : p ∈ outN D V z := by
      by_contra h'
      exact pM (mem_sdiff.mpr ⟨pm, fun h2 => h' (mem_inter.mp h2).1⟩)
    obtain ⟨n, hn, w⟩ := nz.next pz
    exact ⟨n, by omega, w⟩


/-! ## Tsmall: closed tail sets have at most one element (claude, 29 Nov) -/

/-- **Rigid reach.** Flat forward-closed block `L j … L (k-1)` (width `r`, out-degree `≥ r`),
`1 ≤ r ≤ q`, `j + 2 ≤ k`, `k - j + 1 ≤ r`. If `x ∈ L j` reaches `p ∈ L (k-1)` by no walk of length
`≤ r - 1`, then `x` reaches every other vertex of `L (k-1)` within `k - 1 - j` steps. -/
theorem rigid_reach {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (kj : k - j + 1 ≤ r)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k-1))
    (far : ¬ ∃ n, n ≤ r - 1 ∧ Walk D V x p n) :
    ∀ a ∈ L (k-1), a ≠ p → ∃ n, n ≤ k - 1 - j ∧ Walk D V x a n := by
  classical
  set t := k - 1 - j with ht
  have t1 : 1 ≤ t := by omega
  have ranks : ∀ l, ∃ h : ℕ → ℕ, l < t →
      ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h a < h w := by
    intro l
    by_cases hl : l < t
    · obtain ⟨h, hh⟩ := exists_rank (L (j + l)) (free.mono_set (sub _))
        (by rw [size (j+l) (by omega) (by omega)]; exact rq)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hl' => absurd hl' hl⟩
  choose h hh using ranks
  have F : Flat D V (fun l => L (j + l)) h r t (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i hi => ?_, fun i hi a am w wm arc => hh i hi a am w wm arc,
      fun i hi v vm => ?_, fun i hi v vm => ?_⟩
    · show (L (j + i)).card ≤ r + 0
      rw [size (j+i) (by omega) (by omega)]; omega
    · show r ≤ _ + 0
      have := quota (j+i) (by omega) (by omega) v vm
      omega
    · show outN D V v ⊆ L (j + i) ∪ L (j + (i + 1))
      rw [show j + (i + 1) = j + i + 1 by omega]
      exact keep (j+i) (by omega) (by omega) v vm
  have inv : ∀ i, i < t → Good D V (fun l => L (j + l)) h r x i 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨x, by simpa using xm, ⟨0, le_rfl, .refl x⟩, ?_⟩)
      have := above_card_lt (h := h 0) (X := L (j + 0)) (by simpa using xm)
      rw [size (j+0) (by omega) (by omega)] at this
      omega
    | succ i ih =>
      intro hi
      exact (F.good_step (by omega) (ih (by omega))).mono (by simp)
  set i0 := t - 1 with hi0
  have i0t : i0 < t := by omega
  have Lk1 : j + (i0 + 1) = k - 1 := by omega
  have hA : (L (k-1)).card = r := size (k-1) (by omega) le_rfl
  -- heads of a vertex of `L (j + i0)`: in its layer or in `L (k-1)`
  have nxt : ∀ w ∈ L (j + i0),
      r ≤ (outN D V w ∩ L (j + i0)).card + (outN D V w ∩ L (k-1)).card := by
    intro w wm
    have sp := F.split i0t wm
    try dsimp only at sp
    rw [Lk1] at sp
    omega
  -- a vertex reached early never points to `p`
  have nop : ∀ w n, Near D V x n w → n + 1 ≤ r - 1 → p ∉ outN D V w := by
    intro w n nw hn pw
    obtain ⟨m, hm, wk⟩ := nw.next pw
    exact far ⟨m, by omega, wk⟩
  have miss : ∀ w n, Near D V x n w → n + 1 ≤ r - 1 →
      outN D V w ∩ L (k-1) ⊆ (L (k-1)).erase p := by
    intro w n nw hn z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl
    exact nop w n nw hn (mem_inter.mp zm).1
  -- hence it has an in-layer head
  have hin1 : ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + 1 ≤ r - 1 →
      1 ≤ (outN D V w ∩ L (j + i0)).card := by
    intro w wm n nw hn
    have c := nxt w wm
    have := card_le_card (miss w n nw hn)
    rw [card_erase_of_mem pm, hA] at this
    omega
  -- the chain law: budget left forces rank height
  have chain : ∀ c, ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + c + 2 = r →
      (outN D V w ∩ L (j + i0)).card + c ≤ (above (h i0) (L (j + i0)) w).card := by
    intro c
    induction c with
    | zero =>
      intro w wm n nw hn
      have := F.in_le i0t wm
      try dsimp only at this
      omega
    | succ c ih =>
      intro w wm n nw hn
      have h1 := hin1 w wm n nw (by omega)
      obtain ⟨w', wm', nw', le⟩ := F.descend i0t wm nw (card_pos.mp (by omega))
      try dsimp only at wm' le
      have h2 := hin1 w' wm' (n+1) nw' (by omega)
      have := ih w' wm' (n+1) nw' (by omega)
      omega
  intro a am ap
  rcases inv i0 i0t with g | ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · exact absurd g (by omega)
  · dsimp only at vm cv
    have c1 := chain (r - 2 - i0) v vm i0 nv (by omega)
    have h1 := hin1 v vm i0 nv (by omega)
    have c2 := nxt v vm
    have eq : outN D V v ∩ L (k-1) = (L (k-1)).erase p := by
      refine eq_of_subset_of_card_le (miss v i0 nv (by omega)) ?_
      rw [card_erase_of_mem pm, hA]
      omega
    have ao : a ∈ outN D V v := by
      have : a ∈ (L (k-1)).erase p := mem_erase.mpr ⟨ap, am⟩
      rw [← eq] at this
      exact (mem_inter.mp this).1
    obtain ⟨m, hm, wk⟩ := nv.next ao
    exact ⟨m, by omega, wk⟩
  · dsimp only at vm cv
    have := F.in_le i0t vm
    try dsimp only at this
    have h1 := hin1 v vm (i0+1) nv (by omega)
    omega

/-- **Blocked sink.** `|A| = r ≤ q`, `|B| ≤ r + 1`, every vertex of `A` with `≥ r` heads, all in
`A ∪ B`. If `Q ⊆ A`, `|Q| + 1 ≤ r`, and no vertex of `A \ Q` points to `Q` or to two distinct
`s₁, s₂ ∈ B`, contradiction: a sink of `G[A \ Q]` has at most `r - 1` heads. -/
theorem block_sink {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} {A B Q : Finset ℕ}
    (free : QFree D V q) (AV : A ⊆ V) (hA : A.card = r) (rq : r ≤ q) (hB : B.card ≤ r + 1)
    (quotaA : ∀ a ∈ A, r ≤ (outN D V a).card) (keepA : ∀ a ∈ A, outN D V a ⊆ A ∪ B)
    (QA : Q ⊆ A) (hQ : Q.card + 1 ≤ r) {s1 s2 : ℕ} (s1B : s1 ∈ B) (s2B : s2 ∈ B)
    (ne : s1 ≠ s2)
    (bad : ∀ a ∈ A \ Q, ¬ D a s1 = true ∧ ¬ D a s2 = true ∧ ∀ c ∈ Q, ¬ D a c = true) :
    False := by
  classical
  have hne : (A \ Q).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset QA]; omega
  obtain ⟨a, am, ha⟩ := exists_sink (free.mono_set (sdiff_subset.trans AV)) hne
    ((card_le_card sdiff_subset).trans (hA.le.trans rq))
  obtain ⟨b1, b2, b3⟩ := bad a am
  have aA := (mem_sdiff.mp am).1
  have sub1 : outN D V a ⊆ (B.erase s1).erase s2 := by
    intro z zm
    have zD := (mem_outN.mp zm).2
    rcases mem_union.mp (keepA a aA zm) with zA | zB
    · exfalso
      by_cases zQ : z ∈ Q
      · exact b3 z zQ zD
      · exact ha z (mem_sdiff.mpr ⟨zA, zQ⟩) zD
    · refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, zB⟩⟩
      · rintro rfl; exact b2 zD
      · rintro rfl; exact b1 zD
  have c := card_le_card sub1
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, s2B⟩), card_erase_of_mem s1B] at c
  have := quotaA a aA
  omega

/-- **Tsmall.** Flat `L 1 … L (k-1)`, `3 ≤ r < q`, `2 ≤ k ≤ r`, `|L k| ≤ r + 1`, heads of
`L 1 … L k` in `L 0 … L (i+1)`, BFS predecessors on `L k`. Every closed set `T` of non-clean
vertices of `L k` (no head of `T` in `L (k-1) ∪ (L k \ T)`) has at most one element. -/
theorem tsmall {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r < q) (k2 : 2 ≤ k)
    (kr : k ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r + 1)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) : T.card ≤ 1 := by
  classical
  have kq : k < q := by omega
  have step' : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j :=
    fun i a b => step i a b.le
  have keep := noBack_lt L free sub rq kq depth size quota step'
  -- at a sink of `G[T]`: a deep head `y`, a predecessor `p`, and rigid reach from `y`
  have pack : ∀ s ∈ T, (∀ z ∈ T, ¬ D s z = true) → ∃ y p, y ∈ V ∧ D s y = true ∧
      p ∈ L (k-1) ∧ D p s = true ∧
      ∀ a ∈ L (k-1), a ≠ p → ∃ n, n + 2 ≤ r ∧ Walk D V y a n := by
    intro s sm ss
    have sk := Tsub sm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc s sm)
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl s sk y ym
    have yW := Tcl s sm y ym
    have jlow : j + 2 ≤ k := by
      by_contra hc
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · by_cases yT : y ∈ T
        · exact ss y yT (mem_outN.mp ym).2
        · exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, yT⟩))
      · exact yn (h1 ▸ yj)
    obtain ⟨p, pm, ps⟩ := pred s sk
    have far : ¬ ∃ n, n ≤ r - 1 ∧ Walk D V y p n := by
      rintro ⟨n, hn, w⟩
      exact deep_rigid free (sub k sk) (mem_outN.mp ym).1 ps (mem_outN.mp ym).2
        ⟨n, by omega, w⟩
    refine ⟨y, p, (mem_outN.mp ym).1, (mem_outN.mp ym).2, pm, ps, ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exfalso
      have e := walk_zero (depth 0 (by omega) y yj)
      exact far ⟨k-1, by omega, e ▸ depth (k-1) (by omega) p pm⟩
    · intro a am ap
      obtain ⟨n, hn, w⟩ := rigid_reach L free sub (by omega) rq.le jlow (by omega)
        (fun i a b => size i (by omega) (by omega))
        (fun i a b => quota i (by omega) (by omega))
        (fun i a b => keep i (by omega) (by omega)) yj pm far a am ap
      exact ⟨n, by omega, w⟩
  -- the three short cycles
  have facts : ∀ s y p, s ∈ V → y ∈ V → D s y = true → p ∈ L (k-1) → D p s = true →
      (∀ a ∈ L (k-1), a ≠ p → ∃ n, n + 2 ≤ r ∧ Walk D V y a n) →
      ∀ a ∈ L (k-1), a ≠ p → ¬ D a s = true ∧ ¬ D a p = true ∧
        ∀ t ∈ V, D t s = true → ¬ D a t = true := by
    intro s y p sV yV sy pm ps reach a am ap
    obtain ⟨n, hn, w⟩ := reach a am ap
    have pV := sub _ pm
    refine ⟨fun as => ?_, fun aP => ?_, fun t tV ts hat => ?_⟩
    · exact free y (n+1+1) (by omega) (by omega) ((w.snoc sV as).snoc yV sy)
    · exact free y (n+1+1+1) (by omega) (by omega) (((w.snoc pV aP).snoc sV ps).snoc yV sy)
    · exact free y (n+1+1+1) (by omega) (by omega) (((w.snoc tV hat).snoc sV ts).snoc yV sy)
  by_contra hT
  push Not at hT
  have Tne : T.Nonempty := card_pos.mp (by omega)
  have Tq : T.card ≤ q := (card_le_card Tsub).trans (by omega)
  have Tfree := free.mono_set (Tsub.trans (sub k))
  obtain ⟨s, sm, ss⟩ := exists_sink Tfree Tne Tq
  obtain ⟨y, p, yV, sy, pm, ps, reach⟩ := pack s sm ss
  have Fs := facts s y p (sub k (Tsub sm)) yV sy pm ps reach
  have keepA : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
    intro a am
    have := keep (k-1) (by omega) (by omega) a am
    rwa [show k - 1 + 1 = k by omega] at this
  have hA := size (k-1) (by omega) (by omega)
  have quotaA := quota (k-1) (by omega) (by omega)
  by_cases two : ∃ s' ∈ T, s' ≠ s ∧ ∀ z ∈ T, ¬ D s' z = true
  · -- two sinks of `G[T]`: `Q = {p, p'}`
    obtain ⟨s', sm', ne, ss'⟩ := two
    obtain ⟨y', p', yV', sy', pm', ps', reach'⟩ := pack s' sm' ss'
    have Fs' := facts s' y' p' (sub k (Tsub sm')) yV' sy' pm' ps' reach'
    refine block_sink free (sub _) hA rq.le narrow quotaA keepA (Q := {p, p'}) ?_ ?_
      (Tsub sm) (Tsub sm') ne.symm ?_
    · intro c cm
      rcases mem_insert.mp cm with rfl | cm
      · exact pm
      · rw [mem_singleton.mp cm]; exact pm'
    · have := card_le_two (a := p) (b := p'); omega
    · intro a am
      obtain ⟨aA, aQ⟩ := mem_sdiff.mp am
      have ap : a ≠ p := fun e => aQ (e ▸ mem_insert_self _ _)
      have ap' : a ≠ p' := fun e => aQ (e ▸ mem_insert_of_mem (mem_singleton_self _))
      refine ⟨(Fs a aA ap).1, (Fs' a aA ap').1, ?_⟩
      intro c cm
      rcases mem_insert.mp cm with rfl | cm
      · exact (Fs a aA ap).2.1
      · rw [mem_singleton.mp cm]; exact (Fs' a aA ap').2.1
  · -- a unique sink `s`: some `t ∈ T` has `t → s`; `Q = {p}`
    push Not at two
    have Ene : (T.erase s).Nonempty := by
      rw [← card_pos, card_erase_of_mem sm]; omega
    obtain ⟨t, tm, ts⟩ := exists_sink (Tfree.mono_set (erase_subset _ _)) Ene
      ((card_le_card (erase_subset _ _)).trans Tq)
    obtain ⟨tne, tT⟩ := mem_erase.mp tm
    obtain ⟨z, zT, tz⟩ := two t tT tne
    have zs : z = s := by
      by_contra hz
      exact ts z (mem_erase.mpr ⟨hz, zT⟩) tz
    subst zs
    refine block_sink free (sub _) hA rq.le narrow quotaA keepA (Q := {p}) ?_ ?_
      (Tsub sm) (Tsub tT) tne.symm ?_
    · exact singleton_subset_iff.mpr pm
    · rw [card_singleton]; omega
    · intro a am
      obtain ⟨aA, aQ⟩ := mem_sdiff.mp am
      have ap : a ≠ p := fun e => aQ (e ▸ mem_singleton_self _)
      refine ⟨(Fs a aA ap).1, (Fs a aA ap).2.2 t (sub k (Tsub tT)) tz, ?_⟩
      intro c cm
      rw [mem_singleton.mp cm]
      exact (Fs a aA ap).2.1

/-- **CV at slack ≥ 1 with `k ≤ r`.** Flat `L 1 … L (k-1)`, `3 ≤ r < q`, `2 ≤ k ≤ r`,
`|L k| ≤ r + 1`, `L (k-1)`, `L k` disjoint, BFS predecessors on `L k`: some `z ∈ L k` is clean. -/
theorem cv_low {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r < q) (k2 : 2 ≤ k)
    (kr : k ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r + 1)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) :=
  cv_s1 L free sub r3 rq k2 (by omega) depth size (by omega) disj quota step
    (fun T Tsub Tnc Tcl =>
      tsmall L free sub r3 rq k2 kr depth size narrow quota step pred T Tsub Tnc Tcl)

/-- **CV at `q = r + 1`.** Flat `L 1 … L (k-1)`, `3 ≤ r`, `2 ≤ k < r + 1`, `|L k| ≤ r + 1`,
`L (k-1)`, `L k` disjoint, BFS predecessors on `L k`: some `z ∈ L k` is clean. -/
theorem cv_slack1 {D : CH.Digraph} {V : Finset ℕ} {r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V (r + 1)) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (k2 : 2 ≤ k)
    (kq : k < r + 1)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r + 1)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) :=
  cv_low L free sub r3 (by omega) k2 (by omega) depth size narrow disj quota step pred


/-! ## Diag: the diagonal `q = r` over a forward-closed flat prefix (claude, 29 Nov) -/

/-- **Rigid reach, one step short.** Flat forward-closed block `L j … L (k-1)`, `1 ≤ r ≤ q`,
`j + 2 ≤ k`, `k - j + 2 ≤ r`. If `x ∈ L j` reaches `p ∈ L (k-1)` by no walk of length `≤ r - 2`,
then every other vertex of `L (k-1)` is reached within `r - 2` steps, and all but at most one
(`p₂`) within `r - 3` steps. -/
theorem rigid_reach2 {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (kj : k - j + 2 ≤ r)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k-1))
    (far : ¬ ∃ n, n ≤ r - 2 ∧ Walk D V x p n) :
    ∃ p₂, ∀ a ∈ L (k-1), a ≠ p → (∃ n, n ≤ r - 2 ∧ Walk D V x a n) ∧
      (a ≠ p₂ → ∃ n, n ≤ r - 3 ∧ Walk D V x a n) := by
  classical
  set t := k - 1 - j with ht
  have t1 : 1 ≤ t := by omega
  have ranks : ∀ l, ∃ h : ℕ → ℕ, l < t →
      ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h a < h w := by
    intro l
    by_cases hl : l < t
    · obtain ⟨h, hh⟩ := exists_rank (L (j + l)) (free.mono_set (sub _))
        (by rw [size (j+l) (by omega) (by omega)]; exact rq)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hl' => absurd hl' hl⟩
  choose h hh using ranks
  have F : Flat D V (fun l => L (j + l)) h r t (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i hi => ?_, fun i hi a am w wm arc => hh i hi a am w wm arc,
      fun i hi v vm => ?_, fun i hi v vm => ?_⟩
    · show (L (j + i)).card ≤ r + 0
      rw [size (j+i) (by omega) (by omega)]; omega
    · show r ≤ _ + 0
      have := quota (j+i) (by omega) (by omega) v vm
      omega
    · show outN D V v ⊆ L (j + i) ∪ L (j + (i + 1))
      rw [show j + (i + 1) = j + i + 1 by omega]
      exact keep (j+i) (by omega) (by omega) v vm
  have inv : ∀ i, i < t → Good D V (fun l => L (j + l)) h r x i 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨x, by simpa using xm, ⟨0, le_rfl, .refl x⟩, ?_⟩)
      have := above_card_lt (h := h 0) (X := L (j + 0)) (by simpa using xm)
      rw [size (j+0) (by omega) (by omega)] at this
      omega
    | succ i ih =>
      intro hi
      exact (F.good_step (by omega) (ih (by omega))).mono (by simp)
  set i0 := t - 1 with hi0
  have i0t : i0 < t := by omega
  have Lk1 : j + (i0 + 1) = k - 1 := by omega
  have hA : (L (k-1)).card = r := size (k-1) (by omega) le_rfl
  have nxt : ∀ w ∈ L (j + i0),
      r ≤ (outN D V w ∩ L (j + i0)).card + (outN D V w ∩ L (k-1)).card := by
    intro w wm
    have sp := F.split i0t wm
    try dsimp only at sp
    rw [Lk1] at sp
    omega
  have nop : ∀ w n, Near D V x n w → n + 1 ≤ r - 2 → p ∉ outN D V w := by
    intro w n nw hn pw
    obtain ⟨m, hm, wk⟩ := nw.next pw
    exact far ⟨m, by omega, wk⟩
  have miss : ∀ w n, Near D V x n w → n + 1 ≤ r - 2 →
      outN D V w ∩ L (k-1) ⊆ (L (k-1)).erase p := by
    intro w n nw hn z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl
    exact nop w n nw hn (mem_inter.mp zm).1
  have hin1 : ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + 1 ≤ r - 2 →
      1 ≤ (outN D V w ∩ L (j + i0)).card := by
    intro w wm n nw hn
    have c := nxt w wm
    have := card_le_card (miss w n nw hn)
    rw [card_erase_of_mem pm, hA] at this
    omega
  have chain : ∀ c, ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + c + 3 = r →
      (outN D V w ∩ L (j + i0)).card + c ≤ (above (h i0) (L (j + i0)) w).card := by
    intro c
    induction c with
    | zero =>
      intro w wm n nw hn
      have := F.in_le i0t wm
      try dsimp only at this
      omega
    | succ c ih =>
      intro w wm n nw hn
      have h1 := hin1 w wm n nw (by omega)
      obtain ⟨w', wm', nw', le⟩ := F.descend i0t wm nw (card_pos.mp (by omega))
      try dsimp only at wm' le
      have h2 := hin1 w' wm' (n+1) nw' (by omega)
      have := ih w' wm' (n+1) nw' (by omega)
      omega
  -- a vertex with one in-layer head, reached within `n`, reaches `L (k-1) \ {p}` within `n + 1`
  have full : ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + 1 ≤ r - 2 →
      (outN D V w ∩ L (j + i0)).card ≤ 1 → ∀ a ∈ L (k-1), a ≠ p → Near D V x (n+1) a := by
    intro w wm n nw hn c1 a am ap
    have c2 := nxt w wm
    have eq : outN D V w ∩ L (k-1) = (L (k-1)).erase p := by
      refine eq_of_subset_of_card_le (miss w n nw hn) ?_
      rw [card_erase_of_mem pm, hA]
      omega
    have : a ∈ (L (k-1)).erase p := mem_erase.mpr ⟨ap, am⟩
    rw [← eq] at this
    exact nw.next (mem_inter.mp this).1
  rcases inv i0 i0t with g | ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · exact absurd g (by omega)
  · try dsimp only at vm cv
    have c1 := chain (r - 3 - i0) v vm i0 nv (by omega)
    have h1 := hin1 v vm i0 nv (by omega)
    by_cases one : (outN D V v ∩ L (j + i0)).card ≤ 1
    · refine ⟨p, fun a am ap => ⟨?_, fun _ => ?_⟩⟩
      · obtain ⟨m, hm, wk⟩ := full v vm i0 nv (by omega) one a am ap
        exact ⟨m, by omega, wk⟩
      · obtain ⟨m, hm, wk⟩ := full v vm i0 nv (by omega) one a am ap
        exact ⟨m, by omega, wk⟩
    · -- two in-layer heads: step to the top one, which has a single in-layer head
      obtain ⟨v', vm', nv', le⟩ := F.descend i0t vm nv (card_pos.mp (by omega))
      try dsimp only at vm' le
      have c1' := chain (r - 4 - i0) v' vm' (i0+1) nv' (by omega)
      have h1' := hin1 v' vm' (i0+1) nv' (by omega)
      have far2 := full v' vm' (i0+1) nv' (by omega) (by omega)
      -- the vertices of `L (k-1) \ {p}` missed by `v`: at most one
      have c2 := nxt v vm
      have Ssm : ((L (k-1)).erase p \ (outN D V v ∩ L (k-1))).card ≤ 1 := by
        rw [card_sdiff_of_subset (miss v i0 nv (by omega)), card_erase_of_mem pm, hA]
        omega
      obtain ⟨p₂, hp₂⟩ := Finset.card_le_one_iff_subset_singleton.mp Ssm
      refine ⟨p₂, fun a am ap => ⟨?_, fun ap2 => ?_⟩⟩
      · obtain ⟨m, hm, wk⟩ := far2 a am ap
        exact ⟨m, by omega, wk⟩
      · have ao : a ∈ outN D V v := by
          by_contra hno
          have : a ∈ (L (k-1)).erase p \ (outN D V v ∩ L (k-1)) :=
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨ap, am⟩, fun h' => hno (mem_inter.mp h').1⟩
          exact ap2 (mem_singleton.mp (hp₂ this))
        obtain ⟨m, hm, wk⟩ := nv.next ao
        exact ⟨m, by omega, wk⟩
  · try dsimp only at vm cv
    have := F.in_le i0t vm
    try dsimp only at this
    have h1 := hin1 v vm (i0+1) nv (by omega)
    omega

/-- **Blocked sink, with allowed targets.** As `block_sink`, but vertices of `A \ Q` are only
forbidden to point into `P ⊆ Q`, and `|Q \ P| + |B| ≤ r + 1`. -/
theorem block_sink2 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} {A B Q P : Finset ℕ}
    (free : QFree D V q) (AV : A ⊆ V) (hA : A.card = r) (rq : r ≤ q)
    (quotaA : ∀ a ∈ A, r ≤ (outN D V a).card) (keepA : ∀ a ∈ A, outN D V a ⊆ A ∪ B)
    (QA : Q ⊆ A) (hQ : Q.card + 1 ≤ r) (PQ : P ⊆ Q) (hB : (Q \ P).card + B.card ≤ r + 1)
    {s1 s2 : ℕ} (s1B : s1 ∈ B) (s2B : s2 ∈ B) (ne : s1 ≠ s2)
    (bad : ∀ a ∈ A \ Q, ¬ D a s1 = true ∧ ¬ D a s2 = true ∧ ∀ c ∈ P, ¬ D a c = true) :
    False := by
  classical
  have hne : (A \ Q).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset QA]; omega
  obtain ⟨a, am, ha⟩ := exists_sink (free.mono_set (sdiff_subset.trans AV)) hne
    ((card_le_card sdiff_subset).trans (hA.le.trans rq))
  obtain ⟨b1, b2, b3⟩ := bad a am
  have aA := (mem_sdiff.mp am).1
  have sub1 : outN D V a ⊆ (Q \ P) ∪ (B.erase s1).erase s2 := by
    intro z zm
    have zD := (mem_outN.mp zm).2
    rcases mem_union.mp (keepA a aA zm) with zA | zB
    · by_cases zQ : z ∈ Q
      · refine mem_union_left _ (mem_sdiff.mpr ⟨zQ, fun zP => b3 z zP zD⟩)
      · exact absurd zD (ha z (mem_sdiff.mpr ⟨zA, zQ⟩))
    · refine mem_union_right _ (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, zB⟩⟩)
      · rintro rfl; exact b2 zD
      · rintro rfl; exact b1 zD
  have c := (card_le_card sub1).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, s2B⟩), card_erase_of_mem s1B] at c
  have := quotaA a aA
  have := card_le_card (sdiff_subset : Q \ P ⊆ Q)
  omega

/-- **Forced heads.** If `|B| ≤ r`, `a` has `≥ r` heads, all in `A ∪ B`, none in `A \ {p}`, and
`a ↛ s ∈ B`, then `a → p` and `a → z` for every `z ∈ B \ {s}`. -/
theorem forced_heads {D : CH.Digraph} {V : Finset ℕ} {r : ℕ} {A B : Finset ℕ} {p s a : ℕ}
    (hB : B.card ≤ r) (sB : s ∈ B) (quota : r ≤ (outN D V a).card)
    (keepa : outN D V a ⊆ A ∪ B) (sinkA : ∀ z ∈ A.erase p, ¬ D a z = true)
    (as : ¬ D a s = true) :
    D a p = true ∧ ∀ z ∈ B, z ≠ s → D a z = true := by
  classical
  have sub1 : outN D V a ⊆ insert p (B.erase s) := by
    intro z zm
    have zD := (mem_outN.mp zm).2
    rcases mem_union.mp (keepa zm) with zA | zB
    · by_cases zp : z = p
      · rw [zp]; exact mem_insert_self _ _
      · exact absurd zD (sinkA z (mem_erase.mpr ⟨zp, zA⟩))
    · refine mem_insert_of_mem (mem_erase.mpr ⟨?_, zB⟩)
      rintro rfl; exact as zD
  have eq : outN D V a = insert p (B.erase s) := by
    refine eq_of_subset_of_card_le sub1 ?_
    have := card_insert_le p (B.erase s)
    rw [card_erase_of_mem sB] at this
    have := card_pos.mpr ⟨s, sB⟩
    omega
  refine ⟨?_, fun z zB zs => ?_⟩
  · have : p ∈ outN D V a := by rw [eq]; exact mem_insert_self _ _
    exact (mem_outN.mp this).2
  · have : z ∈ outN D V a := by rw [eq]; exact mem_insert_of_mem (mem_erase.mpr ⟨zs, zB⟩)
    exact (mem_outN.mp this).2

/-- **Tsmall on the diagonal.** Forward-closed flat `L 1 … L (k-1)` (no back arcs), `3 ≤ r ≤ q`,
`2 ≤ k`, `k + 1 ≤ r`, `|L k| ≤ r`, BFS predecessors on `L k`: every closed set of non-clean
vertices of `L k` has at most one element. -/
theorem tsmall_diag {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) : T.card ≤ 1 := by
  classical
  -- at a sink of `G[T]`
  have pack : ∀ s ∈ T, (∀ z ∈ T, ¬ D s z = true) → ∃ y p p₂, y ∈ V ∧ D s y = true ∧
      p ∈ L (k-1) ∧ D p s = true ∧
      ∀ a ∈ L (k-1), a ≠ p → (∃ n, n ≤ r - 2 ∧ Walk D V y a n) ∧
        (a ≠ p₂ → ∃ n, n ≤ r - 3 ∧ Walk D V y a n) := by
    intro s sm ss
    have sk := Tsub sm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc s sm)
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl s sk y ym
    have yW := Tcl s sm y ym
    have jlow : j + 2 ≤ k := by
      by_contra hc
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · by_cases yT : y ∈ T
        · exact ss y yT (mem_outN.mp ym).2
        · exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, yT⟩))
      · exact yn (h1 ▸ yj)
    obtain ⟨p, pm, ps⟩ := pred s sk
    have far : ¬ ∃ n, n ≤ r - 2 ∧ Walk D V y p n := by
      rintro ⟨n, hn, w⟩
      exact deep_rigid free (sub k sk) (mem_outN.mp ym).1 ps (mem_outN.mp ym).2
        ⟨n, by omega, w⟩
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exfalso
      have e := walk_zero (depth 0 (by omega) y yj)
      exact far ⟨k-1, by omega, e ▸ depth (k-1) (by omega) p pm⟩
    · obtain ⟨p₂, hp₂⟩ := rigid_reach2 L free sub (by omega) rq jlow (by omega)
        (fun i a b => size i (by omega) (by omega))
        (fun i a b => quota i (by omega) (by omega))
        (fun i a b => keep i (by omega) (by omega)) yj pm far
      exact ⟨y, p, p₂, (mem_outN.mp ym).1, (mem_outN.mp ym).2, pm, ps, hp₂⟩
  -- short cycles
  have noS : ∀ s y, s ∈ V → y ∈ V → D s y = true → ∀ a, (∃ n, n ≤ r - 2 ∧ Walk D V y a n) →
      ¬ D a s = true := by
    rintro s y sV yV sy a ⟨n, hn, w⟩ as
    exact free y (n+1+1) (by omega) (by omega) ((w.snoc sV as).snoc yV sy)
  have noT : ∀ s y, s ∈ V → y ∈ V → D s y = true → ∀ a, (∃ n, n ≤ r - 3 ∧ Walk D V y a n) →
      ∀ t ∈ V, D t s = true → ¬ D a t = true := by
    rintro s y sV yV sy a ⟨n, hn, w⟩ t tV ts hat
    exact free y (n+1+1+1) (by omega) (by omega) (((w.snoc tV hat).snoc sV ts).snoc yV sy)
  have keepA : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
    intro a am
    have := keep (k-1) (by omega) (by omega) a am
    rwa [show k - 1 + 1 = k by omega] at this
  have hA := size (k-1) (by omega) (by omega)
  have quotaA := quota (k-1) (by omega) (by omega)
  have AV := sub (k-1)
  by_contra hT
  push Not at hT
  have Tne : T.Nonempty := card_pos.mp (by omega)
  have Tq : T.card ≤ q := (card_le_card Tsub).trans (by omega)
  have Tfree := free.mono_set (Tsub.trans (sub k))
  obtain ⟨s, sm, ss⟩ := exists_sink Tfree Tne Tq
  obtain ⟨y, p, p₂, yV, sy, pm, ps, reach⟩ := pack s sm ss
  have sV := sub k (Tsub sm)
  by_cases two : ∃ s' ∈ T, s' ≠ s ∧ ∀ z ∈ T, ¬ D s' z = true
  · -- two sinks: their predecessors point at each other
    obtain ⟨s', sm', ne, ss'⟩ := two
    obtain ⟨y', p', p₂', yV', sy', pm', ps', reach'⟩ := pack s' sm' ss'
    have sV' := sub k (Tsub sm')
    have half : ∀ s1 ∈ T, ∀ s2 ∈ T, s1 ≠ s2 → ∀ p1 p2, p1 ∈ L (k-1) →
        (∀ a ∈ L (k-1), a ≠ p1 → ¬ D a s1 = true) →
        (∀ a ∈ L (k-1), a ≠ p2 → ¬ D a s2 = true) → p1 ≠ p2 ∧ D p2 p1 = true := by
      intro s1 s1m s2 s2m n12 p1 p2 p1m h1 h2
      have ne1 : ((L (k-1)).erase p1).Nonempty := by
        rw [← card_pos, card_erase_of_mem p1m, hA]; omega
      obtain ⟨a, am, ha⟩ := exists_sink (free.mono_set ((erase_subset _ _).trans AV)) ne1
        ((card_le_card (erase_subset _ _)).trans (hA.le.trans rq))
      obtain ⟨ap1, aA⟩ := mem_erase.mp am
      obtain ⟨ap, az⟩ := forced_heads narrow (Tsub s1m) (quotaA a aA) (keepA a aA) ha
        (h1 a aA ap1)
      have as2 := az s2 (Tsub s2m) n12.symm
      have e : a = p2 := by
        by_contra h'; exact h2 a aA h' as2
      subst e
      exact ⟨fun h' => ap1 h'.symm, ap⟩
    obtain ⟨-, a1⟩ := half s sm s' sm' ne.symm p p' pm
      (fun a am ap => noS s y sV yV sy a (reach a am ap).1)
      (fun a am ap => noS s' y' sV' yV' sy' a (reach' a am ap).1)
    obtain ⟨-, a2⟩ := half s' sm' s sm ne p' p pm'
      (fun a am ap => noS s' y' sV' yV' sy' a (reach' a am ap).1)
      (fun a am ap => noS s y sV yV sy a (reach a am ap).1)
    exact free p (1+1) (by omega) (by omega)
      (.step (sub _ pm') a2 (.step (sub _ pm) a1 (.refl p)))
  · -- a unique sink `s`: some `t ∈ T` has `t → s`; `Q = {p, p₂}`, `P = {p}`
    push Not at two
    have Ene : (T.erase s).Nonempty := by
      rw [← card_pos, card_erase_of_mem sm]; omega
    obtain ⟨t, tm, ts⟩ := exists_sink (Tfree.mono_set (erase_subset _ _)) Ene
      ((card_le_card (erase_subset _ _)).trans Tq)
    obtain ⟨tne, tT⟩ := mem_erase.mp tm
    obtain ⟨z, zT, tz⟩ := two t tT tne
    have zs : z = s := by
      by_contra hz
      exact ts z (mem_erase.mpr ⟨hz, zT⟩) tz
    rw [zs] at tz
    have Qsub : ((L (k-1)).filter (fun a => a = p ∨ a = p₂)) ⊆ L (k-1) := filter_subset _ _
    have Qc : ((L (k-1)).filter (fun a => a = p ∨ a = p₂)).card ≤ 2 := by
      refine (card_le_card (?_ : _ ⊆ ({p, p₂} : Finset ℕ))).trans card_le_two
      intro c cm
      rcases (mem_filter.mp cm).2 with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    refine block_sink2 free AV hA rq quotaA keepA (B := L k)
      (Q := (L (k-1)).filter (fun a => a = p ∨ a = p₂)) (P := {p}) Qsub (by omega) ?_ ?_
      (Tsub sm) (Tsub tT) tne.symm ?_
    · intro c cm
      rw [mem_singleton.mp cm]
      exact mem_filter.mpr ⟨pm, Or.inl rfl⟩
    · have : ((L (k-1)).filter (fun a => a = p ∨ a = p₂) \ {p}).card ≤ 1 := by
        refine (card_le_card (?_ : _ ⊆ ({p₂} : Finset ℕ))).trans (card_singleton _).le
        intro c cm
        obtain ⟨cQ, cp⟩ := mem_sdiff.mp cm
        rcases (mem_filter.mp cQ).2 with rfl | rfl
        · exact absurd (mem_singleton_self _) cp
        · exact mem_singleton_self _
      omega
    · intro a am
      obtain ⟨aA, aQ⟩ := mem_sdiff.mp am
      have ap : a ≠ p := fun e => aQ (mem_filter.mpr ⟨aA, Or.inl e⟩)
      have ap2 : a ≠ p₂ := fun e => aQ (mem_filter.mpr ⟨aA, Or.inr e⟩)
      obtain ⟨r2, r3'⟩ := reach a aA ap
      refine ⟨noS s y sV yV sy a r2,
        noT s y sV yV sy a (r3' ap2) t (sub k (Tsub tT)) tz, ?_⟩
      intro c cm
      have e : c = p := mem_singleton.mp cm
      rw [e]
      exact noT s y sV yV sy a (r3' ap2) p (sub _ pm) ps

/-- **CV via closed tail sets, forward-closed prefix, `r ≤ q`.** -/
theorem cv_closed_k {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (H1 : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) →
      ∑ a ∈ L (k-1), (outN D V a ∩ T).card + 1 ≤ r) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_contra hno
  push Not at hno
  let P : Finset ℕ → Prop := fun T => (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) ∧
    (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T))
  have hne : ((L k).powerset.filter P).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp [P], by simp [P]⟩⟩
  obtain ⟨T, Tm, Tmax⟩ := exists_max_image ((L k).powerset.filter P) Finset.card hne
  obtain ⟨Tp, TP⟩ := mem_filter.mp Tm
  have Tsub : T ⊆ L k := mem_powerset.mp Tp
  have Bsub : L k \ T ⊆ L k := sdiff_subset
  have H2 : ∀ z ∈ L k \ T, ∃ y ∈ outN D V z, y ∈ L (k-1) ∪ (L k \ T) := by
    intro z zm
    obtain ⟨zk, zT⟩ := mem_sdiff.mp zm
    by_contra h
    push Not at h
    have PT' : P (insert z T) := by
      refine ⟨?_, ?_⟩
      · intro t tm
        rcases mem_insert.mp tm with rfl | tm
        · exact hno t zk
        · exact TP.1 t tm
      · intro t tm y ym yW
        rcases mem_union.mp yW with h1 | h1
        · rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_left _ h1)
          · exact TP.2 t tm y ym (mem_union_left _ h1)
        · obtain ⟨yk, yzT⟩ := mem_sdiff.mp h1
          have yT : y ∉ T := fun h' => yzT (mem_insert_of_mem h')
          rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
          · exact TP.2 t tm y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
    have := Tmax (insert z T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset zk Tsub), PT'⟩)
    rw [card_insert_of_notMem zT] at this
    omega
  have hdef := H1 T Tsub TP.1 TP.2
  have degA : ∀ a ∈ L (k-1),
      r ≤ (outN D (L (k-1) ∪ (L k \ T)) a).card + (outN D V a ∩ T).card := by
    intro a am
    have ka := keep (k-1) (by omega) (by omega) a am
    rw [show k - 1 + 1 = k by omega] at ka
    have sp : outN D V a ⊆ outN D (L (k-1) ∪ (L k \ T)) a ∪ (outN D V a ∩ T) := by
      intro y ym
      by_cases yT : y ∈ T
      · exact mem_union_right _ (mem_inter.mpr ⟨ym, yT⟩)
      · refine mem_union_left _ (mem_outN.mpr ⟨?_, (mem_outN.mp ym).2⟩)
        rcases mem_union.mp (ka ym) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yT⟩)
    exact (quota (k-1) (by omega) (by omega) a am).trans
      ((card_le_card sp).trans (card_union_le _ _))
  have disj' : Disjoint (L (k-1)) (L k \ T) := disjoint_of_subset_right Bsub disj
  have Wsub : L (k-1) ∪ (L k \ T) ⊆ V := union_subset (sub _) (Bsub.trans (sub _))
  have degB : ∀ z ∈ L k \ T, (outN D (L (k-1) ∪ (L k \ T)) z).Nonempty := by
    intro z zm
    obtain ⟨y, ym, yW⟩ := H2 z zm
    exact ⟨y, mem_outN.mpr ⟨yW, (mem_outN.mp ym).2⟩⟩
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · subst hTe
    refine local_cv disj' (free.mono_set Wsub) r3 rq (size (k-1) (by omega) (by omega))
      ((card_le_card Bsub).trans narrow) ?_ degB
    intro a am
    have := degA a am
    simpa using this
  · have hB : (L k \ T).card + 1 ≤ q := by
      have := card_sdiff_add_card_eq_card Tsub
      have := card_pos.mpr hTne
      omega
    exact local_cvb disj' (free.mono_set Wsub) (size (k-1) (by omega) (by omega)) hB
      (fun a => (outN D V a ∩ T).card) hdef degA degB

/-- **CV, small closed sets, forward-closed prefix, `r ≤ q`, `k + 1 ≤ q`.** -/
theorem cv_s1_k {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kq : k + 1 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (Tsmall : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) → T.card ≤ 1) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  refine cv_closed_k L free sub r3 rq k2 size narrow disj quota keep ?_
  intro T Tsub Tnc Tcl
  rcases Finset.card_le_one_iff_subset_singleton.mp (Tsmall T Tsub Tnc Tcl) with ⟨t, hTt⟩
  rcases (subset_singleton_iff.mp hTt) with hT | hT
  · subst hT; simp; omega
  · subst hT
    have tk := Tsub (mem_singleton_self t)
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc t (mem_singleton_self t))
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl t tk y ym
    have yW := Tcl t (mem_singleton_self t) y ym
    have jlow : j + 2 ≤ k := by
      by_contra h
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · have : y ≠ t := by
          rintro rfl
          exact free y 1 le_rfl (by omega) (.step (mem_outN.mp ym).1 (mem_outN.mp ym).2 (.refl y))
        exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, by simpa using this⟩))
      · exact yn (h1 ▸ yj)
    obtain ⟨a0, a0m, n, hn, w⟩ : ∃ a0 ∈ L (k-1), ∃ n, n + 2 ≤ q ∧ Walk D V y a0 n := by
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · have := walk_zero (depth 0 (by omega) y yj)
        subst this
        obtain ⟨a0, a0m⟩ := card_pos.mp (by rw [size (k-1) (by omega) (by omega)]; omega :
          0 < (L (k-1)).card)
        exact ⟨a0, a0m, k-1, by omega, depth (k-1) (by omega) a0 a0m⟩
      · obtain ⟨a0, a0m, w⟩ := forward_walk L free (by omega) (by omega) size quota keep jpos (k-1-j)
          (by omega) y yj
        rw [show j + (k - 1 - j) = k - 1 by omega] at a0m
        exact ⟨a0, a0m, k-1-j, by omega, w⟩
    have na0 : ¬ D a0 t = true := fun h =>
      deep_rigid free (sub k tk) (mem_outN.mp ym).1 h (mem_outN.mp ym).2 ⟨n, hn, w⟩
    have f1 : ∀ a ∈ (L (k-1)).erase a0, (outN D V a ∩ {t}).card ≤ 1 :=
      fun a _ => (card_le_card inter_subset_right).trans (card_singleton t).le
    have f0 : (outN D V a0 ∩ {t}).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z zm
      obtain ⟨zo, zt⟩ := mem_inter.mp zm
      rw [mem_singleton.mp zt] at zo
      exact na0 (mem_outN.mp zo).2
    rw [← sum_erase_add _ _ a0m, f0]
    have := sum_le_card_nsmul _ _ _ f1
    rw [smul_eq_mul, mul_one, card_erase_of_mem a0m, size (k-1) (by omega) (by omega)] at this
    omega

/-- **CV on the diagonal.** Forward-closed flat `L 1 … L (k-1)` (no back arcs), `3 ≤ r ≤ q`,
`2 ≤ k`, `k + 1 ≤ r`, `|L k| ≤ r`, `L (k-1)`, `L k` disjoint, BFS predecessors on `L k`:
some `z ∈ L k` is clean. In particular at `q = r`. -/
theorem cv_diag {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) :=
  cv_s1_k L free sub r3 rq k2 (by omega) depth size (by omega) disj quota keep step
    (fun T Tsub Tnc Tcl =>
      tsmall_diag L free sub r3 rq k2 kr depth size narrow quota keep step pred T Tsub Tnc Tcl)


/-! ## Diag, part 2: a tail in `L (k-1)` (claude, 29 Nov)

Only `L 1 … L (k-2)` is assumed forward-closed. A *tail* is a vertex of `L (k-1)` with a head in
`L 0 … L (k-2)`. -/

/-- A rank that is also injective on `W`. -/
theorem exists_rank_inj {D : CH.Digraph} {q : ℕ} : ∀ (W : Finset ℕ), QFree D W q → W.card ≤ q →
    ∃ h : ℕ → ℕ, (∀ x ∈ W, ∀ w ∈ W, D x w = true → h x < h w) ∧
      ∀ x ∈ W, ∀ w ∈ W, h x = h w → x = w := by
  classical
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    intro free small
    rcases W.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨s, sm, stop⟩ := exists_sink free ne small
    obtain ⟨h', hh', inj'⟩ := ih (W.erase s) (erase_ssubset sm)
      (free.mono_set (erase_subset _ _)) ((card_le_card (erase_subset _ _)).trans small)
    refine ⟨fun x => if x = s then (W.erase s).sup h' + 1 else h' x, ?_, ?_⟩
    · intro x xm w wm arc
      have xs : x ≠ s := by rintro rfl; exact stop w wm arc
      by_cases ws : w = s
      · simp only [xs, ws, ite_true, ite_false]
        have := le_sup (f := h') (mem_erase.mpr ⟨xs, xm⟩)
        omega
      · simp only [xs, ws, ite_false]
        exact hh' x (mem_erase.mpr ⟨xs, xm⟩) w (mem_erase.mpr ⟨ws, wm⟩) arc
    · intro x xm w wm e
      by_cases xs : x = s
      · by_cases ws : w = s
        · rw [xs, ws]
        · simp only [xs, ws, ite_true, ite_false] at e
          have := le_sup (f := h') (mem_erase.mpr ⟨ws, wm⟩)
          omega
      · by_cases ws : w = s
        · simp only [xs, ws, ite_true, ite_false] at e
          have := le_sup (f := h') (mem_erase.mpr ⟨xs, xm⟩)
          omega
        · simp only [xs, ws, ite_false] at e
          exact inj' x (mem_erase.mpr ⟨xs, xm⟩) w (mem_erase.mpr ⟨ws, wm⟩) e

section Top
/-! Facts about a layer `Y` whose heads lie in `Y ∪ A`, `|A| = r`, with a rank `h0` on `Y`. -/

variable {D : CH.Digraph} {V : Finset ℕ} {r : ℕ} {Y A : Finset ℕ} {h0 : ℕ → ℕ}

theorem Y_in_pos (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v a : ℕ} (vm : v ∈ Y) (aA : a ∈ A) (nd : ¬ D v a = true) :
    1 ≤ (outN D V v ∩ Y).card := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have s2 : outN D V v ∩ A ⊆ A.erase a := by
    intro z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl; exact nd (mem_outN.mp (mem_inter.mp zm).1).2
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have c2 := card_le_card s2
  rw [card_erase_of_mem aA, hA] at c2
  have := qY v vm
  have := card_pos.mpr ⟨a, aA⟩
  omega

theorem Y_fan (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v s : ℕ} (vm : v ∈ Y) (sA : s ∈ A) (nd : ¬ D v s = true)
    (one : (outN D V v ∩ Y).card ≤ 1) : ∀ a ∈ A, a ≠ s → D v a = true := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have s2 : outN D V v ∩ A ⊆ A.erase s := by
    intro z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl; exact nd (mem_outN.mp (mem_inter.mp zm).1).2
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have := qY v vm
  have eq : outN D V v ∩ A = A.erase s := by
    refine eq_of_subset_of_card_le s2 ?_
    rw [card_erase_of_mem sA, hA]; omega
  intro a aA as
  have : a ∈ A.erase s := mem_erase.mpr ⟨as, aA⟩
  rw [← eq] at this
  exact (mem_outN.mp (mem_inter.mp this).1).2

theorem Y_fan0 (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v : ℕ} (vm : v ∈ Y) (zero : (outN D V v ∩ Y).card = 0) :
    ∀ a ∈ A, D v a = true := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have := qY v vm
  have eq : outN D V v ∩ A = A :=
    eq_of_subset_of_card_le inter_subset_right (by rw [hA]; omega)
  intro a aA
  rw [← eq] at aA
  exact (mem_outN.mp (mem_inter.mp aA).1).2

theorem Y_in_le (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {v : ℕ} (vm : v ∈ Y) :
    (outN D V v ∩ Y).card ≤ (above h0 Y v).card := by
  apply card_le_card
  intro w wm
  obtain ⟨wo, wl⟩ := mem_inter.mp wm
  exact mem_filter.mpr ⟨wl, hr v vm w wl (mem_outN.mp wo).2⟩

theorem Y_descend (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {v x n : ℕ}
    (vm : v ∈ Y) (nv : Near D V x n v) (ne : (outN D V v ∩ Y).Nonempty) :
    ∃ v' ∈ Y, Near D V x (n+1) v' ∧ D v v' = true ∧
      (above h0 Y v').card + (outN D V v ∩ Y).card ≤ (above h0 Y v).card := by
  obtain ⟨w, wm, le⟩ := exists_head h0 (X := Y) (x := v) inter_subset_right ne
    (fun w wm => hr v vm w (mem_inter.mp wm).2 (mem_outN.mp (mem_inter.mp wm).1).2)
  exact ⟨w, (mem_inter.mp wm).2, nv.next (mem_inter.mp wm).1,
    (mem_outN.mp (mem_inter.mp wm).1).2, le⟩

/-- Descent: while the budget lasts, the walk keeps missing `a` and climbs in rank. -/
theorem Y_descent (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {x a N : ℕ}
    (aA : a ∈ A) (nop : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 1 ≤ N → ¬ D v a = true) :
    ∀ c, ∀ v ∈ Y, ∀ n, Near D V x n v → n + c + 1 ≤ N →
      ∃ u ∈ Y, ¬ D u a = true ∧ (above h0 Y u).card + c ≤ (above h0 Y v).card := by
  intro c
  induction c with
  | zero => intro v vm n nv hn; exact ⟨v, vm, nop v vm n nv (by omega), by omega⟩
  | succ c ih =>
    intro v vm n nv hn
    have i1 := Y_in_pos hY qY hA vm aA (nop v vm n nv (by omega))
    obtain ⟨v', vm', nv', -, le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
    obtain ⟨u, um, nu, lu⟩ := ih v' vm' (n+1) nv' (by omega)
    exact ⟨u, um, nu, by omega⟩

/-- The chain law. -/
theorem Y_chain (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {x a N : ℕ}
    (aA : a ∈ A) (nop : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 1 ≤ N → ¬ D v a = true) :
    ∀ c, ∀ v ∈ Y, ∀ n, Near D V x n v → n + c + 1 = N →
      (outN D V v ∩ Y).card + c ≤ (above h0 Y v).card := by
  intro c
  induction c with
  | zero => intro v vm n nv hn; have := Y_in_le hr (V := V) vm; omega
  | succ c ih =>
    intro v vm n nv hn
    have i1 := Y_in_pos hY qY hA vm aA (nop v vm n nv (by omega))
    obtain ⟨v', vm', nv', -, le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
    have i2 := Y_in_pos hY qY hA vm' aA (nop v' vm' (n+1) nv' (by omega))
    have := ih v' vm' (n+1) nv' (by omega)
    omega

/-- Everything ranked at or above a tight vertex points to all of `A \ {s}`. -/
theorem Y_upfan (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w)
    (inj : ∀ x ∈ Y, ∀ w ∈ Y, h0 x = h0 w → x = w) {x s : ℕ} (sA : s ∈ A)
    (nop : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 2 ≤ r → ¬ D v s = true) :
    ∀ c, ∀ v ∈ Y, ∀ n, Near D V x n v → n + c + 2 = r → (above h0 Y v).card ≤ c + 1 →
      ∀ y ∈ Y, h0 v ≤ h0 y → ∀ a ∈ A, a ≠ s → D y a = true := by
  classical
  have nop' : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 1 ≤ r - 1 → ¬ D v s = true :=
    fun v vm n nv hn => nop v vm n nv (by omega)
  have chain := Y_chain hY qY hA hr sA nop'
  intro c
  induction c with
  | zero =>
    intro v vm n nv hn hab y ym hy a aA as
    have ns := nop v vm n nv (by omega)
    have i1 := Y_in_pos hY qY hA vm sA ns
    have il := Y_in_le hr (V := V) vm
    by_cases hyv : h0 y = h0 v
    · obtain rfl := inj y ym v vm hyv
      exact Y_fan hY qY hA ym sA ns (by omega) a aA as
    · obtain ⟨v', vm', nv', vv', le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
      have yab : y ∈ above h0 Y v := mem_filter.mpr ⟨ym, by omega⟩
      have v'ab : v' ∈ above h0 Y v := mem_filter.mpr ⟨vm', hr v vm v' vm' vv'⟩
      obtain rfl := Finset.card_le_one.mp hab y yab v' v'ab
      have := Y_in_le hr (V := V) vm'
      exact Y_fan0 hY qY hA vm' (by omega) a aA
  | succ c ih =>
    intro v vm n nv hn hab y ym hy a aA as
    have ns := nop v vm n nv (by omega)
    have i1 := Y_in_pos hY qY hA vm sA ns
    have ch := chain (c+1) v vm n nv (by omega)
    by_cases hyv : h0 y = h0 v
    · obtain rfl := inj y ym v vm hyv
      exact Y_fan hY qY hA ym sA ns (by omega) a aA as
    obtain ⟨v', vm', nv', vv', le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
    have i2 := Y_in_pos hY qY hA vm' sA (nop v' vm' (n+1) nv' (by omega))
    have ch' := chain c v' vm' (n+1) nv' (by omega)
    by_cases hv' : h0 v' ≤ h0 y
    · exact ih v' vm' (n+1) nv' (by omega) (by omega) y ym hv' a aA as
    · exfalso
      have vv := hr v vm v' vm' vv'
      have sub1 : insert v' (above h0 Y v') ⊆ above h0 Y v := by
        intro z zm
        rcases mem_insert.mp zm with rfl | zm
        · exact mem_filter.mpr ⟨vm', vv⟩
        · obtain ⟨zY, zl⟩ := mem_filter.mp zm
          exact mem_filter.mpr ⟨zY, by omega⟩
      have nin : v' ∉ above h0 Y v' := fun h => by have := (mem_filter.mp h).2; omega
      have eq := eq_of_subset_of_card_le sub1 (by rw [card_insert_of_notMem nin]; omega)
      have yab : y ∈ above h0 Y v := mem_filter.mpr ⟨ym, by omega⟩
      rw [← eq] at yab
      rcases mem_insert.mp yab with rfl | yab
      · omega
      · have := (mem_filter.mp yab).2; omega

theorem below_fan {v0 u : ℕ} (v0m : v0 ∈ Y) (lt : h0 u < h0 v0) :
    (above h0 Y v0).card + 1 ≤ (above h0 Y u).card := by
  classical
  have sub1 : insert v0 (above h0 Y v0) ⊆ above h0 Y u := by
    intro z zm
    rcases mem_insert.mp zm with rfl | zm
    · exact mem_filter.mpr ⟨v0m, lt⟩
    · obtain ⟨zY, zl⟩ := mem_filter.mp zm
      exact mem_filter.mpr ⟨zY, by omega⟩
  have nin : v0 ∉ above h0 Y v0 := fun h => by have := (mem_filter.mp h).2; omega
  have := card_le_card sub1
  rw [card_insert_of_notMem nin] at this
  exact this

end Top

/-- **Climb.** Flat forward-closed block `L j … L (k-1)` with a prescribed rank `h0` on
`L (k-2)`: the FL invariant (slack `0`) at `L (k-2)`. -/
theorem climb {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (h0 : ℕ → ℕ) (hr : ∀ x ∈ L (k-2), ∀ w ∈ L (k-2), D x w = true → h0 x < h0 w)
    {x : ℕ} (xm : x ∈ L j) :
    (∃ v ∈ L (k-2), Near D V x (k-2-j) v ∧ (above h0 (L (k-2)) v).card + (k-1-j) ≤ r) ∨
    (∃ v ∈ L (k-2), Near D V x (k-1-j) v ∧ (above h0 (L (k-2)) v).card = 0) := by
  classical
  set t := k - 1 - j with ht
  have t1 : 1 ≤ t := by omega
  have ranks : ∀ l, ∃ h : ℕ → ℕ, l < t →
      ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h a < h w := by
    intro l
    by_cases hl : l < t
    · obtain ⟨h, hh⟩ := exists_rank (L (j + l)) (free.mono_set (sub _))
        (by rw [size (j+l) (by omega) (by omega)]; exact rq)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hl' => absurd hl' hl⟩
  choose h1 hh using ranks
  have Lk2 : j + (t - 1) = k - 2 := by omega
  let h : ℕ → ℕ → ℕ := Function.update h1 (t-1) h0
  have e0 : h (t-1) = h0 := Function.update_self _ _ _
  have hh' : ∀ l, l < t → ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h l a < h l w := by
    intro l hl a am w wm arc
    by_cases e : l = t - 1
    · subst e
      rw [e0]
      rw [Lk2] at am wm
      exact hr a am w wm arc
    · have : h l = h1 l := Function.update_of_ne e _ _
      rw [this]
      exact hh l hl a am w wm arc
  have F : Flat D V (fun l => L (j + l)) h r t (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i hi => ?_, fun i hi a am w wm arc => hh' i hi a am w wm arc,
      fun i hi v vm => ?_, fun i hi v vm => ?_⟩
    · show (L (j + i)).card ≤ r + 0
      rw [size (j+i) (by omega) (by omega)]; omega
    · show r ≤ _ + 0
      have := quota (j+i) (by omega) (by omega) v vm
      omega
    · show outN D V v ⊆ L (j + i) ∪ L (j + (i + 1))
      rw [show j + (i + 1) = j + i + 1 by omega]
      exact keep (j+i) (by omega) (by omega) v vm
  have inv : ∀ i, i < t → Good D V (fun l => L (j + l)) h r x i 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨x, by simpa using xm, ⟨0, le_rfl, .refl x⟩, ?_⟩)
      have := above_card_lt (h := h 0) (X := L (j + 0)) (by simpa using xm)
      rw [size (j+0) (by omega) (by omega)] at this
      omega
    | succ i ih =>
      intro hi
      exact (F.good_step (by omega) (ih (by omega))).mono (by simp)
  rcases inv (t-1) (by omega) with g | ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · exact absurd g (by omega)
  · left
    have vm' : v ∈ L (j + (t-1)) := vm
    have cv' : (above (h (t-1)) (L (j + (t-1))) v).card + (t-1) + 1 ≤ r + 0 := cv
    rw [Lk2] at vm' cv'
    rw [e0] at cv'
    exact ⟨v, vm', nv.mono (by omega), by omega⟩
  · right
    have vm' : v ∈ L (j + (t-1)) := vm
    have cv' : (above (h (t-1)) (L (j + (t-1))) v).card ≤ 0 := cv
    rw [Lk2] at vm' cv'
    rw [e0] at cv'
    exact ⟨v, vm', nv.mono (by omega), by omega⟩

/-- **Far vertex, low witness.** If `x ∈ L j` reaches `p ∈ L (k-1)` by no walk of length `≤ N`
(`k - j ≤ N`), some `u ∈ L (k-2)` misses `p` and has at most `r - N` vertices above it. -/
theorem far_low {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (h0 : ℕ → ℕ) (hr : ∀ x ∈ L (k-2), ∀ w ∈ L (k-2), D x w = true → h0 x < h0 w)
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k-1)) {N : ℕ} (hN : k - j ≤ N)
    (far : ¬ ∃ n, n ≤ N ∧ Walk D V x p n) :
    ∃ u ∈ L (k-2), ¬ D u p = true ∧ (above h0 (L (k-2)) u).card + N ≤ r := by
  classical
  have hY : ∀ v ∈ L (k-2), outN D V v ⊆ L (k-2) ∪ L (k-1) := by
    intro v vm
    have := keep (k-2) (by omega) (by omega) v vm
    rwa [show k - 2 + 1 = k - 1 by omega] at this
  have qY : ∀ v ∈ L (k-2), r ≤ (outN D V v).card := quota (k-2) (by omega) (by omega)
  have hA := size (k-1) (by omega) le_rfl
  have nop : ∀ v ∈ L (k-2), ∀ n, Near D V x n v → n + 1 ≤ N → ¬ D v p = true := by
    intro v vm n nv hn vp
    obtain ⟨m, hm, wk⟩ := nv.next (mem_outN.mpr ⟨sub _ pm, vp⟩)
    exact far ⟨m, by omega, wk⟩
  rcases climb L free sub r1 rq jk size quota keep h0 hr xm with ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · obtain ⟨u, um, nu, lu⟩ := Y_descent hY qY hA hr pm nop (N - (k-1-j)) v vm (k-2-j) nv
      (by omega)
    exact ⟨u, um, nu, by omega⟩
  · exfalso
    have := Y_in_le hr (V := V) vm
    have vp := Y_fan0 hY qY hA vm (by omega) p pm
    exact nop v vm (k-1-j) nv (by omega) vp

/-- **Fan set of a tail.** If `x ∈ L j` reaches `s ∈ L (k-1)` by no walk of length `≤ r - 1`
(`k - j + 1 ≤ r`), then for an injective rank `h0` on `L (k-2)` there is `v₀` with
`≥ r - (k-1-j)` vertices above it, and every vertex ranked at or above `v₀` points to all of
`L (k-1) \ {s}`. -/
theorem fan_set {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (h0 : ℕ → ℕ) (hr : ∀ x ∈ L (k-2), ∀ w ∈ L (k-2), D x w = true → h0 x < h0 w)
    (inj : ∀ x ∈ L (k-2), ∀ w ∈ L (k-2), h0 x = h0 w → x = w)
    {x s : ℕ} (xm : x ∈ L j) (sA : s ∈ L (k-1)) (kj : k - j + 1 ≤ r)
    (far : ¬ ∃ n, n ≤ r - 1 ∧ Walk D V x s n) :
    ∃ v0 ∈ L (k-2), r ≤ (above h0 (L (k-2)) v0).card + (k-1-j) ∧
      ∀ y ∈ L (k-2), h0 v0 ≤ h0 y → ∀ a ∈ L (k-1), a ≠ s → D y a = true := by
  classical
  have hY : ∀ v ∈ L (k-2), outN D V v ⊆ L (k-2) ∪ L (k-1) := by
    intro v vm
    have := keep (k-2) (by omega) (by omega) v vm
    rwa [show k - 2 + 1 = k - 1 by omega] at this
  have qY : ∀ v ∈ L (k-2), r ≤ (outN D V v).card := quota (k-2) (by omega) (by omega)
  have hA := size (k-1) (by omega) le_rfl
  have nop : ∀ v ∈ L (k-2), ∀ n, Near D V x n v → n + 2 ≤ r → ¬ D v s = true := by
    intro v vm n nv hn vp
    obtain ⟨m, hm, wk⟩ := nv.next (mem_outN.mpr ⟨sub _ sA, vp⟩)
    exact far ⟨m, by omega, wk⟩
  have nop' : ∀ v ∈ L (k-2), ∀ n, Near D V x n v → n + 1 ≤ r - 1 → ¬ D v s = true :=
    fun v vm n nv hn => nop v vm n nv (by omega)
  rcases climb L free sub r1 rq jk size quota keep h0 hr xm with ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · refine ⟨v, vm, ?_, ?_⟩
    · have ch := Y_chain hY qY hA hr sA nop' (r - (k - j)) v vm (k-2-j) nv (by omega)
      have i1 := Y_in_pos hY qY hA vm sA (nop v vm (k-2-j) nv (by omega))
      omega
    · exact Y_upfan hY qY hA hr inj sA nop (r - (k - j)) v vm (k-2-j) nv (by omega) (by omega)
  · exfalso
    have := Y_in_le hr (V := V) vm
    have vp := Y_fan0 hY qY hA vm (by omega) s sA
    exact nop v vm (k-1-j) nv (by omega) vp

/-- **CV on the diagonal with a tail allowed in `L (k-1)`.** Flat `L 1 … L (k-1)` with only
`L 1 … L (k-2)` forward-closed, `3 ≤ r ≤ q`, `2 ≤ k`, `k + 1 ≤ r`, `|L k| ≤ r`, `L (k-1)`,
`L k` disjoint, BFS predecessors on `L k`: some `z ∈ L k` is clean. -/
theorem cv_diag_tail {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i + 2 ≤ k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_cases htail : ∃ s ∈ L (k-1), ∃ w ∈ outN D V s, ∃ j, j + 2 ≤ k ∧ w ∈ L j
  swap
  · -- no tail: the whole prefix is forward-closed
    push Not at htail
    refine cv_diag L free sub r3 rq k2 kr depth size narrow disj quota ?_ step pred
    intro i hi ik v vm y ym
    by_cases low : i + 2 ≤ k
    · exact keep i hi low v vm ym
    · obtain ⟨j, jle, yj⟩ := step i hi ik.le v vm y ym
      rcases (show j + 2 ≤ k ∨ j = i ∨ j = i + 1 by omega) with h1 | h1 | h1
      · exact absurd yj (htail v (by rwa [show k - 1 = i by omega]) y ym j h1)
      · exact mem_union_left _ (h1 ▸ yj)
      · exact mem_union_right _ (h1 ▸ yj)
  obtain ⟨s, sA, w, wo, js, jsk, wL⟩ := htail
  have sw := (mem_outN.mp wo).2
  have wV := (mem_outN.mp wo).1
  have sV := sub _ sA
  have noRoot : ∀ a ∈ L (k-1), ∀ y ∈ outN D V a, y ∉ L 0 := by
    intro a am y ym y0
    have e := walk_zero (depth 0 (by omega) y y0)
    have wk := depth (k-1) (by omega) a am
    rw [e] at wk
    exact free y (k-1+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)
  have tailfar : ∀ a ∈ L (k-1), ∀ y ∈ outN D V a, ¬ ∃ n, n ≤ r - 1 ∧ Walk D V y a n := by
    rintro a am y ym ⟨n, hn, wk⟩
    exact free y (n+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)
  have js1 : 1 ≤ js := by
    rcases Nat.eq_zero_or_pos js with h | h
    · exact absurd (h ▸ wL) (noRoot s sA w wo)
    · exact h
  have k3 : 3 ≤ k := by omega
  -- rigid reach from the back head `w`
  have reachS := rigid_reach L free sub (by omega) rq jsk (by omega)
    (fun i a b => size i (by omega) (by omega)) (fun i a b => quota i (by omega) (by omega))
    (fun i a b => keep i (by omega) (by omega)) wL sA (tailfar s sA w wo)
  have noIntoS : ∀ a ∈ L (k-1), a ≠ s → ¬ D a s = true := by
    intro a am as h
    obtain ⟨n, hn, wk⟩ := reachS a am as
    exact free w (n+1+1) (by omega) (by omega) ((wk.snoc sV h).snoc wV sw)
  -- an injective rank on `L (k-2)` and the fan set of `s`
  obtain ⟨h0, hr, inj⟩ := exists_rank_inj (D := D) (L (k-2)) (free.mono_set (sub _))
    (by rw [size (k-2) (by omega) (by omega)]; exact rq)
  obtain ⟨v0, v0m, big, fanp⟩ := fan_set L free sub (by omega) rq jsk
    (fun i a b => size i (by omega) (by omega)) (fun i a b => quota i (by omega) (by omega))
    (fun i a b => keep i (by omega) (by omega)) h0 hr inj wL sA (by omega) (tailfar s sA w wo)
  have contraFan : ∀ uu ∈ L (k-2), ∀ a ∈ L (k-1), a ≠ s → ¬ D uu a = true →
      (above h0 (L (k-2)) uu).card + (k-1-js) ≤ r → False := by
    intro uu um a am as nd hab
    by_cases hc : h0 v0 ≤ h0 uu
    · exact nd (fanp uu um hc a am as)
    · have := below_fan (Y := L (k-2)) v0m (by omega : h0 uu < h0 v0)
      omega
  -- `s` is the only tail
  have uniq : ∀ a ∈ L (k-1), a ≠ s → ∀ y ∈ outN D V a, ∀ j, j + 2 ≤ k → y ∉ L j := by
    intro a am as y ym j jk yj
    have j1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact absurd (h ▸ yj) (noRoot a am y ym)
      · exact h
    obtain ⟨uu, um, nd, hab⟩ := far_low L free sub (by omega) rq jk
      (fun i a b => size i (by omega) (by omega)) (fun i a b => quota i (by omega) (by omega))
      (fun i a b => keep i (by omega) (by omega)) h0 hr yj am (N := r - 1) (by omega)
      (tailfar a am y ym)
    exact contraFan uu um a am as nd (by omega)
  -- delete the tail
  set A' := (L (k-1)).erase s with hA'
  have hA := size (k-1) (by omega) (by omega)
  have A'card : A'.card = r - 1 := by rw [hA', card_erase_of_mem sA, hA]
  have keepA' : ∀ a ∈ A', outN D V a ⊆ A' ∪ L k := by
    intro a am y ym
    obtain ⟨as, aA⟩ := mem_erase.mp am
    obtain ⟨j, jle, yj⟩ := step (k-1) (by omega) (by omega) a aA y ym
    rcases (show j + 2 ≤ k ∨ j = k - 1 ∨ j = k by omega) with h1 | h1 | h1
    · exact absurd yj (uniq a aA as y ym j h1)
    · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1 ▸ yj⟩)
      rintro rfl
      exact noIntoS a aA as (mem_outN.mp ym).2
    · exact mem_union_right _ (h1 ▸ yj)
  have A'ne : A'.Nonempty := by rw [← card_pos, A'card]; omega
  obtain ⟨as_, asm, ash⟩ := exists_sink (free.mono_set ((erase_subset _ _).trans (sub (k-1))))
    A'ne (by rw [A'card]; omega)
  obtain ⟨asne, asA⟩ := mem_erase.mp asm
  have allB : ∀ z ∈ L k, D as_ z = true := by
    have sub1 : outN D V as_ ⊆ L k := by
      intro y ym
      rcases mem_union.mp (keepA' as_ asm ym) with h | h
      · exact absurd (mem_outN.mp ym).2 (ash y h)
      · exact h
    have eq := eq_of_subset_of_card_le sub1
      (narrow.trans (quota (k-1) (by omega) (by omega) as_ asA))
    intro z zm
    rw [← eq] at zm
    exact (mem_outN.mp zm).2
  by_contra hno
  push Not at hno
  have degB : ∀ z ∈ L k, (outN D (A' ∪ L k) z).Nonempty := by
    intro z zm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (hno z zm)
    obtain ⟨j, jle, yj⟩ := step k (by omega) le_rfl z zm y ym
    have zy := (mem_outN.mp ym).2
    have yV := (mem_outN.mp ym).1
    have az := allB z zm
    have zV := sub k zm
    refine ⟨y, mem_outN.mpr ⟨?_, zy⟩⟩
    rcases (show j + 2 ≤ k ∨ j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1 | h1
    · exfalso
      rcases Nat.eq_zero_or_pos j with hj | jpos
      · have e := walk_zero (depth 0 (by omega) y (hj ▸ yj))
        have wk := depth (k-1) (by omega) as_ asA
        rw [e] at wk
        exact free y (k-1+1+1) (by omega) (by omega) ((wk.snoc zV az).snoc yV zy)
      · have fary : ¬ ∃ n, n ≤ r - 2 ∧ Walk D V y as_ n := by
          rintro ⟨n, hn, wk⟩
          exact free y (n+1+1) (by omega) (by omega) ((wk.snoc zV az).snoc yV zy)
        obtain ⟨uu, um, nd, hab⟩ := far_low L free sub (by omega) rq h1
          (fun i a b => size i (by omega) (by omega)) (fun i a b => quota i (by omega) (by omega))
          (fun i a b => keep i (by omega) (by omega)) h0 hr yj asA (N := r - 2) (by omega) fary
        exact contraFan uu um as_ asA asne nd (by omega)
    · by_cases e : y = s
      · exfalso
        obtain ⟨n, hn, wk⟩ := reachS as_ asA asne
        have zs : D z s = true := by rw [← e]; exact zy
        exact free w (n+1+1+1) (by omega) (by omega) (((wk.snoc zV az).snoc sV zs).snoc wV sw)
      · exact mem_union_left _ (mem_erase.mpr ⟨e, h1 ▸ yj⟩)
    · exact mem_union_right _ (h1 ▸ yj)
    · exact absurd (h1 ▸ yj) yn
  have disj' : Disjoint A' (L k) := disjoint_of_subset_left (erase_subset _ _) disj
  refine local_cv (r := r - 1) disj'
    (free.mono_set (union_subset ((erase_subset _ _).trans (sub _)) (sub k))) (by omega)
    (by omega) A'card (narrow.trans rq) ?_ degB
  intro a am
  have s1 : outN D V a ⊆ outN D (A' ∪ L k) a :=
    fun y ym => mem_outN.mpr ⟨keepA' a am ym, (mem_outN.mp ym).2⟩
  have := card_le_card s1
  have := quota (k-1) (by omega) (by omega) a (mem_erase.mp am).2
  omega

/-! ## Diag2, part 1: reach through layers with a fan or forward step (claude, 29 Nov) -/

/-- Reach invariant at a layer `X` with rank `h`: a vertex reached within `d` with at most
`r - d - 2` vertices above it, or all of `X` reached within `d + 1`. -/
def RInv (D : CH.Digraph) (V : Finset ℕ) (r y : ℕ) (X : Finset ℕ) (h : ℕ → ℕ) (d : ℕ) : Prop :=
  (∃ x ∈ X, Near D V y d x ∧ (above h X x).card + d + 2 ≤ r) ∨ (∀ z ∈ X, Near D V y (d+1) z)

/-- A vertex with no head in `X`, at least `r` heads, all in `X ∪ X'`, `|X'| ≤ r`: it points to
all of `X'`. -/
theorem all_next {D : CH.Digraph} {V X X' : Finset ℕ} {r v : ℕ}
    (hv : outN D V v ⊆ X ∪ X') (qv : r ≤ (outN D V v).card) (hX' : X'.card ≤ r)
    (zero : ∀ w ∈ X, ¬ D v w = true) : ∀ z ∈ X', D v z = true := by
  classical
  have s1 : outN D V v ⊆ X' := by
    intro z zm
    rcases mem_union.mp (hv zm) with h | h
    · exact absurd (mem_outN.mp zm).2 (zero z h)
    · exact h
  have eq := eq_of_subset_of_card_le s1 (hX'.trans qv)
  intro z zm
  rw [← eq] at zm
  exact (mem_outN.mp zm).2

/-- The top of a rank has no head in its set. -/
theorem top_sink {D : CH.Digraph} {X : Finset ℕ} {h : ℕ → ℕ}
    (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) (ne : X.Nonempty) :
    ∃ x0 ∈ X, ∀ w ∈ X, ¬ D x0 w = true := by
  obtain ⟨x0, xm, hx⟩ := exists_max_image X h ne
  exact ⟨x0, xm, fun w wm arc => by have := hr x0 xm w wm arc; have := hx w wm; omega⟩

/-- Descent along top in-layer heads reaches a vertex with no head in `X`. -/
theorem descend_sink {D : CH.Digraph} {V X : Finset ℕ} {h : ℕ → ℕ} {y : ℕ}
    (XV : X ⊆ V) (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) :
    ∀ c, ∀ x ∈ X, ∀ n, Near D V y n x → (above h X x).card ≤ c →
      ∃ x0 ∈ X, Near D V y (n + c) x0 ∧ ∀ w ∈ X, ¬ D x0 w = true := by
  classical
  intro c
  induction c with
  | zero =>
    intro x xm n nx hc
    refine ⟨x, xm, nx, fun w wm arc => ?_⟩
    have : w ∈ above h X x := mem_filter.mpr ⟨wm, hr x xm w wm arc⟩
    have := card_pos.mpr ⟨w, this⟩
    omega
  | succ c ih =>
    intro x xm n nx hc
    by_cases hs : ∀ w ∈ X, ¬ D x w = true
    · exact ⟨x, xm, nx.mono (by omega), hs⟩
    push Not at hs
    obtain ⟨w, wm, arc⟩ := hs
    have ne : (outN D V x ∩ X).Nonempty := ⟨w, mem_inter.mpr ⟨mem_outN.mpr ⟨XV wm, arc⟩, wm⟩⟩
    obtain ⟨w', wm', le⟩ := exists_head h (X := X) (x := x) inter_subset_right ne
      (fun z zm => hr x xm z (mem_inter.mp zm).2 (mem_outN.mp (mem_inter.mp zm).1).2)
    have pos := card_pos.mpr ne
    obtain ⟨x0, x0m, n0, s0⟩ := ih w' (mem_inter.mp wm').2 (n+1)
      (nx.next (mem_inter.mp wm').1) (by omega)
    exact ⟨x0, x0m, n0.mono (by omega), s0⟩

/-- Forward step of the reach invariant. -/
theorem rinv_fwd {D : CH.Digraph} {V X X' : Finset ℕ} {r y d : ℕ} {h h' : ℕ → ℕ}
    (XV : X ⊆ V) (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w)
    (ne : X.Nonempty) (hX' : X'.card ≤ r) (X'V : X' ⊆ V)
    (fwd : ∀ v ∈ X, r ≤ (outN D V v).card ∧ outN D V v ⊆ X ∪ X')
    (g : RInv D V r y X h d) : RInv D V r y X' h' (d+1) := by
  classical
  have allz : ∀ x0 ∈ X, ∀ n, Near D V y n x0 → (∀ w ∈ X, ¬ D x0 w = true) →
      ∀ z ∈ X', Near D V y (n+1) z := by
    intro x0 x0m n n0 s0 z zm
    have all := all_next (fwd x0 x0m).2 (fwd x0 x0m).1 hX' s0
    exact n0.next (mem_outN.mpr ⟨X'V zm, all z zm⟩)
  rcases g with ⟨x, xm, nx, cx⟩ | full
  · have dle : (outN D V x ∩ X).card ≤ (above h X x).card := by
      apply card_le_card; intro w wm
      exact mem_filter.mpr ⟨(mem_inter.mp wm).2,
        hr x xm w (mem_inter.mp wm).2 (mem_outN.mp (mem_inter.mp wm).1).2⟩
    have sp : outN D V x ⊆ (outN D V x ∩ X) ∪ (outN D V x ∩ X') := by
      intro z zm
      rcases mem_union.mp ((fwd x xm).2 zm) with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨zm, h1⟩)
    have c1 := (card_le_card sp).trans (card_union_le _ _)
    have q1 := (fwd x xm).1
    by_cases lt : (outN D V x ∩ X).card < (above h X x).card
    · left
      have ne' : (outN D V x ∩ X').Nonempty := card_pos.mp (by omega)
      obtain ⟨z, zm, le⟩ := exists_top h' (X := X') inter_subset_right ne'
      exact ⟨z, (mem_inter.mp zm).2, nx.next (mem_inter.mp zm).1, by omega⟩
    · right
      by_cases z0 : (outN D V x ∩ X).card = 0
      · have s0 : ∀ w ∈ X, ¬ D x w = true := by
          intro w wm arc
          have : w ∈ outN D V x ∩ X := mem_inter.mpr ⟨mem_outN.mpr ⟨XV wm, arc⟩, wm⟩
          rw [card_eq_zero] at z0; rw [z0] at this; simp at this
        intro z zm
        exact (allz x xm d nx s0 z zm).mono (by omega)
      · obtain ⟨w', wm', le⟩ := exists_head h (X := X) (H := outN D V x ∩ X) (x := x) inter_subset_right
          (card_pos.mp (by omega))
          (fun z zm => hr x xm z (mem_inter.mp zm).2 (mem_outN.mp (mem_inter.mp zm).1).2)
        have s0 : ∀ w ∈ X, ¬ D w' w = true := by
          intro w wm arc
          have : w ∈ above h X w' := mem_filter.mpr ⟨wm, hr w' (mem_inter.mp wm').2 w wm arc⟩
          have := card_pos.mpr ⟨w, this⟩
          omega
        exact allz w' (mem_inter.mp wm').2 (d+1) (nx.next (mem_inter.mp wm').1) s0
  · right
    obtain ⟨x0, x0m, s0⟩ := top_sink hr ne
    exact allz x0 x0m (d+1) (full x0 x0m) s0

/-- Fan step of the reach invariant: every vertex of `X` points to all of `X'`. -/
theorem rinv_fan {D : CH.Digraph} {V X X' : Finset ℕ} {r y d : ℕ} {h h' : ℕ → ℕ}
    (X'V : X' ⊆ V) (ne : X.Nonempty) (fan : ∀ v ∈ X, ∀ z ∈ X', D v z = true)
    (g : RInv D V r y X h d) : RInv D V r y X' h' (d+1) := by
  right
  intro z zm
  rcases g with ⟨x, xm, nx, -⟩ | full
  · exact (nx.next (mem_outN.mpr ⟨X'V zm, fan x xm z zm⟩)).mono (by omega)
  · obtain ⟨x, xm⟩ := ne
    exact (full x xm).next (mem_outN.mpr ⟨X'V zm, fan x xm z zm⟩)

/-- From the reach invariant, a vertex of `X` with no head in `X`, reached within `r - 2`. -/
theorem rinv_sink {D : CH.Digraph} {V X : Finset ℕ} {r y d : ℕ} {h : ℕ → ℕ}
    (XV : X ⊆ V) (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) (ne : X.Nonempty)
    (hd : d + 1 ≤ r - 2) (g : RInv D V r y X h d) :
    ∃ x0 ∈ X, Near D V y (r-2) x0 ∧ ∀ w ∈ X, ¬ D x0 w = true := by
  rcases g with ⟨x, xm, nx, cx⟩ | full
  · obtain ⟨x0, x0m, n0, s0⟩ := descend_sink XV hr _ x xm d nx le_rfl
    exact ⟨x0, x0m, n0.mono (by omega), s0⟩
  · obtain ⟨x0, x0m, s0⟩ := top_sink hr ne
    exact ⟨x0, x0m, (full x0 x0m).mono (by omega), s0⟩

/-- **Reach up.** Layers `M a … M m`, each step either forward (out-degree `≥ r`, heads in the
layer and the next, next layer of size `≤ r`) or a full fan. From the reach invariant at `M a`
with offset `d0`, `m - a + d0 + 1 ≤ r - 2`: a vertex of `M m` with no head in `M m`, reached
within `r - 2`. -/
theorem reach_up {D : CH.Digraph} {V : Finset ℕ} {r y : ℕ} (M : ℕ → Finset ℕ) (h : ℕ → ℕ → ℕ)
    (a m d0 : ℕ) (am : a ≤ m) (MV : ∀ l, M l ⊆ V)
    (rank : ∀ l, a ≤ l → l ≤ m → ∀ x ∈ M l, ∀ w ∈ M l, D x w = true → h l x < h l w)
    (ne : ∀ l, a ≤ l → l ≤ m → (M l).Nonempty)
    (sz : ∀ l, a < l → l ≤ m → (M l).card ≤ r)
    (stp : ∀ l, a ≤ l → l < m →
      (∀ v ∈ M l, r ≤ (outN D V v).card ∧ outN D V v ⊆ M l ∪ M (l+1)) ∨
      (∀ v ∈ M l, ∀ z ∈ M (l+1), D v z = true))
    (start : RInv D V r y (M a) (h a) d0) (fin : m - a + d0 + 1 ≤ r - 2) :
    ∃ x0 ∈ M m, Near D V y (r-2) x0 ∧ ∀ w ∈ M m, ¬ D x0 w = true := by
  have inv : ∀ t, a + t ≤ m → RInv D V r y (M (a+t)) (h (a+t)) (d0 + t) := by
    intro t
    induction t with
    | zero => intro _; simpa using start
    | succ t ih =>
      intro ht
      have g := ih (by omega)
      rw [show a + (t+1) = a + t + 1 by omega, show d0 + (t+1) = d0 + t + 1 by omega]
      rcases stp (a+t) (by omega) (by omega) with fwd | fan
      · exact rinv_fwd (MV _) (rank (a+t) (by omega) (by omega)) (ne _ (by omega) (by omega))
          (sz _ (by omega) (by omega)) (MV _) fwd g
      · exact rinv_fan (MV _) (ne _ (by omega) (by omega)) fan g
  have g := inv (m - a) (by omega)
  rw [show a + (m - a) = m by omega] at g
  exact rinv_sink (MV m) (rank m am le_rfl) (ne m am le_rfl) (by omega) g

/-! ## Diag2, part 2: the structure of tails without `keep` (claude, 29 Nov) -/

/-- The diagonal hypotheses with no forward-closed (`keep`) assumption. -/
structure DiagH (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  rq : r ≤ q
  kr : k + 1 ≤ r
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  size : ∀ i, 1 ≤ i → i < k → (L i).card = r
  quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j

/-- `v` is a non-tail of layer `i`: all its heads lie in `L i ∪ L (i+1)`. -/
def NT (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (i v : ℕ) : Prop :=
  outN D V v ⊆ L i ∪ L (i+1)

/-- **Tail facts** for a tail `s` of `L i`: `i ≥ 2`, `L (i-1)` has no tail, every vertex of
`L (i-1)` points to every vertex of `L i \ {s}`, `s` is the only tail of `L i`, no vertex of
`L i` points to `s`, and `s` has a head in `L (i-1)`. -/
def TF (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (i s : ℕ) : Prop :=
  2 ≤ i ∧ (∀ v ∈ L (i-1), NT D V L (i-1) v) ∧
  (∀ v ∈ L (i-1), ∀ a ∈ L i, a ≠ s → D v a = true) ∧
  (∀ a ∈ L i, a ≠ s → NT D V L i a) ∧
  (∀ a ∈ L i, a ≠ s → ¬ D a s = true) ∧
  (∃ w ∈ L (i-1), D s w = true)

/-- Two forbidden heads force two in-layer heads. -/
theorem Y_in_pos2 {D : CH.Digraph} {V Y A : Finset ℕ} {r : ℕ}
    (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v a0 a1 : ℕ} (vm : v ∈ Y) (a0A : a0 ∈ A) (a1A : a1 ∈ A) (ne : a0 ≠ a1)
    (n0 : ¬ D v a0 = true) (n1 : ¬ D v a1 = true) (r2 : 2 ≤ r) :
    2 ≤ (outN D V v ∩ Y).card := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have s2 : outN D V v ∩ A ⊆ (A.erase a0).erase a1 := by
    intro z zm
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩⟩
    · rintro rfl; exact n1 (mem_outN.mp (mem_inter.mp zm).1).2
    · rintro rfl; exact n0 (mem_outN.mp (mem_inter.mp zm).1).2
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have c2 := card_le_card s2
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, a1A⟩), card_erase_of_mem a0A, hA] at c2
  have := qY v vm
  omega

/-- **Two-target chain.** If vertices reached within `n` miss `a0` while `n + 3 ≤ r` and miss
`a1` while `n + 4 ≤ r`, then a vertex reached within `n` has at least `2c + 1` vertices above
it, `n + c + 3 = r`. -/
theorem Y_chain2 {D : CH.Digraph} {V Y A : Finset ℕ} {r : ℕ} {h0 : ℕ → ℕ}
    (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) (r2 : 2 ≤ r)
    {x a0 a1 : ℕ} (a0A : a0 ∈ A) (a1A : a1 ∈ A) (ne : a0 ≠ a1)
    (nop0 : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 3 ≤ r → ¬ D v a0 = true)
    (nop1 : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 4 ≤ r → ¬ D v a1 = true) :
    ∀ c, ∀ v ∈ Y, ∀ n, Near D V x n v → n + c + 3 = r → 2 * c + 1 ≤ (above h0 Y v).card := by
  intro c
  induction c with
  | zero =>
    intro v vm n nv hn
    have i1 := Y_in_pos hY qY hA vm a0A (nop0 v vm n nv (by omega))
    have := Y_in_le hr (V := V) vm
    omega
  | succ c ih =>
    intro v vm n nv hn
    have i2 := Y_in_pos2 hY qY hA vm a0A a1A ne (nop0 v vm n nv (by omega))
      (nop1 v vm n nv (by omega)) r2
    obtain ⟨v', vm', nv', -, le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
    have := ih v' vm' (n+1) nv' (by omega)
    omega

/-- **Full fan.** A vertex `w` of a layer `Y` of width `r` whose walks of length `n` (`n + 2 ≤ r`)
never end at a vertex pointing to `s ∈ A`: every vertex of `Y` points to all of `A \ {s}`. -/
theorem fan_full {D : CH.Digraph} {V Y A : Finset ℕ} {r : ℕ} {h0 : ℕ → ℕ}
    (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hYc : Y.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w)
    (inj : ∀ x ∈ Y, ∀ w ∈ Y, h0 x = h0 w → x = w) (r2 : 2 ≤ r) {w s : ℕ} (wm : w ∈ Y)
    (sA : s ∈ A) (nop : ∀ v ∈ Y, ∀ n, Near D V w n v → n + 2 ≤ r → ¬ D v s = true) :
    ∀ y ∈ Y, ∀ a ∈ A, a ≠ s → D y a = true := by
  classical
  have nop' : ∀ v ∈ Y, ∀ n, Near D V w n v → n + 1 ≤ r - 1 → ¬ D v s = true :=
    fun v vm n nv hn => nop v vm n nv (by omega)
  have ch := Y_chain hY qY hA hr sA nop' (r - 2) w wm 0 ⟨0, le_rfl, .refl w⟩ (by omega)
  have i1 := Y_in_pos hY qY hA wm sA (nop w wm 0 ⟨0, le_rfl, .refl w⟩ (by omega))
  have bot : ∀ y ∈ Y, h0 w ≤ h0 y := by
    intro y ym
    by_contra hlt
    push Not at hlt
    have yw : y ≠ w := by rintro rfl; omega
    have s1 : above h0 Y w ⊆ (Y.erase w).erase y := by
      intro z zm
      obtain ⟨zY, zl⟩ := mem_filter.mp zm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, zY⟩⟩
      · rintro rfl; omega
      · rintro rfl; omega
    have := card_le_card s1
    rw [card_erase_of_mem (mem_erase.mpr ⟨yw, ym⟩), card_erase_of_mem wm, hYc] at this
    omega
  have hab : (above h0 Y w).card ≤ (r - 2) + 1 := by
    have := above_card_lt (h := h0) wm; omega
  intro y ym a aA as
  exact Y_upfan hY qY hA hr inj sA nop (r - 2) w wm 0 ⟨0, le_rfl, .refl w⟩ (by omega) hab
    y ym (bot y ym) a aA as

namespace DiagH
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem back (H : DiagH D V L q r k u) {a y n : ℕ} (ay : y ∈ outN D V a)
    (w : Walk D V y a n) (hn : n + 1 ≤ q) : False :=
  H.free y (n+1) (by omega) hn (w.snoc (mem_outN.mp ay).1 (mem_outN.mp ay).2)

theorem back_near (H : DiagH D V L q r k u) {a y n : ℕ} (ay : y ∈ outN D V a)
    (nr : Near D V y n a) (hn : n + 1 ≤ q) : False := by
  obtain ⟨m, hm, w⟩ := nr; exact H.back ay w (by omega)

theorem noRoot (H : DiagH D V L q r k u) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  exact H.back ym wk (by have := H.kr; have := H.rq; omega)

theorem tail_back (H : DiagH D V L q r k u) {i s : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k)
    (sm : s ∈ L i) (ns : ¬ NT D V L i s) :
    ∃ w ∈ outN D V s, ∃ j, 1 ≤ j ∧ j < i ∧ w ∈ L j := by
  obtain ⟨w, wo, wn⟩ := not_subset.mp ns
  obtain ⟨j, jle, wj⟩ := H.step i i1 ik s sm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with h | h
    · exact absurd (h ▸ wj) (H.noRoot i1 ik sm wo)
    · exact h
  · by_contra hc
    rcases (show j = i ∨ j = i + 1 by omega) with h | h
    · exact wn (mem_union_left _ (h ▸ wj))
    · exact wn (mem_union_right _ (h ▸ wj))

/-- Forward walks through layers without tails. -/
theorem fwd (H : DiagH D V L q r k u) {j : ℕ} (j1 : 1 ≤ j) :
    ∀ d, j + d ≤ k - 1 → (∀ l, j ≤ l → l < j + d → ∀ v ∈ L l, NT D V L l v) →
      ∀ x ∈ L j, ∃ y ∈ L (j + d), Walk D V x y d := by
  classical
  intro d
  induction d with
  | zero => intro _ _ x xm; exact ⟨x, by simpa using xm, .refl x⟩
  | succ d ih =>
    intro hd nt x xm
    obtain ⟨y, ym, w⟩ := ih (by omega) (fun l a b => nt l a (by omega)) x xm
    have hy : ∃ z ∈ outN D V y, z ∈ L (j + d + 1) := by
      by_contra h
      push Not at h
      have sub : outN D V y ⊆ (L (j + d)).erase y := by
        intro z zm
        rcases mem_union.mp (nt (j+d) (by omega) (by omega) y ym zm) with h1 | h1
        · refine mem_erase.mpr ⟨?_, h1⟩
          rintro rfl
          exact H.free z 1 le_rfl (by have := H.r3; have := H.rq; omega)
            (.step (mem_outN.mp zm).1 (mem_outN.mp zm).2 (.refl z))
        · exact absurd h1 (h z zm)
      have := card_le_card sub
      rw [card_erase_of_mem ym, H.size (j+d) (by omega) (by omega)] at this
      have := H.quota (j+d) (by omega) (by omega) y ym
      have := H.r3
      omega
    obtain ⟨z, zm, zl⟩ := hy
    exact ⟨z, by simpa [Nat.add_assoc] using zl, w.snoc (mem_outN.mp zm).1 (mem_outN.mp zm).2⟩

/-- **Reach past a tailed layer.** If some layer in `[j, m]` has a tail and the tail facts hold up
to `m`, every `y ∈ L j` reaches every vertex of `L (m+1)` within `r - 1` (`|L (m+1)| ≤ r`). -/
theorem reach_next (H : DiagH D V L q r k u) {m j y : ℕ} (mk : m + 1 ≤ k)
    (IH : ∀ i, 1 ≤ i → i ≤ m → ∀ s ∈ L i, ¬ NT D V L i s → TF D V L i s)
    (j1 : 1 ≤ j) (jm : j ≤ m) (ym : y ∈ L j)
    (tl : ∃ i1, j ≤ i1 ∧ i1 ≤ m ∧ ∃ s1 ∈ L i1, ¬ NT D V L i1 s1)
    (hnext : (L (m+1)).card ≤ r) :
    ∀ z ∈ L (m+1), Near D V y (r-1) z := by
  classical
  have r3 := H.r3; have kr := H.kr; have rq := H.rq
  have ex : ∃ i1, j ≤ i1 ∧ i1 ≤ m ∧ ∃ s1 ∈ L i1, ¬ NT D V L i1 s1 := tl
  obtain ⟨ji1, i1m, s1, s1m, ns1⟩ := Nat.find_spec ex
  have below : ∀ l, j ≤ l → l < Nat.find ex → ∀ v ∈ L l, NT D V L l v := by
    intro l jl li v vm
    by_contra hv
    exact Nat.find_min ex li ⟨jl, by omega, v, vm, hv⟩
  generalize hi1 : Nat.find ex = i1 at ji1 i1m s1m ns1 below
  obtain ⟨i12, -, fan1, uniq1, -, w1, w1m, sw1⟩ := IH i1 (by omega) i1m s1 s1m ns1
  -- the layers without their tail
  let M : ℕ → Finset ℕ := fun l => (L l).filter (fun v => NT D V L l v)
  have MV : ∀ l, M l ⊆ V := fun l => (filter_subset _ _).trans (H.sub l)
  have memM : ∀ l v, v ∈ M l ↔ v ∈ L l ∧ NT D V L l v := fun l v => mem_filter
  have szM : ∀ l, 1 ≤ l → l ≤ m → (M l).card ≤ r := fun l a b =>
    (card_le_card (filter_subset _ _)).trans (H.size l a (by omega)).le
  have neM : ∀ l, 1 ≤ l → l ≤ m → (M l).Nonempty := by
    intro l a b
    by_cases tl' : ∃ s ∈ L l, ¬ NT D V L l s
    · obtain ⟨s, sm, ns⟩ := tl'
      obtain ⟨-, -, -, un, -⟩ := IH l a b s sm ns
      have : ((L l).erase s).Nonempty := by
        rw [← card_pos, card_erase_of_mem sm, H.size l a (by omega)]; omega
      obtain ⟨v, vm⟩ := this
      exact ⟨v, (memM l v).mpr ⟨(mem_erase.mp vm).2,
        un v (mem_erase.mp vm).2 (mem_erase.mp vm).1⟩⟩
    · push Not at tl'
      obtain ⟨v, vm⟩ := card_pos.mp (by rw [H.size l a (by omega)]; omega : 0 < (L l).card)
      exact ⟨v, (memM l v).mpr ⟨vm, tl' v vm⟩⟩
  have ranks : ∀ l, ∃ g : ℕ → ℕ, 1 ≤ l → l ≤ m →
      ∀ x ∈ M l, ∀ w ∈ M l, D x w = true → g x < g w := by
    intro l
    by_cases hl : 1 ≤ l ∧ l ≤ m
    · obtain ⟨g, hg⟩ := exists_rank (M l) (H.free.mono_set (MV l))
        ((szM l hl.1 hl.2).trans rq)
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨fun _ => 0, fun a b => absurd ⟨a, b⟩ hl⟩
  choose g hg using ranks
  have stp : ∀ l, i1 ≤ l → l < m →
      (∀ v ∈ M l, r ≤ (outN D V v).card ∧ outN D V v ⊆ M l ∪ M (l+1)) ∨
      (∀ v ∈ M l, ∀ z ∈ M (l+1), D v z = true) := by
    intro l il lm
    by_cases tn : ∃ s ∈ L (l+1), ¬ NT D V L (l+1) s
    · right
      obtain ⟨s, sm, ns⟩ := tn
      obtain ⟨-, -, fan, -, -, -⟩ := IH (l+1) (by omega) (by omega) s sm ns
      intro v vm z zm
      obtain ⟨vL, -⟩ := (memM l v).mp vm
      obtain ⟨zL, zN⟩ := (memM (l+1) z).mp zm
      refine fan v (by simpa using vL) z zL ?_
      rintro rfl; exact ns zN
    · left
      push Not at tn
      intro v vm
      obtain ⟨vL, vN⟩ := (memM l v).mp vm
      refine ⟨H.quota l (by omega) (by omega) v vL, ?_⟩
      intro y' ym'
      rcases mem_union.mp (vN ym') with h1 | h1
      · by_cases yN : NT D V L l y'
        · exact mem_union_left _ ((memM l y').mpr ⟨h1, yN⟩)
        · exfalso
          obtain ⟨-, -, -, -, noin, -⟩ := IH l (by omega) (by omega) y' h1 yN
          refine noin v vL ?_ (mem_outN.mp ym').2
          rintro rfl; exact yN vN
      · exact mem_union_right _ ((memM (l+1) y').mpr ⟨h1, tn y' h1⟩)
  have fanM : ∀ v ∈ L (i1 - 1), ∀ z ∈ M i1, D v z = true := by
    intro v vm z zm
    obtain ⟨zL, zN⟩ := (memM i1 z).mp zm
    exact fan1 v vm z zL (by rintro rfl; exact ns1 zN)
  have start : ∃ d0, RInv D V r y (M i1) (g i1) d0 ∧ m - i1 + d0 + 1 ≤ r - 2 := by
    rcases Nat.lt_or_ge j i1 with lt | ge
    · -- walk up to `L (i1 - 1)`, then fan
      obtain ⟨v, vm, wk⟩ := H.fwd j1 (i1 - 1 - j) (by omega)
        (fun l a b => below l a (by omega)) y ym
      rw [show j + (i1 - 1 - j) = i1 - 1 by omega] at vm
      refine ⟨i1 - 1 - j, Or.inr (fun z zm => ?_), by omega⟩
      exact ⟨i1 - 1 - j + 1, by omega, wk.snoc (MV i1 zm) (fanM v vm z zm)⟩
    · have ym' : y ∈ L i1 := by rwa [show i1 = j by omega]
      by_cases ys : y = s1
      · refine ⟨1, Or.inr (fun z zm => ?_), by omega⟩
        rw [ys]
        exact ⟨2, le_rfl, .step (H.sub _ w1m) sw1 (.step (MV i1 zm) (fanM w1 w1m z zm) (.refl z))⟩
      · have yM : y ∈ M i1 := (memM i1 y).mpr ⟨ym', uniq1 y ym' ys⟩
        have Msub : M i1 ⊆ (L i1).erase s1 := fun v vm =>
          mem_erase.mpr ⟨fun e => ns1 (e ▸ ((memM i1 v).mp vm).2), ((memM i1 v).mp vm).1⟩
        have c1 := card_le_card Msub
        rw [card_erase_of_mem s1m, H.size i1 (by omega) (by omega)] at c1
        have c2 := above_card_lt (h := g i1) yM
        refine ⟨0, Or.inl ⟨y, yM, ⟨0, le_rfl, .refl y⟩, by omega⟩, by omega⟩
  obtain ⟨d0, st, fin⟩ := start
  obtain ⟨x0, x0m, n0, s0⟩ := reach_up M g i1 m d0 i1m MV
    (fun l a b => hg l (by omega) b) (fun l a b => neM l (by omega) b)
    (fun l a b => szM l (by omega) b) stp st fin
  obtain ⟨x0L, x0N⟩ := (memM m x0).mp x0m
  have up : outN D V x0 ⊆ L (m+1) := by
    intro y' ym'
    rcases mem_union.mp (x0N ym') with h1 | h1
    · exfalso
      by_cases yN : NT D V L m y'
      · exact s0 y' ((memM m y').mpr ⟨h1, yN⟩) (mem_outN.mp ym').2
      · obtain ⟨-, -, -, -, noin, -⟩ := IH m (by omega) le_rfl y' h1 yN
        exact noin x0 x0L (by rintro rfl; exact yN x0N) (mem_outN.mp ym').2
    · exact h1
  have eq := eq_of_subset_of_card_le up
    (hnext.trans (H.quota m (by omega) (by omega) x0 x0L))
  intro z zm
  rw [← eq] at zm
  exact (n0.next zm).mono (by omega)

/-- **Back heads lie one layer down.** For a tail `s` of `L i` (tail facts below `i`), every back
head lies in `L (i-1)`, and the layers from it to `L (i-1)` have no tails. -/
theorem tail_core (H : DiagH D V L q r k u) {i s : ℕ} (ik : i < k)
    (IH : ∀ i', 1 ≤ i' → i' < i → ∀ s' ∈ L i', ¬ NT D V L i' s' → TF D V L i' s')
    (sm : s ∈ L i) {w j : ℕ} (wo : w ∈ outN D V s) (j1 : 1 ≤ j) (ji : j < i) (wj : w ∈ L j) :
    j + 1 = i ∧ ∀ l, j ≤ l → l < i → ∀ v ∈ L l, NT D V L l v := by
  classical
  have r3 := H.r3; have kr := H.kr; have rq := H.rq
  have farS : ∀ n, Near D V w n s → n + 1 ≤ q → False := fun n nr hn => H.back_near wo nr hn
  -- no tailed layer in `[j, i)`
  have A : ∀ l, j ≤ l → l < i → ∀ v ∈ L l, NT D V L l v := by
    intro l jl li v vm
    by_contra hv
    have := H.reach_next (m := i - 1) (by omega) (fun i' a b => IH i' a (by omega)) j1
      (by omega) wj ⟨l, jl, by omega, v, vm, hv⟩
      (le_of_eq (by rw [show i - 1 + 1 = i by omega]; exact H.size i (by omega) ik))
      s (by rwa [show i - 1 + 1 = i by omega])
    exact farS (r-1) this (by omega)
  refine ⟨?_, A⟩
  by_contra hji
  have i3 : j + 2 ≤ i := by omega
  have hY : ∀ v ∈ L (i-2), outN D V v ⊆ L (i-2) ∪ L (i-1) := by
    intro v vm
    have this : outN D V v ⊆ L (i-2) ∪ L (i-2+1) := A (i-2) (by omega) (by omega) v vm
    rwa [show i - 2 + 1 = i - 1 by omega] at this
  have qY : ∀ v ∈ L (i-2), r ≤ (outN D V v).card := H.quota (i-2) (by omega) (by omega)
  have hA : (L (i-1)).card = r := H.size (i-1) (by omega) (by omega)
  have hZ : (L i).card = r := H.size i (by omega) ik
  have AV := H.sub (i-1)
  have ntA : ∀ v ∈ L (i-1), NT D V L (i-1) v := A (i-1) (by omega) (by omega)
  -- the two top vertices of `L (i-1)`
  obtain ⟨a0, a0m, a0s⟩ := exists_sink (H.free.mono_set AV)
    (card_pos.mp (by rw [hA]; omega)) (by rw [hA]; exact rq)
  have a0s' : D a0 s = true := by
    have s1 : outN D V a0 ⊆ L i := by
      intro z zm
      rcases mem_union.mp (ntA a0 a0m zm) with h1 | h1
      · exact absurd (mem_outN.mp zm).2 (a0s z h1)
      · rwa [show i - 1 + 1 = i by omega] at h1
    have eq := eq_of_subset_of_card_le s1
      (by rw [hZ]; exact H.quota (i-1) (by omega) (by omega) a0 a0m)
    have : s ∈ outN D V a0 := by rw [eq]; exact sm
    exact (mem_outN.mp this).2
  obtain ⟨a1, a1m, a1s⟩ := exists_sink (H.free.mono_set ((erase_subset _ _).trans AV))
    (by rw [← card_pos, card_erase_of_mem a0m, hA]; omega)
    ((card_le_card (erase_subset _ _)).trans (by rw [hA]; exact rq))
  obtain ⟨a1ne, a1A⟩ := mem_erase.mp a1m
  have a1or : D a1 a0 = true ∨ D a1 s = true := by
    by_contra hc
    rw [not_or] at hc
    have s1 : outN D V a1 ⊆ (L i).erase s := by
      intro z zm
      rcases mem_union.mp (ntA a1 a1A zm) with h1 | h1
      · exfalso
        by_cases za : z = a0
        · exact hc.1 (za ▸ (mem_outN.mp zm).2)
        · exact a1s z (mem_erase.mpr ⟨za, h1⟩) (mem_outN.mp zm).2
      · refine mem_erase.mpr ⟨?_, by rwa [show i - 1 + 1 = i by omega] at h1⟩
        rintro rfl; exact hc.2 (mem_outN.mp zm).2
    have := card_le_card s1
    rw [card_erase_of_mem sm, hZ] at this
    have := H.quota (i-1) (by omega) (by omega) a1 a1A
    omega
  have sV := H.sub i sm
  have F0 : ∀ v ∈ L (i-2), ∀ n, Near D V w n v → n + 3 ≤ r → ¬ D v a0 = true := by
    intro v vm n nv hn va
    exact farS (n+1+1) ((nv.next (mem_outN.mpr ⟨AV a0m, va⟩)).next
      (mem_outN.mpr ⟨sV, a0s'⟩)) (by omega)
  have F1 : ∀ v ∈ L (i-2), ∀ n, Near D V w n v → n + 4 ≤ r → ¬ D v a1 = true := by
    intro v vm n nv hn va
    have n1 := nv.next (mem_outN.mpr ⟨AV a1A, va⟩)
    rcases a1or with h1 | h1
    · exact farS (n+1+1+1) ((n1.next (mem_outN.mpr ⟨AV a0m, h1⟩)).next
        (mem_outN.mpr ⟨sV, a0s'⟩)) (by omega)
    · exact farS (n+1+1) (n1.next (mem_outN.mpr ⟨sV, h1⟩)) (by omega)
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (i-2)) (H.free.mono_set (H.sub _))
    (by rw [H.size (i-2) (by omega) (by omega)]; exact rq)
  have cl := climb L H.free H.sub (by omega) rq (j := j) (k := i) i3
    (fun i' a b => H.size i' (by omega) (by omega))
    (fun i' a b => H.quota i' (by omega) (by omega))
    (fun i' a b => A i' a (by omega)) h0 hr wj
  rcases cl with ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · have := Y_chain2 hY qY hA hr (by omega) a0m a1A (Ne.symm a1ne) F0 F1
      (r - 3 - (i-2-j)) v vm (i-2-j) nv (by omega)
    omega
  · have z0 : (outN D V v ∩ L (i-2)).card = 0 := by
      have := Y_in_le hr (V := V) vm; omega
    have := Y_fan0 hY qY hA vm z0 a0 a0m
    exact F0 v vm (i-1-j) nv (by omega) this

/-- **Tail facts.** Every tail of `L 1 … L (k-1)` satisfies `TF`. -/
theorem tail_facts (H : DiagH D V L q r k u) :
    ∀ i, 1 ≤ i → i < k → ∀ s ∈ L i, ¬ NT D V L i s → TF D V L i s := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro i1 ik s sm ns
  have r3 := H.r3; have kr := H.kr; have rq := H.rq
  have IH' : ∀ i', 1 ≤ i' → i' < i → ∀ s' ∈ L i', ¬ NT D V L i' s' → TF D V L i' s' :=
    fun i' a b => IH i' b a (by omega)
  obtain ⟨w, wo, j, j1, ji, wj⟩ := H.tail_back i1 ik.le sm ns
  obtain ⟨e, A⟩ := H.tail_core ik IH' sm wo j1 ji wj
  have wm : w ∈ L (i-1) := by rwa [show i - 1 = j by omega]
  have ntP : ∀ v ∈ L (i-1), NT D V L (i-1) v := A (i-1) (by omega) (by omega)
  have hY : ∀ v ∈ L (i-1), outN D V v ⊆ L (i-1) ∪ L i := by
    intro v vm
    have this : outN D V v ⊆ L (i-1) ∪ L (i-1+1) := ntP v vm
    rwa [show i - 1 + 1 = i by omega] at this
  obtain ⟨h0, hr, inj⟩ := exists_rank_inj (D := D) (L (i-1)) (H.free.mono_set (H.sub _))
    (by rw [H.size (i-1) (by omega) (by omega)]; exact rq)
  have fan : ∀ v ∈ L (i-1), ∀ a ∈ L i, a ≠ s → D v a = true :=
    fan_full hY (H.quota (i-1) (by omega) (by omega)) (H.size i (by omega) ik)
      (H.size (i-1) (by omega) (by omega)) hr inj (by omega) wm sm
      (fun v vm n nv hn vs => H.back_near wo (nv.next (mem_outN.mpr ⟨H.sub i sm, vs⟩))
        (by omega))
  refine ⟨by omega, ntP, fan, ?_, ?_, w, wm, (mem_outN.mp wo).2⟩
  · intro a am as
    by_contra hn
    obtain ⟨w', wo', j', j1', ji', wj'⟩ := H.tail_back i1 ik.le am hn
    obtain ⟨e', -⟩ := H.tail_core ik IH' am wo' j1' ji' wj'
    have wm' : w' ∈ L (i-1) := by rwa [show i - 1 = j' by omega]
    have := fan w' wm' a am as
    exact H.free w' (1+1) (by omega) (by omega)
      (.step (H.sub i am) this (.step (mem_outN.mp wo').1 (mem_outN.mp wo').2 (.refl w')))
  · intro a am as hs
    have wa := fan w wm a am as
    exact H.free w (1+1+1) (by omega) (by omega)
      (.step (H.sub i am) wa (.step (H.sub i sm) hs
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w))))

end DiagH

/-! ## Diag2, part 3: CV on the diagonal with no `keep` (claude, 29 Nov) -/

theorem tsmall_from {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} {L : ℕ → Finset ℕ}
    (H : DiagH D V L q r k u) (k2 : 2 ≤ k) (narrow : (L k).card ≤ r)
    {m0 : ℕ} (m01 : 1 ≤ m0) (m0k : m0 + 1 ≤ k)
    (keep : ∀ i, m0 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (noLow : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j < m0 → y ∉ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) : T.card ≤ 1 := by
  classical
  have free := H.free; have sub := H.sub; have r3 := H.r3; have rq := H.rq; have kr := H.kr
  have depth := H.depth; have size := H.size; have quota := H.quota; have step := H.step
  -- at a sink of `G[T]`
  have pack : ∀ s ∈ T, (∀ z ∈ T, ¬ D s z = true) → ∃ y p p₂, y ∈ V ∧ D s y = true ∧
      p ∈ L (k-1) ∧ D p s = true ∧
      ∀ a ∈ L (k-1), a ≠ p → (∃ n, n ≤ r - 2 ∧ Walk D V y a n) ∧
        (a ≠ p₂ → ∃ n, n ≤ r - 3 ∧ Walk D V y a n) := by
    intro s sm ss
    have sk := Tsub sm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc s sm)
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl s sk y ym
    have yW := Tcl s sm y ym
    have jlow : j + 2 ≤ k := by
      by_contra hc
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · by_cases yT : y ∈ T
        · exact ss y yT (mem_outN.mp ym).2
        · exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, yT⟩))
      · exact yn (h1 ▸ yj)
    obtain ⟨p, pm, ps⟩ := pred s sk
    have far : ¬ ∃ n, n ≤ r - 2 ∧ Walk D V y p n := by
      rintro ⟨n, hn, w⟩
      exact deep_rigid free (sub k sk) (mem_outN.mp ym).1 ps (mem_outN.mp ym).2
        ⟨n, by omega, w⟩
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exfalso
      have e := walk_zero (depth 0 (by omega) y yj)
      exact far ⟨k-1, by omega, e ▸ depth (k-1) (by omega) p pm⟩
    · have jm0 : m0 ≤ j := by
        by_contra hj
        exact noLow s sk y ym j jpos (by omega) yj
      obtain ⟨p₂, hp₂⟩ := rigid_reach2 L free sub (by omega) rq jlow (by omega)
        (fun i a b => size i (by omega) (by omega))
        (fun i a b => quota i (by omega) (by omega))
        (fun i a b => keep i (by omega) (by omega)) yj pm far
      exact ⟨y, p, p₂, (mem_outN.mp ym).1, (mem_outN.mp ym).2, pm, ps, hp₂⟩
  -- short cycles
  have noS : ∀ s y, s ∈ V → y ∈ V → D s y = true → ∀ a, (∃ n, n ≤ r - 2 ∧ Walk D V y a n) →
      ¬ D a s = true := by
    rintro s y sV yV sy a ⟨n, hn, w⟩ as
    exact free y (n+1+1) (by omega) (by omega) ((w.snoc sV as).snoc yV sy)
  have noT : ∀ s y, s ∈ V → y ∈ V → D s y = true → ∀ a, (∃ n, n ≤ r - 3 ∧ Walk D V y a n) →
      ∀ t ∈ V, D t s = true → ¬ D a t = true := by
    rintro s y sV yV sy a ⟨n, hn, w⟩ t tV ts hat
    exact free y (n+1+1+1) (by omega) (by omega) (((w.snoc tV hat).snoc sV ts).snoc yV sy)
  have keepA : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
    intro a am
    have := keep (k-1) (by omega) (by omega) a am
    rwa [show k - 1 + 1 = k by omega] at this
  have hA := size (k-1) (by omega) (by omega)
  have quotaA := quota (k-1) (by omega) (by omega)
  have AV := sub (k-1)
  by_contra hT
  push Not at hT
  have Tne : T.Nonempty := card_pos.mp (by omega)
  have Tq : T.card ≤ q := (card_le_card Tsub).trans (by omega)
  have Tfree := free.mono_set (Tsub.trans (sub k))
  obtain ⟨s, sm, ss⟩ := exists_sink Tfree Tne Tq
  obtain ⟨y, p, p₂, yV, sy, pm, ps, reach⟩ := pack s sm ss
  have sV := sub k (Tsub sm)
  by_cases two : ∃ s' ∈ T, s' ≠ s ∧ ∀ z ∈ T, ¬ D s' z = true
  · -- two sinks: their predecessors point at each other
    obtain ⟨s', sm', ne, ss'⟩ := two
    obtain ⟨y', p', p₂', yV', sy', pm', ps', reach'⟩ := pack s' sm' ss'
    have sV' := sub k (Tsub sm')
    have half : ∀ s1 ∈ T, ∀ s2 ∈ T, s1 ≠ s2 → ∀ p1 p2, p1 ∈ L (k-1) →
        (∀ a ∈ L (k-1), a ≠ p1 → ¬ D a s1 = true) →
        (∀ a ∈ L (k-1), a ≠ p2 → ¬ D a s2 = true) → p1 ≠ p2 ∧ D p2 p1 = true := by
      intro s1 s1m s2 s2m n12 p1 p2 p1m h1 h2
      have ne1 : ((L (k-1)).erase p1).Nonempty := by
        rw [← card_pos, card_erase_of_mem p1m, hA]; omega
      obtain ⟨a, am, ha⟩ := exists_sink (free.mono_set ((erase_subset _ _).trans AV)) ne1
        ((card_le_card (erase_subset _ _)).trans (hA.le.trans rq))
      obtain ⟨ap1, aA⟩ := mem_erase.mp am
      obtain ⟨ap, az⟩ := forced_heads narrow (Tsub s1m) (quotaA a aA) (keepA a aA) ha
        (h1 a aA ap1)
      have as2 := az s2 (Tsub s2m) n12.symm
      have e : a = p2 := by
        by_contra h'; exact h2 a aA h' as2
      subst e
      exact ⟨fun h' => ap1 h'.symm, ap⟩
    obtain ⟨-, a1⟩ := half s sm s' sm' ne.symm p p' pm
      (fun a am ap => noS s y sV yV sy a (reach a am ap).1)
      (fun a am ap => noS s' y' sV' yV' sy' a (reach' a am ap).1)
    obtain ⟨-, a2⟩ := half s' sm' s sm ne p' p pm'
      (fun a am ap => noS s' y' sV' yV' sy' a (reach' a am ap).1)
      (fun a am ap => noS s y sV yV sy a (reach a am ap).1)
    exact free p (1+1) (by omega) (by omega)
      (.step (sub _ pm') a2 (.step (sub _ pm) a1 (.refl p)))
  · -- a unique sink `s`: some `t ∈ T` has `t → s`; `Q = {p, p₂}`, `P = {p}`
    push Not at two
    have Ene : (T.erase s).Nonempty := by
      rw [← card_pos, card_erase_of_mem sm]; omega
    obtain ⟨t, tm, ts⟩ := exists_sink (Tfree.mono_set (erase_subset _ _)) Ene
      ((card_le_card (erase_subset _ _)).trans Tq)
    obtain ⟨tne, tT⟩ := mem_erase.mp tm
    obtain ⟨z, zT, tz⟩ := two t tT tne
    have zs : z = s := by
      by_contra hz
      exact ts z (mem_erase.mpr ⟨hz, zT⟩) tz
    rw [zs] at tz
    have Qsub : ((L (k-1)).filter (fun a => a = p ∨ a = p₂)) ⊆ L (k-1) := filter_subset _ _
    have Qc : ((L (k-1)).filter (fun a => a = p ∨ a = p₂)).card ≤ 2 := by
      refine (card_le_card (?_ : _ ⊆ ({p, p₂} : Finset ℕ))).trans card_le_two
      intro c cm
      rcases (mem_filter.mp cm).2 with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    refine block_sink2 free AV hA rq quotaA keepA (B := L k)
      (Q := (L (k-1)).filter (fun a => a = p ∨ a = p₂)) (P := {p}) Qsub (by omega) ?_ ?_
      (Tsub sm) (Tsub tT) tne.symm ?_
    · intro c cm
      rw [mem_singleton.mp cm]
      exact mem_filter.mpr ⟨pm, Or.inl rfl⟩
    · have : ((L (k-1)).filter (fun a => a = p ∨ a = p₂) \ {p}).card ≤ 1 := by
        refine (card_le_card (?_ : _ ⊆ ({p₂} : Finset ℕ))).trans (card_singleton _).le
        intro c cm
        obtain ⟨cQ, cp⟩ := mem_sdiff.mp cm
        rcases (mem_filter.mp cQ).2 with rfl | rfl
        · exact absurd (mem_singleton_self _) cp
        · exact mem_singleton_self _
      omega
    · intro a am
      obtain ⟨aA, aQ⟩ := mem_sdiff.mp am
      have ap : a ≠ p := fun e => aQ (mem_filter.mpr ⟨aA, Or.inl e⟩)
      have ap2 : a ≠ p₂ := fun e => aQ (mem_filter.mpr ⟨aA, Or.inr e⟩)
      obtain ⟨r2, r3'⟩ := reach a aA ap
      refine ⟨noS s y sV yV sy a r2,
        noT s y sV yV sy a (r3' ap2) t (sub k (Tsub tT)) tz, ?_⟩
      intro c cm
      have e : c = p := mem_singleton.mp cm
      rw [e]
      exact noT s y sV yV sy a (r3' ap2) p (sub _ pm) ps


theorem cv_closed_top {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keepTop : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L (k-1+1))
    (H1 : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) →
      ∑ a ∈ L (k-1), (outN D V a ∩ T).card + 1 ≤ r) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_contra hno
  push Not at hno
  let P : Finset ℕ → Prop := fun T => (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) ∧
    (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T))
  have hne : ((L k).powerset.filter P).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp [P], by simp [P]⟩⟩
  obtain ⟨T, Tm, Tmax⟩ := exists_max_image ((L k).powerset.filter P) Finset.card hne
  obtain ⟨Tp, TP⟩ := mem_filter.mp Tm
  have Tsub : T ⊆ L k := mem_powerset.mp Tp
  have Bsub : L k \ T ⊆ L k := sdiff_subset
  have H2 : ∀ z ∈ L k \ T, ∃ y ∈ outN D V z, y ∈ L (k-1) ∪ (L k \ T) := by
    intro z zm
    obtain ⟨zk, zT⟩ := mem_sdiff.mp zm
    by_contra h
    push Not at h
    have PT' : P (insert z T) := by
      refine ⟨?_, ?_⟩
      · intro t tm
        rcases mem_insert.mp tm with rfl | tm
        · exact hno t zk
        · exact TP.1 t tm
      · intro t tm y ym yW
        rcases mem_union.mp yW with h1 | h1
        · rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_left _ h1)
          · exact TP.2 t tm y ym (mem_union_left _ h1)
        · obtain ⟨yk, yzT⟩ := mem_sdiff.mp h1
          have yT : y ∉ T := fun h' => yzT (mem_insert_of_mem h')
          rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
          · exact TP.2 t tm y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
    have := Tmax (insert z T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset zk Tsub), PT'⟩)
    rw [card_insert_of_notMem zT] at this
    omega
  have hdef := H1 T Tsub TP.1 TP.2
  have degA : ∀ a ∈ L (k-1),
      r ≤ (outN D (L (k-1) ∪ (L k \ T)) a).card + (outN D V a ∩ T).card := by
    intro a am
    have ka := keepTop a am
    rw [show k - 1 + 1 = k by omega] at ka
    have sp : outN D V a ⊆ outN D (L (k-1) ∪ (L k \ T)) a ∪ (outN D V a ∩ T) := by
      intro y ym
      by_cases yT : y ∈ T
      · exact mem_union_right _ (mem_inter.mpr ⟨ym, yT⟩)
      · refine mem_union_left _ (mem_outN.mpr ⟨?_, (mem_outN.mp ym).2⟩)
        rcases mem_union.mp (ka ym) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yT⟩)
    exact (quota (k-1) (by omega) (by omega) a am).trans
      ((card_le_card sp).trans (card_union_le _ _))
  have disj' : Disjoint (L (k-1)) (L k \ T) := disjoint_of_subset_right Bsub disj
  have Wsub : L (k-1) ∪ (L k \ T) ⊆ V := union_subset (sub _) (Bsub.trans (sub _))
  have degB : ∀ z ∈ L k \ T, (outN D (L (k-1) ∪ (L k \ T)) z).Nonempty := by
    intro z zm
    obtain ⟨y, ym, yW⟩ := H2 z zm
    exact ⟨y, mem_outN.mpr ⟨yW, (mem_outN.mp ym).2⟩⟩
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · subst hTe
    refine local_cv disj' (free.mono_set Wsub) r3 rq (size (k-1) (by omega) (by omega))
      ((card_le_card Bsub).trans narrow) ?_ degB
    intro a am
    have := degA a am
    simpa using this
  · have hB : (L k \ T).card + 1 ≤ q := by
      have := card_sdiff_add_card_eq_card Tsub
      have := card_pos.mpr hTne
      omega
    exact local_cvb disj' (free.mono_set Wsub) (size (k-1) (by omega) (by omega)) hB
      (fun a => (outN D V a ∩ T).card) hdef degA degB

/-- **CV, small closed sets, forward-closed above `m0`, low heads excluded.** -/
theorem cv_s1_from {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} {L : ℕ → Finset ℕ}
    (H : DiagH D V L q r k u) (k2 : 2 ≤ k) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k-1)) (L k))
    {m0 : ℕ} (m01 : 1 ≤ m0) (m0k : m0 + 1 ≤ k)
    (keep : ∀ i, m0 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (noLow : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j < m0 → y ∉ L j)
    (Tsmall : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T)) → T.card ≤ 1) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  have free := H.free; have sub := H.sub; have r3 := H.r3; have rq := H.rq; have kr := H.kr
  have depth := H.depth; have size := H.size; have quota := H.quota; have step := H.step
  refine cv_closed_top L free sub r3 rq k2 size narrow disj quota
    (keep (k-1) (by omega) (by omega)) ?_
  intro T Tsub Tnc Tcl
  rcases Finset.card_le_one_iff_subset_singleton.mp (Tsmall T Tsub Tnc Tcl) with ⟨t, hTt⟩
  rcases (subset_singleton_iff.mp hTt) with hT | hT
  · subst hT; simp; omega
  · subst hT
    have tk := Tsub (mem_singleton_self t)
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc t (mem_singleton_self t))
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl t tk y ym
    have yW := Tcl t (mem_singleton_self t) y ym
    have jlow : j + 2 ≤ k := by
      by_contra h
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · have : y ≠ t := by
          rintro rfl
          exact free y 1 le_rfl (by omega) (.step (mem_outN.mp ym).1 (mem_outN.mp ym).2 (.refl y))
        exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, by simpa using this⟩))
      · exact yn (h1 ▸ yj)
    obtain ⟨a0, a0m, n, hn, w⟩ : ∃ a0 ∈ L (k-1), ∃ n, n + 2 ≤ q ∧ Walk D V y a0 n := by
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · have := walk_zero (depth 0 (by omega) y yj)
        subst this
        obtain ⟨a0, a0m⟩ := card_pos.mp (by rw [size (k-1) (by omega) (by omega)]; omega :
          0 < (L (k-1)).card)
        exact ⟨a0, a0m, k-1, by omega, depth (k-1) (by omega) a0 a0m⟩
      · have jm0 : m0 ≤ j := by
          by_contra hj
          exact noLow t tk y ym j jpos (by omega) yj
        obtain ⟨a0, a0m, w⟩ := H.fwd jpos (k-1-j) (by omega)
          (fun l a b => keep l (by omega) (by omega)) y yj
        rw [show j + (k - 1 - j) = k - 1 by omega] at a0m
        exact ⟨a0, a0m, k-1-j, by omega, w⟩
    have na0 : ¬ D a0 t = true := fun h =>
      deep_rigid free (sub k tk) (mem_outN.mp ym).1 h (mem_outN.mp ym).2 ⟨n, hn, w⟩
    have f1 : ∀ a ∈ (L (k-1)).erase a0, (outN D V a ∩ {t}).card ≤ 1 :=
      fun a _ => (card_le_card inter_subset_right).trans (card_singleton t).le
    have f0 : (outN D V a0 ∩ {t}).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z zm
      obtain ⟨zo, zt⟩ := mem_inter.mp zm
      rw [mem_singleton.mp zt] at zo
      exact na0 (mem_outN.mp zo).2
    rw [← sum_erase_add _ _ a0m, f0]
    have := sum_le_card_nsmul _ _ _ f1
    rw [smul_eq_mul, mul_one, card_erase_of_mem a0m, size (k-1) (by omega) (by omega)] at this
    omega

/-- **CV on the diagonal, forward-closed above `m0`.** If `L m0 … L (k-1)` have no tails and no
vertex of `L k` has a head in `L 1 … L (m0-1)`, `L k` has a clean vertex. -/
theorem cv_diag_from {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} {L : ℕ → Finset ℕ}
    (H : DiagH D V L q r k u) (k2 : 2 ≤ k) (narrow : (L k).card ≤ r)
    (disj : Disjoint (L (k-1)) (L k))
    {m0 : ℕ} (m01 : 1 ≤ m0) (m0k : m0 + 1 ≤ k)
    (keep : ∀ i, m0 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    (noLow : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j < m0 → y ∉ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) :=
  cv_s1_from H k2 (narrow.trans H.rq) disj m01 m0k keep noLow
    (fun T Tsub Tnc Tcl => tsmall_from H k2 narrow m01 m0k keep noLow pred T Tsub Tnc Tcl)

/-- **CV on the diagonal, no `keep`.** Flat `L 1 … L (k-1)` (width `r`, out-degree `≥ r`, heads
of `L i` in `L 0 … L (i+1)`), BFS depth walks from `u`, `3 ≤ r ≤ q`, `2 ≤ k`, `k + 1 ≤ r`,
`|L k| ≤ r`, `L (k-1)`, `L k` disjoint, BFS predecessors on `L k`: some `z ∈ L k` has all its
heads in `L (k+1)`. In particular at `q = r`. -/
theorem cv_diag_full {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  have H : DiagH D V L q r k u := ⟨free, sub, r3, rq, kr, depth, size, quota, step⟩
  have TFall := H.tail_facts
  -- a vertex of `L k` with a head at or below a tailed layer is reached too early
  have lowAvoid : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j i1, 1 ≤ j → j ≤ i1 → i1 ≤ k - 1 →
      (∃ s ∈ L i1, ¬ NT D V L i1 s) → y ∉ L j := by
    intro z zm y ym j i1 j1 ji i1k tl yj
    have reach := H.reach_next (m := k-1) (by omega) (fun i a b => TFall i a (by omega)) j1
      (by omega) yj ⟨i1, ji, i1k, tl⟩
      (by rw [show k - 1 + 1 = k by omega]; exact narrow)
      z (by rwa [show k - 1 + 1 = k by omega])
    exact H.back_near ym reach (by omega)
  by_cases tk : ∃ s ∈ L (k-1), ¬ NT D V L (k-1) s
  · -- a tail `s` in `L (k-1)`: delete it, local CV at `r - 1`
    obtain ⟨s, sA, ns⟩ := tk
    obtain ⟨i2, -, -, uniq, noIntoS, -⟩ := TFall (k-1) (by omega) (by omega) s sA ns
    have hA := size (k-1) (by omega) (by omega)
    have A'card : ((L (k-1)).erase s).card = r - 1 := by rw [card_erase_of_mem sA, hA]
    have keepA' : ∀ a ∈ (L (k-1)).erase s, outN D V a ⊆ (L (k-1)).erase s ∪ L k := by
      intro a am y ym
      obtain ⟨as, aA⟩ := mem_erase.mp am
      have nt : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := uniq a aA as
      rcases mem_union.mp (nt ym) with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noIntoS a aA as (mem_outN.mp ym).2
      · rw [show k - 1 + 1 = k by omega] at h1; exact mem_union_right _ h1
    by_contra hno
    push Not at hno
    have degB : ∀ z ∈ L k, (outN D ((L (k-1)).erase s ∪ L k) z).Nonempty := by
      intro z zm
      obtain ⟨y, ym, yn⟩ := not_subset.mp (hno z zm)
      obtain ⟨j, jle, yj⟩ := step k (by omega) le_rfl z zm y ym
      have zy := (mem_outN.mp ym).2
      refine ⟨y, mem_outN.mpr ⟨?_, zy⟩⟩
      rcases (show j = 0 ∨ (1 ≤ j ∧ j ≤ k - 1) ∨ j = k ∨ j = k + 1 by omega) with
        h1 | h1 | h1 | h1
      · exact absurd (h1 ▸ yj) (H.noRoot (by omega) le_rfl zm ym)
      · by_cases hy : j = k - 1 ∧ y ≠ s
        · exact mem_union_left _ (mem_erase.mpr ⟨hy.2, hy.1 ▸ yj⟩)
        · exact absurd yj (lowAvoid z zm y ym j (k-1) h1.1 h1.2 le_rfl ⟨s, sA, ns⟩)
      · exact mem_union_right _ (h1 ▸ yj)
      · exact absurd (h1 ▸ yj) yn
    have disj' : Disjoint ((L (k-1)).erase s) (L k) :=
      disjoint_of_subset_left (erase_subset _ _) disj
    refine local_cv (r := r - 1) disj'
      (free.mono_set (union_subset ((erase_subset _ _).trans (sub _)) (sub k))) (by omega)
      (by omega) A'card (narrow.trans rq) ?_ degB
    intro a am
    have s1 : outN D V a ⊆ outN D ((L (k-1)).erase s ∪ L k) a :=
      fun y ym => mem_outN.mpr ⟨keepA' a am ym, (mem_outN.mp ym).2⟩
    have := card_le_card s1
    have := quota (k-1) (by omega) (by omega) a (mem_erase.mp am).2
    omega
  · push Not at tk
    by_cases lowt : ∃ i, i ≤ k - 2 ∧ 1 ≤ i ∧ ∃ s ∈ L i, ¬ NT D V L i s
    · -- the highest tailed layer `i*` below `k - 1`
      obtain ⟨i0, i0k, i01, t0⟩ := lowt
      let P : ℕ → Prop := fun i => 1 ≤ i ∧ ∃ s ∈ L i, ¬ NT D V L i s
      have Pi0 : P i0 := ⟨i01, t0⟩
      have hst : P (Nat.findGreatest P (k-2)) := Nat.findGreatest_spec i0k Pi0
      have hle : Nat.findGreatest P (k-2) ≤ k - 2 := Nat.findGreatest_le _
      have hgt : ∀ i, Nat.findGreatest P (k-2) < i → i ≤ k - 2 → ¬ P i :=
        fun i a b => Nat.findGreatest_is_greatest a b
      generalize hs : Nat.findGreatest P (k-2) = st at hst hle hgt
      obtain ⟨st1, tst⟩ := hst
      refine cv_diag_from H k2 narrow disj (m0 := st + 1) (by omega) (by omega) ?_ ?_ pred
      · intro i a b v vm
        by_cases h : i + 2 ≤ k
        · by_contra hv
          exact hgt i (by omega) (by omega) ⟨by omega, v, vm, hv⟩
        · have : i = k - 1 := by omega
          subst this; exact tk v vm
      · intro z zm y ym j j1 jm yj
        exact lowAvoid z zm y ym j st j1 (by omega) (by omega) tst yj
    · -- no tails at all
      push Not at lowt
      refine cv_diag L free sub r3 rq k2 kr depth size narrow disj quota ?_ step pred
      intro i hi ik v vm
      by_cases h : i + 2 ≤ k
      · exact lowt i (by omega) hi v vm
      · have : i = k - 1 := by omega
        subst this; exact tk v vm

/-! ## Diag3, part 1: LCV2 (claude, 29 Nov) -/

theorem outN_erase {D : CH.Digraph} {W : Finset ℕ} {x z : ℕ} :
    outN D (W.erase z) x = (outN D W x).erase z := by
  ext y; simp only [mem_outN, mem_erase]; tauto

/-- A closed walk of length `g ≥ 2` as a `g`-periodic arc sequence. -/
theorem periodic_of_closed {D : CH.Digraph} {X : Finset ℕ} {c g : ℕ} (g2 : 2 ≤ g)
    (wc : Walk D X c c g) :
    ∃ F : ℕ → ℕ, F 0 = c ∧ (∀ n, F (n + g) = F n) ∧
      ∀ n, F (n+1) ∈ X ∧ D (F n) (F (n+1)) = true := by
  obtain ⟨f, f0, fg, hf⟩ := wc.toFun
  refine ⟨fun n => f (n % g), by simp [f0], ?_, ?_⟩
  · intro n; simp [Nat.add_mod_right]
  · intro n
    have hlt : n % g < g := Nat.mod_lt _ (by omega)
    have h1 : (n + 1) % g = (n % g + 1) % g := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega)]
    by_cases h : n % g + 1 < g
    · have e : (n + 1) % g = n % g + 1 := by rw [h1, Nat.mod_eq_of_lt h]
      simp only [e]
      exact hf (n % g) hlt
    · have e1 : n % g + 1 = g := by omega
      have e : (n + 1) % g = 0 := by rw [h1, e1, Nat.mod_self]
      simp only [e]
      have := hf (n % g) hlt
      rw [e1, fg, ← f0] at this
      exact this

/-- A periodic arc sequence with no shorter closed walk: its first `g` values are distinct. -/
theorem cycle_card {D : CH.Digraph} {W : Finset ℕ} {F : ℕ → ℕ} {g : ℕ}
    (arcF : ∀ n, F (n+1) ∈ W ∧ D (F n) (F (n+1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n)
    (g2 : 2 ≤ g) : ((range g).image F).card = g := by
  rw [card_image_of_injOn, card_range]
  intro x hx y hy e
  have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
  rcases F_eq arcF minw per g2 e (by omega) (by omega) with h | h | h <;> omega

/-- **LCV2 (degree form).** No digraph on `A ∪ B` (disjoint) has: no closed walk of length
`1..q`, `|A| = r`, `3 ≤ r ≤ q`, `|B| ≤ q + 1`, every `a ∈ A` with `≥ d` heads in `A ∪ B` where
`r ≤ d` and (`4 ≤ r` or `r + 1 ≤ d`), and every `b ∈ B` with `≥ 2` heads in `A ∪ B`.
Proof: if `G[B]` has a source `b0`, delete it and apply `local_lcv` (at `r - 1`, excess `1`, or
at `r`, excess `0`). Otherwise `G[B]` is a Hamiltonian `(q+1)`-cycle; every `b ∈ B` has a head
in `A`; a vertex of `A` entered from the cycle has at most two heads on it (two-step law) and
receives at most two arcs from it; at most `r + 2 - d` such vertices exist (acyclic `G[A]`); so
`q + 1 ≤ 2 (r + 2 - d) ≤ 4`. -/
theorem lcv2g {D : CH.Digraph} {q r d : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r3 : 3 ≤ r) (rq : r ≤ q) (rd : r ≤ d) (hr : 4 ≤ r ∨ r + 1 ≤ d)
    (hA : A.card = r) (hB : B.card ≤ q + 1)
    (degA : ∀ a ∈ A, d ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, 2 ≤ (outN D (A ∪ B) b).card) : False := by
  classical
  by_cases src : ∃ b0 ∈ B, ∀ b ∈ B, ¬ D b b0 = true
  · obtain ⟨b0, b0B, hb0⟩ := src
    have b0A : b0 ∉ A := disjoint_right.mp disj b0B
    have eW : A ∪ B.erase b0 = (A ∪ B).erase b0 := by
      ext y; simp only [mem_union, mem_erase]; constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨fun e => b0A (e ▸ h), Or.inl h⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h⟩
    have degA' : ∀ x ∈ A, d - 1 ≤ (outN D (A ∪ B.erase b0) x).card := by
      intro x xA
      rw [eW, outN_erase]
      have := degA x xA
      have := pred_card_le_card_erase (s := outN D (A ∪ B) x) (a := b0)
      omega
    have degB' : ∀ b ∈ B.erase b0, 2 ≤ (outN D (A ∪ B.erase b0) b).card := by
      intro b bm
      obtain ⟨-, bB⟩ := mem_erase.mp bm
      rw [eW, outN_erase, erase_eq_of_notMem]
      · exact degB b bB
      · intro h; exact hb0 b bB (mem_outN.mp h).2
    have disj' : Disjoint A (B.erase b0) := disjoint_of_subset_right (erase_subset _ _) disj
    have free' := free.mono_set (union_subset_union subset_rfl (erase_subset b0 B))
    have hB' : (B.erase b0).card ≤ q := by rw [card_erase_of_mem b0B]; omega
    by_cases hd : r + 1 ≤ d
    · exact local_lcv (r := r) (q := q) (B := B.erase b0) r3 rq hB' 0 A disj' free'
        (by omega) (by omega) (fun x xA => by have := degA' x xA; omega)
        (fun b bm => by have := degB' b bm; omega)
    · exact local_lcv (r := r - 1) (q := q) (B := B.erase b0) (by omega) (by omega) hB' 1 A
        disj' free' (by omega) (by omega) (fun x xA => by have := degA' x xA; omega) degB'
  push Not at src
  -- `|B| ≥ r`: a sink of `G[A]` has all its heads in `B`
  have Bbig : r ≤ B.card := by
    obtain ⟨t, tA, ht⟩ := exists_sink (free.mono_set subset_union_left)
      (card_pos.mp (by omega)) (by omega : A.card ≤ q)
    have s : outN D (A ∪ B) t ⊆ B := by
      intro y ym
      obtain ⟨yW, arc⟩ := mem_outN.mp ym
      rcases mem_union.mp yW with h | h
      · exact absurd arc (ht y h)
      · exact h
    have := card_le_card s; have := degA t tA; omega
  -- `G[B]` has a closed walk
  have notfree : ¬ QFree D B B.card := by
    intro fB
    obtain ⟨h, hh⟩ := exists_rank B fB le_rfl
    obtain ⟨z, zm, zmin⟩ := exists_min_image B h (card_pos.mp (by omega))
    obtain ⟨b, bB, arc⟩ := src z zm
    have := hh b bB z zm arc; have := zmin b bB; omega
  obtain ⟨c, g, g1, gB, wc⟩ : ∃ c g, 1 ≤ g ∧ g ≤ B.card ∧ Walk D B c c g := by
    by_contra h; push Not at h
    exact notfree (fun a ℓ h1 h2 w => h a ℓ h1 h2 w)
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) (wc.mono subset_union_right)
  have Bc : B.card = g := by omega
  obtain ⟨F, -, per, arcB⟩ := periodic_of_closed (by omega) wc
  have arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true :=
    fun n => ⟨mem_union_right _ (arcB n).1, (arcB n).2⟩
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 h2 w => free c ℓ h1 (by omega) w
  have memFB : ∀ n, F n ∈ B := by
    intro n
    have := (arcB (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have Feq := fun {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) =>
    F_eq arcF minw per (by omega) e hx hy
  have CB : (range g).image F = B := by
    refine eq_of_subset_of_card_le ?_ (by rw [cycle_card arcF minw per (by omega)]; omega)
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memFB n
  have memB : ∀ w, w ∈ B → ∃ j, j < g ∧ F j = w := by
    intro w wm
    rw [← CB] at wm
    obtain ⟨n, nm, e⟩ := mem_image.mp wm
    exact ⟨n, mem_range.mp nm, e⟩
  -- (i) a cycle vertex has one head on the cycle, so a head in `A`
  have hdA : ∀ b ∈ B, ∃ x ∈ A, D b x = true := by
    intro b bB
    obtain ⟨i, ig, rfl⟩ := memB b bB
    have one : outN D (A ∪ B) (F i) ∩ B ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wo, wB⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig (memB w wB)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    by_contra h
    push Not at h
    have sub : outN D (A ∪ B) (F i) ⊆ outN D (A ∪ B) (F i) ∩ B := by
      intro w wm
      refine mem_inter.mpr ⟨wm, ?_⟩
      rcases mem_union.mp (mem_outN.mp wm).1 with h1 | h1
      · exact absurd (mem_outN.mp wm).2 (h w h1)
      · exact h1
    have := (card_le_card (sub.trans one)).trans (card_singleton _).le
    have := degB (F i) bB
    omega
  -- (ii) two-step law
  have two : ∀ i, i < g → ∀ x ∈ A, D (F i) x = true → ∀ w ∈ outN D (A ∪ B) x, w ∈ B →
      ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ F (i + d) = w := by
    intro i ig x xA ax w wo wB
    exact F_reach arcF minw per ig (memB w wB)
      (.step (mem_union_left _ xA) ax (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)))
      (by omega)
  -- (iii) every `x ∈ A` has a head on the cycle, hence at most two in-neighbours on it
  have noloop : ∀ x ∈ A ∪ B, ¬ D x x = true := fun x xm h =>
    free x 1 le_rfl (by omega) (.step xm h (.refl x))
  have hdB : ∀ x ∈ A, ∃ w ∈ outN D (A ∪ B) x, w ∈ B := by
    intro x xA
    by_contra h
    push Not at h
    have sub : outN D (A ∪ B) x ⊆ A.erase x := by
      intro w wm
      refine mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl; exact noloop w (mem_union_left _ xA) (mem_outN.mp wm).2
      · rcases mem_union.mp (mem_outN.mp wm).1 with h1 | h1
        · exact h1
        · exact absurd h1 (h w wm)
    have := card_le_card sub
    rw [card_erase_of_mem xA] at this
    have := degA x xA
    omega
  have inle : ∀ x ∈ A, (B.filter (fun b => D b x = true)).card ≤ 2 := by
    intro x xA
    obtain ⟨w, wo, wB⟩ := hdB x xA
    by_contra hc
    push Not at hc
    obtain ⟨b1, b1m, b2, b2m, b3, b3m, b12, b13, b23⟩ := two_lt_card.mp hc
    obtain ⟨b1B, a1⟩ := mem_filter.mp b1m
    obtain ⟨b2B, a2⟩ := mem_filter.mp b2m
    obtain ⟨b3B, a3⟩ := mem_filter.mp b3m
    obtain ⟨j1, j1g, rfl⟩ := memB b1 b1B
    obtain ⟨j2, j2g, rfl⟩ := memB b2 b2B
    obtain ⟨j3, j3g, rfl⟩ := memB b3 b3B
    have j12 : j1 ≠ j2 := by rintro rfl; exact b12 rfl
    have j13 : j1 ≠ j3 := by rintro rfl; exact b13 rfl
    have j23 : j2 ≠ j3 := by rintro rfl; exact b23 rfl
    obtain ⟨d1, x1, y1, e1⟩ := two j1 j1g x xA a1 w wo wB
    obtain ⟨d2, x2, y2, e2⟩ := two j2 j2g x xA a2 w wo wB
    obtain ⟨d3, x3, y3, e3⟩ := two j3 j3g x xA a3 w wo wB
    have r12 := Feq (e1.trans e2.symm) (by omega) (by omega)
    have r13 := Feq (e1.trans e3.symm) (by omega) (by omega)
    have r23 := Feq (e2.trans e3.symm) (by omega) (by omega)
    omega
  -- (iv) the vertices of `A` with at most two cycle heads: at most two of them
  set X2 := A.filter (fun x => (outN D (A ∪ B) x ∩ B).card ≤ 2) with hX2
  have X2sub : X2 ⊆ A := filter_subset _ _
  have X2c : X2.Nonempty → X2.card + d ≤ r + 2 := by
    intro hne
    obtain ⟨t, tm, ht⟩ := exists_sink (free.mono_set (X2sub.trans subset_union_left))
      hne ((card_le_card X2sub).trans (by omega))
    have tA := X2sub tm
    have sA : outN D (A ∪ B) t ∩ A ⊆ A \ X2 := by
      intro w wm
      obtain ⟨wo, wA⟩ := mem_inter.mp wm
      exact mem_sdiff.mpr ⟨wA, fun wX => ht w wX (mem_outN.mp wo).2⟩
    have sp : outN D (A ∪ B) t ⊆ (outN D (A ∪ B) t ∩ A) ∪ (outN D (A ∪ B) t ∩ B) := by
      intro w wm
      rcases mem_union.mp (mem_outN.mp wm).1 with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨wm, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨wm, h1⟩)
    have c1 := (card_le_card sp).trans (card_union_le _ _)
    have c2 := card_le_card sA
    rw [card_sdiff_of_subset X2sub] at c2
    have c3 := (mem_filter.mp tm).2
    have := degA t tA
    have := card_le_card X2sub
    omega
  -- (v) pigeonhole
  choose! fA hfA1 hfA2 using hdA
  have img : B.image fA ⊆ X2 := by
    intro x xm
    obtain ⟨b, bB, rfl⟩ := mem_image.mp xm
    obtain ⟨i, ig, rfl⟩ := memB b bB
    refine mem_filter.mpr ⟨hfA1 _ bB, ?_⟩
    have sub : outN D (A ∪ B) (fA (F i)) ∩ B ⊆ {F (i + 1), F (i + 2)} := by
      intro w wm
      obtain ⟨wo, wB⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := two i ig _ (hfA1 _ bB) (hfA2 _ bB) w wo wB
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · rw [← e]; exact mem_insert_self _ _
      · rw [← e]; exact mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card sub).trans card_le_two
  have fib : ∀ x ∈ B.image fA, (B.filter (fun b => fA b = x)).card ≤ 2 := by
    intro x xm
    have xA := X2sub (img xm)
    refine (card_le_card ?_).trans (inle x xA)
    intro b bm
    obtain ⟨bB, e⟩ := mem_filter.mp bm
    exact mem_filter.mpr ⟨bB, e ▸ hfA2 b bB⟩
  have h1 := card_le_mul_card_image B 2 fib
  have h2 := card_le_card img
  rcases X2.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty] at h2; omega
  · have := X2c hne; omega

/-- **LCV2.** `lcv2g` at `d = r`, `4 ≤ r`. -/
theorem lcv2 {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r4 : 4 ≤ r) (rq : r ≤ q) (hA : A.card = r)
    (hB : B.card ≤ q + 1)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, 2 ≤ (outN D (A ∪ B) b).card) : False :=
  lcv2g disj free (by omega) rq le_rfl (Or.inl r4) hA hB degA degB


/-! ## Diag3, part 2: Law U at a wide top over a flat prefix, no deep heads (claude, 29 Nov) -/

/-- **Law U at a wide top, no deep heads.** Flat `L 1 … L (k-1)` (width `r`, out-degree `≥ r`,
heads of `L i` in `L 0 … L (i+1)`; no forward-closed hypothesis), BFS depth walks from `u`,
`4 ≤ r ≤ q`, `2 ≤ k`, `k + 1 ≤ r`, `|L k| ≤ q + 1`, `L (k-1)` and `L k` disjoint, BFS
predecessors on `L k`, and no head of `L k` in `L 0 … L (k-2)`: some `z ∈ L k` has at most one
head outside `L (k+1)`.
Proof: a tail `s` of `L (k-1)` (if any) receives no arc from `L k` (a cycle of length 2 or 4
through its back head and the fan) and none from `L (k-1)` (`tail_facts`), so
`A = L (k-1) \ {s}` (`r - 1` vertices with `≥ r` heads in `A ∪ L k`) and `B = L k` violate
`lcv2g` at `(r - 1, d = r)`; without a tail, `A = L (k-1)` and `B = L k` violate `lcv2`. -/
theorem lawU_wide_nodeep {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ q + 1)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (nodeep : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, j + 2 ≤ k → y ∉ L j) :
    ∃ z ∈ L k, (outN D V z \ L (k+1)).card ≤ 1 := by
  classical
  have H : DiagH D V L q r k u := ⟨free, sub, by omega, rq, kr, depth, size, quota, step⟩
  by_contra hno
  push Not at hno
  have nf : ∀ z ∈ L k, ∀ y ∈ outN D V z, y ∉ L (k+1) → y ∈ L (k-1) ∪ L k := by
    intro z zm y ym yn
    obtain ⟨j, jle, yj⟩ := step k (by omega) le_rfl z zm y ym
    rcases (show j + 2 ≤ k ∨ j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h | h | h | h
    · exact absurd yj (nodeep z zm y ym j h)
    · exact mem_union_left _ (h ▸ yj)
    · exact mem_union_right _ (h ▸ yj)
    · exact absurd (h ▸ yj) yn
  by_cases tk : ∃ s ∈ L (k-1), ¬ NT D V L (k-1) s
  · obtain ⟨s, sA, ns⟩ := tk
    obtain ⟨-, -, fan, uniq, noIntoS, w, wm, sw⟩ :=
      H.tail_facts (k-1) (by omega) (by omega) s sA ns
    have noZs : ∀ z ∈ L k, ¬ D z s = true := by
      intro z zm zs
      obtain ⟨p, pm, pz⟩ := pred z zm
      by_cases ps : p = s
      · subst ps
        exact free z (1+1) (by omega) (by omega)
          (.step (sub _ pm) zs (.step (sub k zm) pz (.refl z)))
      · have wp := fan w wm p pm ps
        exact free z (1+1+1+1) (by omega) (by omega)
          (.step (sub _ sA) zs (.step (sub _ wm) sw (.step (sub _ pm) wp
            (.step (sub k zm) pz (.refl z)))))
    have hA := size (k-1) (by omega) (by omega)
    have A'card : ((L (k-1)).erase s).card = r - 1 := by rw [card_erase_of_mem sA, hA]
    have keepA' : ∀ a ∈ (L (k-1)).erase s, outN D V a ⊆ (L (k-1)).erase s ∪ L k := by
      intro a am y ym
      obtain ⟨as, aA⟩ := mem_erase.mp am
      have nt : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := uniq a aA as
      rcases mem_union.mp (nt ym) with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noIntoS a aA as (mem_outN.mp ym).2
      · rw [show k - 1 + 1 = k by omega] at h1; exact mem_union_right _ h1
    have disj' : Disjoint ((L (k-1)).erase s) (L k) :=
      disjoint_of_subset_left (erase_subset _ _) disj
    have Wsub : (L (k-1)).erase s ∪ L k ⊆ V :=
      union_subset ((erase_subset _ _).trans (sub _)) (sub k)
    refine lcv2g (r := r - 1) (d := r) disj' (free.mono_set Wsub) (by omega) (by omega)
      (by omega) (Or.inr (by omega)) A'card wide ?_ ?_
    · intro a am
      have s1 : outN D V a ⊆ outN D ((L (k-1)).erase s ∪ L k) a :=
        fun y ym => mem_outN.mpr ⟨keepA' a am ym, (mem_outN.mp ym).2⟩
      exact (quota (k-1) (by omega) (by omega) a (mem_erase.mp am).2).trans (card_le_card s1)
    · intro z zm
      refine (show 2 ≤ (outN D V z \ L (k+1)).card from hno z zm).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yo, yn⟩ := mem_sdiff.mp ym
      refine mem_outN.mpr ⟨?_, (mem_outN.mp yo).2⟩
      rcases mem_union.mp (nf z zm y yo yn) with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noZs z zm (mem_outN.mp yo).2
      · exact mem_union_right _ h1
  · push Not at tk
    have keepTop : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
      intro a am
      have : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := tk a am
      rwa [show k - 1 + 1 = k by omega] at this
    refine lcv2 disj (free.mono_set (union_subset (sub _) (sub k))) r4 rq
      (size (k-1) (by omega) (by omega)) wide ?_ ?_
    · intro a am
      have s1 : outN D V a ⊆ outN D (L (k-1) ∪ L k) a :=
        fun y ym => mem_outN.mpr ⟨keepTop a am ym, (mem_outN.mp ym).2⟩
      exact (quota (k-1) (by omega) (by omega) a am).trans (card_le_card s1)
    · intro z zm
      refine (show 2 ≤ (outN D V z \ L (k+1)).card from hno z zm).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yo, yn⟩ := mem_sdiff.mp ym
      exact mem_outN.mpr ⟨nf z zm y yo yn, (mem_outN.mp yo).2⟩

/-- **Law U payment at a wide top, no deep heads:** `r - 1 ≤ |L (k+1)|`. -/
theorem lawU_wide_nodeep_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ}
    (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ q + 1)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (nodeep : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, j + 2 ≤ k → y ∉ L j) :
    r ≤ (L (k+1)).card + 1 := by
  classical
  obtain ⟨z, zm, hz⟩ := lawU_wide_nodeep L free sub r4 rq k2 kr depth size wide disj
    (fun i a b => quota i a b.le) step pred nodeep
  have sp : outN D V z ⊆ (outN D V z \ L (k+1)) ∪ L (k+1) := by
    intro y ym
    by_cases h : y ∈ L (k+1)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ym, h⟩)
  have := (card_le_card sp).trans (card_union_le _ _)
  have := quota k (by omega) le_rfl z zm
  omega

/-! ## Diag3, part 3: Law U at a wide top from small weakly closed sets (claude, 29 Nov) -/

/-- A **weakly closed** set at the top layer: `T ⊆ L k`, every `t ∈ T` has at least two heads
outside `L (k+1)` and at most one head in `L (k-1) ∪ (L k \ T)`. -/
def WClosed (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (k : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ L k ∧ (∀ t ∈ T, 2 ≤ (outN D V t \ L (k+1)).card) ∧
    ∀ t ∈ T, (outN D V t ∩ (L (k-1) ∪ (L k \ T))).card ≤ 1

/-- **Law U at a wide top from small weakly closed sets.** The hypotheses of `lawU_wide_nodeep`
with `nodeep` replaced by: every weakly closed set has at most one element. Then some
`z ∈ L k` has at most one head outside `L (k+1)`.
Proof: take a maximal weakly closed `T` (`|T| ≤ 1`); every `z ∈ B = L k \ T` has two heads in
`L (k-1) ∪ B`. With a tail `s ∈ L (k-1)`, `A = L (k-1) \ {s}`; otherwise `A = L (k-1)`.
`T = ∅`: `lcv2g` / `lcv2`. `T = {t}`: `|B| ≤ q`, vertices of `A` lose at most the head `t`:
`local_lcv` at `(r - 1, 0)` / `(r - 1, 1)`. -/
theorem lawU_wide_of_tsmall {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ q + 1)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (Tsmall : ∀ T, WClosed D V L k T → T.card ≤ 1) :
    ∃ z ∈ L k, (outN D V z \ L (k+1)).card ≤ 1 := by
  classical
  have H : DiagH D V L q r k u := ⟨free, sub, by omega, rq, kr, depth, size, quota, step⟩
  by_contra hno
  push Not at hno
  -- a maximal weakly closed set
  have hne : ((L k).powerset.filter (WClosed D V L k)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, empty_subset _, by simp, by simp⟩⟩
  obtain ⟨T, Tm, Tmax⟩ := exists_max_image ((L k).powerset.filter (WClosed D V L k))
    Finset.card hne
  obtain ⟨-, TW⟩ := mem_filter.mp Tm
  have Tsub : T ⊆ L k := TW.1
  have Tc := Tsmall T TW
  set B := L k \ T with hBdef
  have Bsub : B ⊆ L k := sdiff_subset
  have twoB : ∀ z ∈ B, 2 ≤ (outN D V z ∩ (L (k-1) ∪ B)).card := by
    intro z zm
    obtain ⟨zk, zT⟩ := mem_sdiff.mp zm
    by_contra h
    push Not at h
    have W' : WClosed D V L k (insert z T) := by
      refine ⟨insert_subset zk Tsub, fun t _ => hno t (by
        rcases mem_insert.mp ‹t ∈ insert z T› with rfl | h'
        · exact zk
        · exact Tsub h'), ?_⟩
      intro t tm
      have sub1 : outN D V t ∩ (L (k-1) ∪ (L k \ insert z T)) ⊆
          outN D V t ∩ (L (k-1) ∪ (L k \ T)) := by
        intro y ym
        obtain ⟨yo, yW⟩ := mem_inter.mp ym
        refine mem_inter.mpr ⟨yo, ?_⟩
        rcases mem_union.mp yW with h1 | h1
        · exact mem_union_left _ h1
        · obtain ⟨yk, yn⟩ := mem_sdiff.mp h1
          exact mem_union_right _ (mem_sdiff.mpr ⟨yk, fun yT => yn (mem_insert_of_mem yT)⟩)
      rcases mem_insert.mp tm with rfl | tT
      · have h' : (outN D V t ∩ (L (k-1) ∪ (L k \ T))).card ≤ 1 := by rw [← hBdef]; omega
        exact (card_le_card sub1).trans h'
      · exact (card_le_card sub1).trans (TW.2.2 t tT)
    have := Tmax (insert z T) (mem_filter.mpr ⟨mem_powerset.mpr W'.1, W'⟩)
    rw [card_insert_of_notMem zT] at this
    omega
  have Wsub' : ∀ X ⊆ L (k-1), X ∪ B ⊆ V := fun X hX =>
    union_subset (hX.trans (sub _)) (Bsub.trans (sub k))
  have hBc : B.card + T.card = (L k).card := card_sdiff_add_card_eq_card Tsub
  -- `A`-vertices lose at most the heads in `T`
  have lossA : ∀ X ⊆ L (k-1), ∀ a, outN D V a ⊆ X ∪ L k →
      (outN D V a).card ≤ (outN D (X ∪ B) a).card + T.card := by
    intro X hX a ha
    have sp : outN D V a ⊆ outN D (X ∪ B) a ∪ T := by
      intro y ym
      by_cases yT : y ∈ T
      · exact mem_union_right _ yT
      · refine mem_union_left _ (mem_outN.mpr ⟨?_, (mem_outN.mp ym).2⟩)
        rcases mem_union.mp (ha ym) with h1 | h1
        · exact mem_union_left _ h1
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h1, yT⟩)
    exact (card_le_card sp).trans (card_union_le _ _)
  have disjB : ∀ X ⊆ L (k-1), Disjoint X B := fun X hX =>
    disjoint_of_subset_right Bsub (disjoint_of_subset_left hX disj)
  by_cases tk : ∃ s ∈ L (k-1), ¬ NT D V L (k-1) s
  · obtain ⟨s, sA, ns⟩ := tk
    obtain ⟨-, -, fan, uniq, noIntoS, w, wm, sw⟩ :=
      H.tail_facts (k-1) (by omega) (by omega) s sA ns
    have noZs : ∀ z ∈ L k, ¬ D z s = true := by
      intro z zm zs
      obtain ⟨p, pm, pz⟩ := pred z zm
      by_cases ps : p = s
      · subst ps
        exact free z (1+1) (by omega) (by omega)
          (.step (sub _ pm) zs (.step (sub k zm) pz (.refl z)))
      · have wp := fan w wm p pm ps
        exact free z (1+1+1+1) (by omega) (by omega)
          (.step (sub _ sA) zs (.step (sub _ wm) sw (.step (sub _ pm) wp
            (.step (sub k zm) pz (.refl z)))))
    have hA := size (k-1) (by omega) (by omega)
    have A'sub : (L (k-1)).erase s ⊆ L (k-1) := erase_subset _ _
    have A'card : ((L (k-1)).erase s).card = r - 1 := by rw [card_erase_of_mem sA, hA]
    have keepA' : ∀ a ∈ (L (k-1)).erase s, outN D V a ⊆ (L (k-1)).erase s ∪ L k := by
      intro a am y ym
      obtain ⟨as, aA⟩ := mem_erase.mp am
      have nt : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := uniq a aA as
      rcases mem_union.mp (nt ym) with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noIntoS a aA as (mem_outN.mp ym).2
      · rw [show k - 1 + 1 = k by omega] at h1; exact mem_union_right _ h1
    have degB : ∀ z ∈ B, 2 ≤ (outN D ((L (k-1)).erase s ∪ B) z).card := by
      intro z zm
      refine (twoB z zm).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yo, yW⟩ := mem_inter.mp ym
      refine mem_outN.mpr ⟨?_, (mem_outN.mp yo).2⟩
      rcases mem_union.mp yW with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noZs z (Bsub zm) (mem_outN.mp yo).2
      · exact mem_union_right _ h1
    have degA : ∀ a ∈ (L (k-1)).erase s,
        r ≤ (outN D ((L (k-1)).erase s ∪ B) a).card + T.card := fun a am =>
      (quota (k-1) (by omega) (by omega) a (mem_erase.mp am).2).trans
        (lossA _ A'sub a (keepA' a am))
    rcases T.eq_empty_or_nonempty with hT | hT
    · subst hT
      refine lcv2g (r := r - 1) (d := r) (disjB _ A'sub) (free.mono_set (Wsub' _ A'sub))
        (by omega) (by omega) (by omega) (Or.inr (by omega)) A'card (by simp at hBc; omega)
        (fun a am => by have := degA a am; simpa using this) degB
    · have T1 : T.card = 1 := by have := card_pos.mpr hT; omega
      exact local_lcv (r := r - 1) (q := q) (B := B) (by omega) (by omega) (by omega) 0
        ((L (k-1)).erase s) (disjB _ A'sub) (free.mono_set (Wsub' _ A'sub)) (by omega)
        (by omega) (fun a am => by have := degA a am; omega)
        (fun z zm => by have := degB z zm; omega)
  · push Not at tk
    have keepTop : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
      intro a am
      have : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := tk a am
      rwa [show k - 1 + 1 = k by omega] at this
    have degB : ∀ z ∈ B, 2 ≤ (outN D (L (k-1) ∪ B) z).card := by
      intro z zm
      refine (twoB z zm).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yo, yW⟩ := mem_inter.mp ym
      exact mem_outN.mpr ⟨yW, (mem_outN.mp yo).2⟩
    have degA : ∀ a ∈ L (k-1), r ≤ (outN D (L (k-1) ∪ B) a).card + T.card := fun a am =>
      (quota (k-1) (by omega) (by omega) a am).trans (lossA _ subset_rfl a (keepTop a am))
    have hA := size (k-1) (by omega) (by omega)
    rcases T.eq_empty_or_nonempty with hT | hT
    · subst hT
      refine lcv2 (disjB _ subset_rfl) (free.mono_set (Wsub' _ subset_rfl)) r4 rq hA
        (by simp at hBc; omega) (fun a am => by have := degA a am; simpa using this) degB
    · have T1 : T.card = 1 := by have := card_pos.mpr hT; omega
      exact local_lcv (r := r - 1) (q := q) (B := B) (by omega) (by omega) (by omega) 1
        (L (k-1)) (disjB _ subset_rfl) (free.mono_set (Wsub' _ subset_rfl)) (by omega)
        (by omega) (fun a am => by have := degA a am; omega) degB

/-- **Instance of `Tsmall`:** without deep heads every weakly closed set is empty (its vertices
would all have a head inside it, forcing a cycle of length `≥ q + 1`, so `T = L k`, against
`lawU_wide_nodeep`). -/
theorem tsmall_of_nodeep {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ q + 1)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (nodeep : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, j + 2 ≤ k → y ∉ L j)
    (T : Finset ℕ) (TW : WClosed D V L k T) : T.card ≤ 1 := by
  classical
  obtain ⟨Tsub, T2, T1⟩ := TW
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst hT; simp
  exfalso
  -- every `t ∈ T` has a head in `T`
  have inT : ∀ t ∈ T, ∃ y ∈ T, D t y = true := by
    intro t tm
    by_contra h
    push Not at h
    have tk := Tsub tm
    have sub1 : outN D V t \ L (k+1) ⊆ outN D V t ∩ (L (k-1) ∪ (L k \ T)) := by
      intro y ym
      obtain ⟨yo, yn⟩ := mem_sdiff.mp ym
      refine mem_inter.mpr ⟨yo, ?_⟩
      obtain ⟨j, jle, yj⟩ := step k (by omega) le_rfl t tk y yo
      rcases (show j + 2 ≤ k ∨ j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1 | h1
      · exact absurd yj (nodeep t tk y yo j h1)
      · exact mem_union_left _ (h1 ▸ yj)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, fun yT => h y yT (mem_outN.mp yo).2⟩)
      · exact absurd (h1 ▸ yj) yn
    have := (T2 t tm).trans ((card_le_card sub1).trans (T1 t tm))
    omega
  -- so `G[T]` has a closed walk, of length `≥ q + 1`, and `T = L k`
  have notfree : ¬ QFree D T T.card := by
    intro fT
    obtain ⟨t, tm, ht⟩ := exists_sink fT hT le_rfl
    obtain ⟨y, yT, ty⟩ := inT t tm
    exact ht y yT ty
  obtain ⟨c, g, g1, gT, wc⟩ : ∃ c g, 1 ≤ g ∧ g ≤ T.card ∧ Walk D T c c g := by
    by_contra h; push Not at h
    exact notfree (fun a ℓ h1 h2 w => h a ℓ h1 h2 w)
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) (wc.mono (Tsub.trans (sub k)))
  have TL : T = L k := eq_of_subset_of_card_le Tsub (by omega)
  obtain ⟨z, zm, hz⟩ := lawU_wide_nodeep L free sub r4 rq k2 kr depth size wide disj quota step
    pred nodeep
  have := T2 z (TL ▸ zm)
  omega

/-- `lawU_wide_nodeep` recovered from `lawU_wide_of_tsmall` and `tsmall_of_nodeep`. -/
theorem lawU_wide_nodeep' {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ q + 1)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (nodeep : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, j + 2 ≤ k → y ∉ L j) :
    ∃ z ∈ L k, (outN D V z \ L (k+1)).card ≤ 1 :=
  lawU_wide_of_tsmall L free sub r4 rq k2 kr depth size wide disj quota step pred
    (tsmall_of_nodeep L free sub r4 rq k2 kr depth size wide disj quota step pred nodeep)

/-- **LCV2 over a wide `A`.** `A ∪ B` (disjoint) q-free, `|A| = r + a ≤ q`, `4 ≤ r ≤ q`,
`|B| ≤ q + 1`, every vertex of `A` with `≥ r` heads in `A ∪ B`, every vertex of `B` with
`≥ a + 2` heads in `A ∪ B`: impossible. (Induction on `a`, deleting a source of `G[A]`; base
`lcv2`.) -/
theorem lcv2_wide {D : CH.Digraph} {q r : ℕ} {B : Finset ℕ} (r4 : 4 ≤ r) (rq : r ≤ q)
    (hB : B.card ≤ q + 1) :
    ∀ a (A : Finset ℕ), Disjoint A B → QFree D (A ∪ B) q → A.card = r + a → A.card ≤ q →
      (∀ x ∈ A, r ≤ (outN D (A ∪ B) x).card) →
      (∀ b ∈ B, a + 2 ≤ (outN D (A ∪ B) b).card) → False := by
  classical
  intro a
  induction a with
  | zero =>
    intro A disj free hA _ degA degB
    exact lcv2 disj free r4 rq (by simpa using hA) hB degA (fun b bm => by simpa using degB b bm)
  | succ a ih =>
    intro A disj free hA hAq degA degB
    -- a source `z` of `G[A]`: no arc from `A` into `z`
    obtain ⟨h, hh⟩ := exists_rank A (free.mono_set subset_union_left) hAq
    obtain ⟨z, zm, zmin⟩ := exists_min_image A h (card_pos.mp (by omega))
    have noin : ∀ x ∈ A, ¬ D x z = true := by
      intro x xm arc
      have := hh x xm z zm arc
      have := zmin x xm
      omega
    have sub' : A.erase z ∪ B ⊆ A ∪ B := union_subset_union (erase_subset _ _) subset_rfl
    refine ih (A.erase z) (disjoint_of_subset_left (erase_subset _ _) disj)
      (free.mono_set sub') (by rw [card_erase_of_mem zm]; omega)
      ((card_le_card (erase_subset _ _)).trans hAq) ?_ ?_
    · intro x xm
      have xA := mem_of_mem_erase xm
      refine (degA x xA).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yW, arc⟩ := mem_outN.mp ym
      refine mem_outN.mpr ⟨?_, arc⟩
      rcases mem_union.mp yW with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noin x xA arc
      · exact mem_union_right _ h1
    · intro b bm
      have := degB b bm
      have sub2 : (outN D (A ∪ B) b).erase z ⊆ outN D (A.erase z ∪ B) b := by
        intro y ym
        obtain ⟨yz, yo⟩ := mem_erase.mp ym
        obtain ⟨yW, arc⟩ := mem_outN.mp yo
        refine mem_outN.mpr ⟨?_, arc⟩
        rcases mem_union.mp yW with h1 | h1
        · exact mem_union_left _ (mem_erase.mpr ⟨yz, h1⟩)
        · exact mem_union_right _ h1
      have := card_le_card sub2
      have := pred_card_le_card_erase (s := outN D (A ∪ B) b) (a := z)
      omega

/-! ## Diag4, part 1: the cycle count (claude, 29 Nov) -/

/-- **Cycle count.** `A ∪ B` (disjoint) q-free and containing a closed walk, `|A| = α`, every
`a ∈ A` with `≥ ρ - b a` heads in `A ∪ B`, `ρ ≤ α + 1`, `|B| + m + α ≤ q + ρ`, `1 ≤ m`: then
`Σ b ≥ m α`. (The proof of `local_cvb`, which is the case `α = ρ = r`, `m = 1`, with the
existence of a cycle as a hypothesis instead of out-degrees on `B`.) -/
theorem local_cyc {D : CH.Digraph} {q α ρ m : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (hA : A.card = α) (hρ : ρ ≤ α + 1)
    (hB : B.card + m + α ≤ q + ρ) (m1 : 1 ≤ m) (q1 : 1 ≤ q) (b : ℕ → ℕ)
    (hβ : ∑ a ∈ A, b a + 1 ≤ m * α)
    (degA : ∀ a ∈ A, ρ ≤ (outN D (A ∪ B) a).card + b a)
    (cyc : ∃ c g, 1 ≤ g ∧ Walk D (A ∪ B) c c g) : False := by
  classical
  have hWc : (A ∪ B).card = α + B.card := by rw [card_union_of_disjoint disj, hA]
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g := by
    obtain ⟨c, g, g1, w⟩ := cyc; exact ⟨g, c, g1, w⟩
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk D (A ∪ B) c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) wc
  have g2 : 2 ≤ g := by omega
  obtain ⟨f, f0, fg, hf⟩ := wc.toFun
  set F : ℕ → ℕ := fun n => f (n % g) with hFdef
  have per : ∀ n, F (n + g) = F n := by intro n; simp [hFdef, Nat.add_mod_right]
  have arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true := by
    intro n
    have hlt : n % g < g := Nat.mod_lt _ (by omega)
    have h1 : (n + 1) % g = (n % g + 1) % g := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega)]
    by_cases h : n % g + 1 < g
    · have e : (n + 1) % g = n % g + 1 := by rw [h1, Nat.mod_eq_of_lt h]
      simp only [hFdef, e]
      exact hf (n % g) hlt
    · have e1 : n % g + 1 = g := by omega
      have e : (n + 1) % g = 0 := by rw [h1, e1, Nat.mod_self]
      simp only [hFdef, e]
      have := hf (n % g) hlt
      rw [e1, fg, ← f0] at this
      exact this
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  have memF : ∀ n, F n ∈ A ∪ B := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have Feq := fun {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) =>
    F_eq arcF minw per g2 e hx hy
  -- the cycle `C`
  set C := (range g).image F with hC
  have Csub : C ⊆ A ∪ B := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  have memC : ∀ w, w ∈ C ↔ ∃ j, j < g ∧ F j = w := by
    intro w; simp [hC, mem_image, mem_range]
  have Ccard : C.card = g := by
    rw [hC, card_image_of_injOn, card_range]
    intro x hx y hy e
    have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
    rcases Feq e (by omega) (by omega) with h | h | h <;> omega
  set O := (A ∪ B) \ C with hO
  have Ocard : O.card + g = α + B.card := by
    rw [hO, card_sdiff_of_subset Csub, Ccard]; have := card_le_card Csub; omega
  -- the cycle meets `A`
  have meetA : ∃ a ∈ A, a ∈ C := by
    by_contra h
    push Not at h
    have : C ⊆ B := by
      intro w wm
      rcases mem_union.mp (Csub wm) with h1 | h1
      · exact absurd wm (h w h1)
      · exact h1
    have := card_le_card this
    omega
  -- `|O| + 2 ≤ ρ`, and the cycle splits `A` into `A ∩ C` and `A ∩ O`
  have Osmall : O.card + 2 ≤ ρ := by omega
  have Osub : O ⊆ A ∪ B := sdiff_subset
  have COdisj : Disjoint C O := by
    rw [hO]; exact disjoint_sdiff
  have Asplit : (A ∩ C).card + (A ∩ O).card = α := by
    have h1 := card_inter_add_card_sdiff A C
    have h2 : A \ C = A ∩ O := by
      ext y; simp only [mem_sdiff, mem_inter, hO, mem_union]; tauto
    rw [← h2]; omega
  have AOle : (A ∩ O).card ≤ O.card := card_le_card inter_subset_right
  -- the two-step law
  have two : ∀ i, i < g → ∀ x ∈ A ∪ B, D (F i) x = true → ∀ w ∈ outN D (A ∪ B) x, w ∈ C →
      ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ F (i + d) = w := by
    intro i ig x xW ax w wo wC
    exact F_reach arcF minw per ig ((memC w).mp wC)
      (.step xW ax (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w))) (by omega)
  -- `Y0`: vertices of `A ∩ O` with small defect; each has `≥ 3` heads on the cycle
  set Y0 := (A ∩ O).filter (fun y => b y + O.card + 2 ≤ ρ) with hY0
  have Y0sub : Y0 ⊆ A ∩ O := filter_subset _ _
  have noA : ∀ a ∈ A ∩ C, ∀ y ∈ Y0, ¬ D a y = true := by
    intro a am y ym ay
    obtain ⟨i, ig, rfl⟩ := (memC _).mp (mem_inter.mp am).2
    obtain ⟨yAO, yb⟩ := mem_filter.mp ym
    have yb' : b y + O.card + 2 ≤ ρ := yb
    have yA := (mem_inter.mp yAO).1
    have yO := (mem_inter.mp yAO).2
    have noloop : ¬ D y y = true := fun h =>
      free y 1 le_rfl (by omega) (.step (Osub yO) h (.refl y))
    have inO : outN D (A ∪ B) y \ C ⊆ O.erase y := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
      refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩⟩
      rintro rfl; exact noloop (mem_outN.mp wo).2
    have c2 := card_le_card inO
    rw [card_erase_of_mem yO] at c2
    have sp := card_inter_add_card_sdiff (outN D (A ∪ B) y) C
    have dy : ρ ≤ (outN D (A ∪ B) y).card + b y := degA y yA
    have c2' : (outN D (A ∪ B) y \ C).card ≤ O.card - 1 := c2
    have Opos : 1 ≤ O.card := card_pos.mpr ⟨y, yO⟩
    obtain ⟨w1, w1m, w2, w2m, w3, w3m, h12, h13, h23⟩ :=
      two_lt_card.mp (show 2 < (outN D (A ∪ B) y ∩ C).card by omega)
    obtain ⟨d1, a1, b1, e1⟩ :=
      two i ig y (Osub yO) ay w1 (mem_inter.mp w1m).1 (mem_inter.mp w1m).2
    obtain ⟨d2, a2, b2, e2⟩ :=
      two i ig y (Osub yO) ay w2 (mem_inter.mp w2m).1 (mem_inter.mp w2m).2
    obtain ⟨d3, a3, b3, e3⟩ :=
      two i ig y (Osub yO) ay w3 (mem_inter.mp w3m).1 (mem_inter.mp w3m).2
    rcases (show d1 = d2 ∨ d1 = d3 ∨ d2 = d3 by omega) with h | h | h
    · exact h12 (e1.symm.trans (h ▸ e2))
    · exact h13 (e1.symm.trans (h ▸ e3))
    · exact h23 (e2.symm.trans (h ▸ e3))
  -- defect lower bounds
  have bC : ∀ a ∈ A ∩ C, ρ + Y0.card ≤ b a + O.card + 1 := by
    intro a am
    obtain ⟨i, ig, rfl⟩ := (memC _).mp (mem_inter.mp am).2
    have one : outN D (A ∪ B) (F i) ∩ C ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig ((memC w).mp wC)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    have c1 := (card_le_card one).trans (card_singleton _).le
    have split := card_inter_add_card_sdiff (outN D (A ∪ B) (F i)) C
    have sd : outN D (A ∪ B) (F i) \ C ⊆ O \ Y0 := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩, fun wy => ?_⟩
      exact noA (F i) am w wy (mem_outN.mp wo).2
    have c3 := card_le_card sd
    rw [card_sdiff_of_subset (Y0sub.trans inter_subset_right)] at c3
    have := degA (F i) (mem_inter.mp am).1
    have := card_le_card (Y0sub.trans inter_subset_right)
    omega
  have bO : ∀ y ∈ (A ∩ O) \ Y0, ρ ≤ b y + O.card + 1 := by
    intro y ym
    obtain ⟨yAO, yY⟩ := mem_sdiff.mp ym
    by_contra h
    exact yY (mem_filter.mpr ⟨yAO, by omega⟩)
  -- sum the defects
  obtain ⟨a0, a0A, a0C⟩ := meetA
  set δ := ρ - (O.card + 2) + 1 with hδ
  have S1 : (A ∩ C).card * (δ + Y0.card) ≤ ∑ a ∈ A ∩ C, b a := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun a am => by have := bC a am; omega)
  have S2 : ((A ∩ O) \ Y0).card * δ ≤ ∑ y ∈ (A ∩ O) \ Y0, b y := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun y ym => by have := bO y ym; omega)
  have S2' : ∑ y ∈ (A ∩ O) \ Y0, b y ≤ ∑ y ∈ A ∩ O, b y :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have Ssplit : ∑ a ∈ A ∩ C, b a + ∑ y ∈ A ∩ O, b y ≤ ∑ a ∈ A, b a := by
    rw [← sum_union (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right COdisj))]
    exact sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_left inter_subset_left)
      (fun _ _ _ => Nat.zero_le _)
  have cY : ((A ∩ O) \ Y0).card + Y0.card = (A ∩ O).card := card_sdiff_add_card_eq_card Y0sub
  -- `|A ∩ C| ≥ δ`, so the defects total at least `δ r ≥ r`
  have pδ : δ ≤ (A ∩ C).card := by omega
  have key : δ * α ≤ (A ∩ C).card * (δ + Y0.card) + ((A ∩ O) \ Y0).card * δ := by
    have h2 : δ * Y0.card ≤ (A ∩ C).card * Y0.card := Nat.mul_le_mul_right _ pδ
    have h3 : δ * α = δ * (A ∩ C).card + δ * ((A ∩ O) \ Y0).card + δ * Y0.card := by
      rw [← Asplit, ← cY]; ring
    rw [h3]; nlinarith
  have δm : m ≤ δ := by omega
  have : m * α ≤ δ * α := Nat.mul_le_mul_right _ δm
  omega




/-! ## Diag4, part 2: the local core with deep vertices (claude, 29 Nov) -/

/-- Double count: arcs from `A` into `Z` are at most `Σ_{z ∈ Z} f z` when `z` has at most
`f z` in-neighbours in `A`. -/
theorem sum_arcs_le {D : CH.Digraph} {W A Z : Finset ℕ} (f : ℕ → ℕ) (ZW : Z ⊆ W)
    (h : ∀ z ∈ Z, (A.filter (fun a => D a z = true)).card ≤ f z) :
    ∑ a ∈ A, (outN D W a ∩ Z).card ≤ ∑ z ∈ Z, f z := by
  classical
  have e1 : ∀ a, (outN D W a ∩ Z).card = ∑ z ∈ Z, if D a z = true then 1 else 0 := by
    intro a
    rw [← card_filter]
    congr 1
    ext z
    simp only [mem_inter, mem_outN, mem_filter]
    constructor
    · rintro ⟨⟨-, h⟩, hz⟩; exact ⟨hz, h⟩
    · rintro ⟨hz, h⟩; exact ⟨⟨ZW hz, h⟩, hz⟩
  rw [sum_congr rfl (fun a _ => e1 a), sum_comm]
  refine sum_le_sum (fun z zm => ?_)
  rw [← card_filter]
  exact h z zm

/-- **The local core.** `A ∪ B` (disjoint) q-free, `|A| = r`, `4 ≤ r ≤ q`, `|B| ≤ r + 1`, every
`a ∈ A` with `≥ r` heads in `A ∪ B`; `Z ⊆ B` ("deep" vertices, no out-degree requirement), every
`b ∈ B \ Z` with `≥ 2` heads in `A ∪ B`; every `z ∈ Z` has two labels `p z`, `p₂ z` with
(c1) only `p z` in `A` points to `z`, (c2) no `a ∈ A \ {p z, p₂ z}` points to an in-neighbour of
`z` in `B`, (c3) no `a ∈ A \ {p z, p₂ z}` points to `p z`. Then `False`. -/
theorem core_wide {D : CH.Digraph} {q r : ℕ} {A B Z : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r4 : 4 ≤ r) (rq : r ≤ q)
    (hA : A.card = r) (hB : B.card ≤ r + 1)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (ZB : Z ⊆ B) (degB : ∀ b ∈ B, b ∉ Z → 2 ≤ (outN D (A ∪ B) b).card)
    (p p₂ : ℕ → ℕ)
    (c1 : ∀ z ∈ Z, ∀ a ∈ A, a ≠ p z → ¬ D a z = true)
    (c2 : ∀ z ∈ Z, ∀ a ∈ A, a ≠ p z → a ≠ p₂ z → ∀ t ∈ B, D t z = true → ¬ D a t = true)
    (c3 : ∀ z ∈ Z, ∀ a ∈ A, a ≠ p z → a ≠ p₂ z → ¬ D a (p z) = true) : False := by
  classical
  have AW : A ⊆ A ∪ B := subset_union_left
  have BW : B ⊆ A ∪ B := subset_union_right
  have sinkA : ∀ X ⊆ A, X.Nonempty → ∃ c ∈ X, ∀ w ∈ X, ¬ D c w = true := fun X hX ne =>
    exists_sink (free.mono_set (hX.trans AW)) ne ((card_le_card hX).trans (hA.le.trans rq))
  have small : ∀ c ∈ A, ∀ S : Finset ℕ, outN D (A ∪ B) c ⊆ S → S.card < r → False :=
    fun c cA S hS hc => by have := card_le_card hS; have := degA c cA; omega
  have e1 : ∀ x ∈ B, (B.erase x).card + 1 = B.card := fun x xm => by
    rw [card_erase_of_mem xm]; have := card_pos.mpr ⟨x, xm⟩; omega
  have e2 : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ((B.erase x).erase y).card + 2 = B.card := by
    intro x xm y ym ne
    have := e1 x xm
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, ym⟩)]
    have := card_pos.mpr ⟨y, mem_erase.mpr ⟨ne.symm, ym⟩⟩; omega
  have hA0 : A.Nonempty := card_pos.mp (by omega)
  have noloop : ∀ x ∈ A ∪ B, ¬ D x x = true := fun x xm h =>
    free x 1 le_rfl (by omega) (.step xm h (.refl x))
  -- the sink of `G[A \ {p z, p₂ z}]`: its heads lie in `{p₂ z} ∪ (B \ ({z} ∪ in-nbrs of z))`
  have cz : ∀ z ∈ Z, ∃ c ∈ A, c ≠ p z ∧ c ≠ p₂ z ∧
      outN D (A ∪ B) c ⊆ insert (p₂ z) (B.filter (fun t => t ≠ z ∧ ¬ D t z = true)) := by
    intro z zm
    have ne : ((A.erase (p z)).erase (p₂ z)).Nonempty := by
      rw [← card_pos]
      have h1 := card_le_card (erase_subset (p z) A)
      have h2 : A.card ≤ (A.erase (p z)).card + 1 := by
        by_cases hp : p z ∈ A
        · rw [card_erase_of_mem hp]; omega
        · rw [erase_eq_of_notMem hp]; omega
      have h3 : (A.erase (p z)).card ≤ ((A.erase (p z)).erase (p₂ z)).card + 1 := by
        by_cases hp : p₂ z ∈ A.erase (p z)
        · rw [card_erase_of_mem hp]; have := card_pos.mpr ⟨_, hp⟩; omega
        · rw [erase_eq_of_notMem hp]; omega
      omega
    obtain ⟨c, cm, hc⟩ := sinkA _ ((erase_subset _ _).trans (erase_subset _ _)) ne
    obtain ⟨cp2, cm'⟩ := mem_erase.mp cm
    obtain ⟨cp, cA⟩ := mem_erase.mp cm'
    refine ⟨c, cA, cp, cp2, fun y ym => ?_⟩
    obtain ⟨yW, cy⟩ := mem_outN.mp ym
    rcases mem_union.mp yW with yA | yB
    · by_cases y2 : y = p₂ z
      · exact y2 ▸ mem_insert_self _ _
      · exfalso
        by_cases y1 : y = p z
        · exact c3 z zm c cA cp cp2 (y1 ▸ cy)
        · exact hc y (mem_erase.mpr ⟨y2, mem_erase.mpr ⟨y1, yA⟩⟩) cy
    · refine mem_insert_of_mem (mem_filter.mpr ⟨yB, ?_, fun yz => ?_⟩)
      · rintro rfl; exact c1 y zm c cA cp cy
      · exact c2 z zm c cA cp cp2 y yB yz cy
  -- `z ∈ Z` has at most one in-neighbour in `A`; an in-neighbour of `z` at most two
  have inZ : ∀ z ∈ Z, (A.filter (fun a => D a z = true)).card ≤ 1 := by
    intro z zm
    refine (card_le_card (?_ : A.filter (fun a => D a z = true) ⊆ {p z})).trans (card_singleton _).le
    intro a am
    obtain ⟨aA, az⟩ := mem_filter.mp am
    by_contra h
    exact c1 z zm a aA (fun e => h (mem_singleton.mpr e)) az
  have inI : ∀ z ∈ Z, ∀ t ∈ B, D t z = true → (A.filter (fun a => D a t = true)).card ≤ 2 := by
    intro z zm t tB tz
    refine (card_le_card (?_ : A.filter (fun a => D a t = true) ⊆ {p z, p₂ z})).trans card_le_two
    intro a am
    obtain ⟨aA, at'⟩ := mem_filter.mp am
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact c2 z zm a aA h.1 h.2 t tB tz at'
  -- a vertex of `A` with all heads in `Z` is impossible
  have noAZ : ∀ a ∈ A, outN D (A ∪ B) a ⊆ Z → False := by
    intro a aA ha
    have ne : (A.erase a).Nonempty := by rw [← card_pos, card_erase_of_mem aA]; omega
    obtain ⟨c, cm, hc⟩ := sinkA _ (erase_subset _ _) ne
    obtain ⟨ca, cA⟩ := mem_erase.mp cm
    have NB : outN D (A ∪ B) a ⊆ B := ha.trans ZB
    refine small c cA (insert a (B \ outN D (A ∪ B) a)) ?_ ?_
    · intro y ym
      obtain ⟨yW, cy⟩ := mem_outN.mp ym
      rcases mem_union.mp yW with yA | yB
      · by_cases ya : y = a
        · exact ya ▸ mem_insert_self _ _
        · exact absurd cy (hc y (mem_erase.mpr ⟨ya, yA⟩))
      · refine mem_insert_of_mem (mem_sdiff.mpr ⟨yB, fun yN => ?_⟩)
        have yZ := ha yN
        have pa : a = p y := by
          by_contra h; exact c1 y yZ a aA h (mem_outN.mp yN).2
        exact c1 y yZ c cA (fun e => ca (e.trans pa.symm)) cy
    · have := card_insert_le a (B \ outN D (A ∪ B) a)
      rw [card_sdiff_of_subset NB] at this
      have := card_le_card NB
      have := degA a aA
      omega
  rcases (show Z.card = 0 ∨ Z.card = 1 ∨ 2 ≤ Z.card by omega) with h0 | h1 | h2
  · -- no deep vertex: `lcv2`
    have Ze : Z = ∅ := card_eq_zero.mp h0
    exact lcv2 disj free r4 rq hA (by omega) degA
      (fun b bm => degB b bm (by rw [Ze]; exact notMem_empty b))
  · -- one deep vertex `z`
    obtain ⟨z, rfl⟩ := card_eq_one.mp h1
    have zZ : z ∈ ({z} : Finset ℕ) := mem_singleton_self z
    have zB := ZB zZ
    by_cases hI : ∃ t ∈ B, D t z = true
    · obtain ⟨t, tB, tz⟩ := hI
      have tz' : t ≠ z := by rintro rfl; exact noloop t (BW tB) tz
      set B' := (B.erase z).erase t with hB'
      have B'B : B' ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
      have hB'c : B'.card + 2 = B.card := e2 z zB t tB tz'.symm
      have disj' : Disjoint A B' := disjoint_of_subset_right B'B disj
      have W'sub : A ∪ B' ⊆ A ∪ B := union_subset_union subset_rfl B'B
      have Rz : ({z, t} : Finset ℕ) ⊆ A ∪ B := by
        intro x xm
        rcases mem_insert.mp xm with rfl | h
        · exact BW zB
        · rw [mem_singleton.mp h]; exact BW tB
      by_cases cyc : ∃ c g, 1 ≤ g ∧ Walk D (A ∪ B') c c g
      · refine local_cyc (α := r) (ρ := r) (m := 1) disj' (free.mono_set W'sub) hA (by omega)
          (by omega) le_rfl (by omega) (fun a => (outN D (A ∪ B) a ∩ {z, t}).card) ?_ ?_ cyc
        · have := sum_arcs_le (D := D) (W := A ∪ B) (A := A) (Z := {z, t})
            (fun x => if x = z then 1 else 2) Rz (by
              intro x xm
              rcases mem_insert.mp xm with rfl | h
              · simpa using inZ x zZ
              · rw [mem_singleton.mp h, if_neg tz']; exact inI z zZ t tB tz)
          rw [sum_insert (by simpa using tz'.symm), sum_singleton, if_pos rfl, if_neg tz']
            at this
          omega
        · intro a aA
          have sp : outN D (A ∪ B) a ⊆ outN D (A ∪ B') a ∪ (outN D (A ∪ B) a ∩ {z, t}) := by
            intro y ym
            obtain ⟨yW, ay⟩ := mem_outN.mp ym
            by_cases yR : y ∈ ({z, t} : Finset ℕ)
            · exact mem_union_right _ (mem_inter.mpr ⟨ym, yR⟩)
            · refine mem_union_left _ (mem_outN.mpr ⟨?_, ay⟩)
              simp only [mem_insert, mem_singleton, not_or] at yR
              rcases mem_union.mp yW with h | h
              · exact mem_union_left _ h
              · exact mem_union_right _ (mem_erase.mpr ⟨yR.2, mem_erase.mpr ⟨yR.1, h⟩⟩)
          have := (card_le_card sp).trans (card_union_le _ _)
          have := degA a aA
          omega
      · have fr : QFree D (A ∪ B') (A ∪ B').card := fun a ℓ h1 _ w => cyc ⟨a, ℓ, h1, w⟩
        obtain ⟨v, vm, hv⟩ := exists_sink fr (hA0.mono subset_union_left) le_rfl
        have hvR : outN D (A ∪ B) v ⊆ {z, t} := by
          intro y ym
          obtain ⟨yW, vy⟩ := mem_outN.mp ym
          by_contra yR
          simp only [mem_insert, mem_singleton, not_or] at yR
          refine hv y ?_ vy
          rcases mem_union.mp yW with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_erase.mpr ⟨yR.2, mem_erase.mpr ⟨yR.1, h⟩⟩)
        rcases mem_union.mp vm with vA | vB'
        · exact small v vA {z, t} hvR (by have := card_le_two (a := z) (b := t); omega)
        · have vB := B'B vB'
          obtain ⟨vt, vm'⟩ := mem_erase.mp vB'
          obtain ⟨vz, -⟩ := mem_erase.mp vm'
          have d2 := degB v vB (by simpa using vz)
          have vz' : D v z = true := by
            by_contra h
            have : outN D (A ∪ B) v ⊆ {t} := by
              intro y ym
              rcases mem_insert.mp (hvR ym) with rfl | h'
              · exact absurd (mem_outN.mp ym).2 h
              · exact h'
            have := card_le_card this
            simp at this; omega
          obtain ⟨c, cA, cp, cp2, hc⟩ := cz z zZ
          refine small c cA (insert (p₂ z) ((B'.erase v))) ?_ ?_
          · intro y ym
            rcases mem_insert.mp (hc ym) with h | h
            · exact h ▸ mem_insert_self _ _
            · obtain ⟨yB, yz, yI⟩ := mem_filter.mp h
              refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr
                ⟨yz, yB⟩⟩⟩)
              · rintro rfl; exact yI vz'
              · rintro rfl; exact yI tz
          · have := card_insert_le (p₂ z) (B'.erase v)
            rw [card_erase_of_mem vB'] at this
            omega
    · -- `z` has no in-neighbour in `B`: delete it, `local_lcv` at `r - 1`
      push Not at hI
      have Bz : (B.erase z).card ≤ q := by have := e1 z zB; omega
      have WE : A ∪ B.erase z = (A ∪ B).erase z := by
        rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp disj zB)]
      refine local_lcv (r := r - 1) (q := q) (B := B.erase z) (by omega) (by omega) Bz 1 A
        (disjoint_of_subset_right (erase_subset _ _) disj)
        (free.mono_set (union_subset_union subset_rfl (erase_subset _ _))) (by omega)
        (by omega) ?_ ?_
      · intro a aA
        rw [WE, outN_erase]
        have := pred_card_le_card_erase (s := outN D (A ∪ B) a) (a := z)
        have := degA a aA
        omega
      · intro b bm
        obtain ⟨bz, bB⟩ := mem_erase.mp bm
        rw [WE, outN_erase, erase_eq_of_notMem (fun h => hI b bB (mem_outN.mp h).2)]
        exact degB b bB (by simpa using bz)
  · -- two or more deep vertices: delete `Z`
    set B' := B \ Z with hB'
    have B'B : B' ⊆ B := sdiff_subset
    have hB'c : B'.card + Z.card = B.card := card_sdiff_add_card_eq_card ZB
    have disj' : Disjoint A B' := disjoint_of_subset_right B'B disj
    have W'sub : A ∪ B' ⊆ A ∪ B := union_subset_union subset_rfl B'B
    by_cases cyc : ∃ c g, 1 ≤ g ∧ Walk D (A ∪ B') c c g
    · refine local_cyc (α := r) (ρ := r) (m := Z.card - 1) disj' (free.mono_set W'sub) hA
        (by omega) (by omega) (by omega) (by omega) (fun a => (outN D (A ∪ B) a ∩ Z).card) ?_
        ?_ cyc
      · have := sum_arcs_le (D := D) (W := A ∪ B) (A := A) (Z := Z) (fun _ => 1)
          (ZB.trans BW) inZ
        rw [sum_const, smul_eq_mul, mul_one] at this
        have : (Z.card - 1) * 4 ≤ (Z.card - 1) * r := Nat.mul_le_mul_left _ r4
        omega
      · intro a aA
        have sp : outN D (A ∪ B) a ⊆ outN D (A ∪ B') a ∪ (outN D (A ∪ B) a ∩ Z) := by
          intro y ym
          obtain ⟨yW, ay⟩ := mem_outN.mp ym
          by_cases yZ : y ∈ Z
          · exact mem_union_right _ (mem_inter.mpr ⟨ym, yZ⟩)
          · refine mem_union_left _ (mem_outN.mpr ⟨?_, ay⟩)
            rcases mem_union.mp yW with h | h
            · exact mem_union_left _ h
            · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yZ⟩)
        have := (card_le_card sp).trans (card_union_le _ _)
        have := degA a aA
        omega
    · have fr : QFree D (A ∪ B') (A ∪ B').card := fun a ℓ h1 _ w => cyc ⟨a, ℓ, h1, w⟩
      obtain ⟨v, vm, hv⟩ := exists_sink fr (hA0.mono subset_union_left) le_rfl
      have hvZ : outN D (A ∪ B) v ⊆ Z := by
        intro y ym
        obtain ⟨yW, vy⟩ := mem_outN.mp ym
        by_contra yZ
        refine hv y ?_ vy
        rcases mem_union.mp yW with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yZ⟩)
      rcases mem_union.mp vm with vA | vB'
      · exact noAZ v vA hvZ
      · obtain ⟨vB, vZ⟩ := mem_sdiff.mp vB'
        obtain ⟨z1, z1m, z2, z2m, ne12⟩ := one_lt_card.mp (show 1 < (outN D (A ∪ B) v).card by
          have := degB v vB vZ; omega)
        have z1Z := hvZ z1m; have z2Z := hvZ z2m
        have vz1 := (mem_outN.mp z1m).2; have vz2 := (mem_outN.mp z2m).2
        have vne1 : v ≠ z1 := fun e => vZ (e ▸ z1Z)
        have vne2 : v ≠ z2 := fun e => vZ (e ▸ z2Z)
        -- the sink `c_i` of `G[A \ {p z_i, p₂ z_i}]` is `p z_j`
        have cross : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → D v x = true →
            p y ≠ p x ∧ p y ≠ p₂ x := by
          intro x xZ y yZ nxy vx
          obtain ⟨c, cA, cp, cp2, hc⟩ := cz x xZ
          have cy : D c y = true := by
            by_contra h
            refine small c cA (insert (p₂ x) (((B.erase x).erase v).erase y)) ?_ ?_
            · intro w wm
              rcases mem_insert.mp (hc wm) with h' | h'
              · exact h' ▸ mem_insert_self _ _
              · obtain ⟨wB, wx, wI⟩ := mem_filter.mp h'
                refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_,
                  mem_erase.mpr ⟨wx, wB⟩⟩⟩)
                · rintro rfl; exact h (mem_outN.mp wm).2
                · rintro rfl; exact wI vx
            · have := card_insert_le (p₂ x) (((B.erase x).erase v).erase y)
              have hy : y ∈ (B.erase x).erase v :=
                mem_erase.mpr ⟨fun e => vZ (e ▸ yZ), mem_erase.mpr ⟨nxy.symm, ZB yZ⟩⟩
              rw [card_erase_of_mem hy] at this
              have := card_pos.mpr ⟨y, hy⟩
              have := e2 x (ZB xZ) v vB (fun e => vZ (e ▸ xZ))
              omega
          have e : c = p y := by
            by_contra h; exact c1 y yZ c cA h cy
          exact ⟨e ▸ cp, e ▸ cp2⟩
        obtain ⟨x12, -⟩ := cross z1 z1Z z2 z2Z ne12 vz1
        obtain ⟨x21, x21'⟩ := cross z2 z2Z z1 z1Z ne12.symm vz2
        obtain ⟨-, x12'⟩ := cross z1 z1Z z2 z2Z ne12 vz1
        -- the sink `σ` of `G[A]`
        obtain ⟨σ, σA, hσ⟩ := sinkA A subset_rfl hA0
        have NσB : ∀ y ∈ outN D (A ∪ B) σ, y ∈ B := by
          intro y ym
          obtain ⟨yW, σy⟩ := mem_outN.mp ym
          rcases mem_union.mp yW with h | h
          · exact absurd σy (hσ y h)
          · exact h
        have miss2 : ∀ x ∈ Z, ∀ y ∈ B, x ≠ y → ¬ D σ x = true → ¬ D σ y = true → False := by
          intro x xZ y yB nxy hx hy
          refine small σ σA ((B.erase x).erase y) ?_ ?_
          · intro w wm
            have wB := NσB w wm
            refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, wB⟩⟩
            · rintro rfl; exact hy (mem_outN.mp wm).2
            · rintro rfl; exact hx (mem_outN.mp wm).2
          · have := e2 x (ZB xZ) y yB nxy; omega
        -- `σ ∈ {p z_i, p₂ z_i}` for both `i`
        have inF : ∀ x ∈ Z, D v x = true → σ = p x ∨ σ = p₂ x := by
          intro x xZ vx
          by_contra h
          push Not at h
          exact miss2 x xZ v vB (fun e => vZ (e ▸ xZ)) (c1 x xZ σ σA h.1)
            (c2 x xZ σ σA h.1 h.2 v vB vx)
        rcases inF z1 z1Z vz1 with e1' | e1'
        · rcases inF z2 z2Z vz2 with e2' | e2'
          · exact x12 (e2'.symm.trans e1')
          · exact x21' (e1'.symm.trans e2')
        · rcases inF z2 z2Z vz2 with e2' | e2'
          · exact x12' (e2'.symm.trans e1')
          · -- `σ` is neither `p z1` nor `p z2`
            by_cases h1' : σ = p z1
            · exact x21' (h1'.symm.trans e2')
            by_cases h2' : σ = p z2
            · exact x12' (h2'.symm.trans e1')
            exact miss2 z1 z1Z z2 (ZB z2Z) ne12 (c1 z1 z1Z σ σA h1') (c1 z2 z2Z σ σA h2')
theorem rigid_reach3 {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (kj : k - j + 2 ≤ r)
    (size : ∀ i, j ≤ i → i < k - 1 → (L i).card ≤ r) (hA : (L (k-1)).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1))
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k-1))
    (far : ¬ ∃ n, n ≤ r - 2 ∧ Walk D V x p n) :
    ∃ p₂, ∀ a ∈ L (k-1), a ≠ p → (∃ n, n ≤ r - 2 ∧ Walk D V x a n) ∧
      (a ≠ p₂ → ∃ n, n ≤ r - 3 ∧ Walk D V x a n) := by
  classical
  set t := k - 1 - j with ht
  have t1 : 1 ≤ t := by omega
  have ranks : ∀ l, ∃ h : ℕ → ℕ, l < t →
      ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h a < h w := by
    intro l
    by_cases hl : l < t
    · obtain ⟨h, hh⟩ := exists_rank (L (j + l)) (free.mono_set (sub _))
        ((size (j+l) (by omega) (by omega)).trans rq)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hl' => absurd hl' hl⟩
  choose h hh using ranks
  have F : Flat D V (fun l => L (j + l)) h r t (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i hi => ?_, fun i hi a am w wm arc => hh i hi a am w wm arc,
      fun i hi v vm => ?_, fun i hi v vm => ?_⟩
    · show (L (j + i)).card ≤ r + 0
      have : (L (j+i)).card ≤ r := by
        by_cases h : j + i < k - 1
        · exact size _ (by omega) h
        · rw [show j + i = k - 1 by omega, hA]
      omega
    · show r ≤ _ + 0
      have := quota (j+i) (by omega) (by omega) v vm
      omega
    · show outN D V v ⊆ L (j + i) ∪ L (j + (i + 1))
      rw [show j + (i + 1) = j + i + 1 by omega]
      exact keep (j+i) (by omega) (by omega) v vm
  have inv : ∀ i, i < t → Good D V (fun l => L (j + l)) h r x i 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨x, by simpa using xm, ⟨0, le_rfl, .refl x⟩, ?_⟩)
      have := above_card_lt (h := h 0) (X := L (j + 0)) (by simpa using xm)
      have := size (j+0) (by omega) (by omega)
      dsimp only
      omega
    | succ i ih =>
      intro hi
      exact (F.good_step (by omega) (ih (by omega))).mono (by simp)
  set i0 := t - 1 with hi0
  have i0t : i0 < t := by omega
  have Lk1 : j + (i0 + 1) = k - 1 := by omega
  have nxt : ∀ w ∈ L (j + i0),
      r ≤ (outN D V w ∩ L (j + i0)).card + (outN D V w ∩ L (k-1)).card := by
    intro w wm
    have sp := F.split i0t wm
    try dsimp only at sp
    rw [Lk1] at sp
    omega
  have nop : ∀ w n, Near D V x n w → n + 1 ≤ r - 2 → p ∉ outN D V w := by
    intro w n nw hn pw
    obtain ⟨m, hm, wk⟩ := nw.next pw
    exact far ⟨m, by omega, wk⟩
  have miss : ∀ w n, Near D V x n w → n + 1 ≤ r - 2 →
      outN D V w ∩ L (k-1) ⊆ (L (k-1)).erase p := by
    intro w n nw hn z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl
    exact nop w n nw hn (mem_inter.mp zm).1
  have hin1 : ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + 1 ≤ r - 2 →
      1 ≤ (outN D V w ∩ L (j + i0)).card := by
    intro w wm n nw hn
    have c := nxt w wm
    have := card_le_card (miss w n nw hn)
    rw [card_erase_of_mem pm, hA] at this
    omega
  have chain : ∀ c, ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + c + 3 = r →
      (outN D V w ∩ L (j + i0)).card + c ≤ (above (h i0) (L (j + i0)) w).card := by
    intro c
    induction c with
    | zero =>
      intro w wm n nw hn
      have := F.in_le i0t wm
      try dsimp only at this
      omega
    | succ c ih =>
      intro w wm n nw hn
      have h1 := hin1 w wm n nw (by omega)
      obtain ⟨w', wm', nw', le⟩ := F.descend i0t wm nw (card_pos.mp (by omega))
      try dsimp only at wm' le
      have h2 := hin1 w' wm' (n+1) nw' (by omega)
      have := ih w' wm' (n+1) nw' (by omega)
      omega
  -- a vertex with one in-layer head, reached within `n`, reaches `L (k-1) \ {p}` within `n + 1`
  have full : ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + 1 ≤ r - 2 →
      (outN D V w ∩ L (j + i0)).card ≤ 1 → ∀ a ∈ L (k-1), a ≠ p → Near D V x (n+1) a := by
    intro w wm n nw hn c1 a am ap
    have c2 := nxt w wm
    have eq : outN D V w ∩ L (k-1) = (L (k-1)).erase p := by
      refine eq_of_subset_of_card_le (miss w n nw hn) ?_
      rw [card_erase_of_mem pm, hA]
      omega
    have : a ∈ (L (k-1)).erase p := mem_erase.mpr ⟨ap, am⟩
    rw [← eq] at this
    exact nw.next (mem_inter.mp this).1
  rcases inv i0 i0t with g | ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · exact absurd g (by omega)
  · try dsimp only at vm cv
    have c1 := chain (r - 3 - i0) v vm i0 nv (by omega)
    have h1 := hin1 v vm i0 nv (by omega)
    by_cases one : (outN D V v ∩ L (j + i0)).card ≤ 1
    · refine ⟨p, fun a am ap => ⟨?_, fun _ => ?_⟩⟩
      · obtain ⟨m, hm, wk⟩ := full v vm i0 nv (by omega) one a am ap
        exact ⟨m, by omega, wk⟩
      · obtain ⟨m, hm, wk⟩ := full v vm i0 nv (by omega) one a am ap
        exact ⟨m, by omega, wk⟩
    · -- two in-layer heads: step to the top one, which has a single in-layer head
      obtain ⟨v', vm', nv', le⟩ := F.descend i0t vm nv (card_pos.mp (by omega))
      try dsimp only at vm' le
      have c1' := chain (r - 4 - i0) v' vm' (i0+1) nv' (by omega)
      have h1' := hin1 v' vm' (i0+1) nv' (by omega)
      have far2 := full v' vm' (i0+1) nv' (by omega) (by omega)
      -- the vertices of `L (k-1) \ {p}` missed by `v`: at most one
      have c2 := nxt v vm
      have Ssm : ((L (k-1)).erase p \ (outN D V v ∩ L (k-1))).card ≤ 1 := by
        rw [card_sdiff_of_subset (miss v i0 nv (by omega)), card_erase_of_mem pm, hA]
        omega
      obtain ⟨p₂, hp₂⟩ := Finset.card_le_one_iff_subset_singleton.mp Ssm
      refine ⟨p₂, fun a am ap => ⟨?_, fun ap2 => ?_⟩⟩
      · obtain ⟨m, hm, wk⟩ := far2 a am ap
        exact ⟨m, by omega, wk⟩
      · have ao : a ∈ outN D V v := by
          by_contra hno
          have : a ∈ (L (k-1)).erase p \ (outN D V v ∩ L (k-1)) :=
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨ap, am⟩, fun h' => hno (mem_inter.mp h').1⟩
          exact ap2 (mem_singleton.mp (hp₂ this))
        obtain ⟨m, hm, wk⟩ := nv.next ao
        exact ⟨m, by omega, wk⟩
  · try dsimp only at vm cv
    have := F.in_le i0t vm
    try dsimp only at this
    have h1 := hin1 v vm (i0+1) nv (by omega)
    omega


/-! ## Diag4, part 3: the core with a tail in `L (k-1)` (claude, 29 Nov) -/

/-- **Core, tailed version.** `|A| = r - 1`, `4 ≤ r ≤ q`, `|B| ≤ r + 1`, every `a ∈ A` with
`≥ r` heads in `A ∪ B`, every `b ∈ B \ Z` with `≥ 2` heads in `A ∪ B`, and no arc from `A` into
`Z`: `False`. -/
theorem core_tail {D : CH.Digraph} {q r : ℕ} {A B Z : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r4 : 4 ≤ r) (rq : r ≤ q)
    (hA : A.card = r - 1) (hB : B.card ≤ r + 1)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (ZB : Z ⊆ B) (degB : ∀ b ∈ B, b ∉ Z → 2 ≤ (outN D (A ∪ B) b).card)
    (c1 : ∀ z ∈ Z, ∀ a ∈ A, ¬ D a z = true) : False := by
  classical
  rcases Z.eq_empty_or_nonempty with hZ | ⟨z0, z0Z⟩
  · subst hZ
    exact lcv2g (r := r - 1) (d := r) disj free (by omega) (by omega) (by omega)
      (Or.inr (by omega)) hA (by omega) degA (fun b bm => degB b bm (notMem_empty b))
  have BW : B ⊆ A ∪ B := subset_union_right
  let P : Finset ℕ → Prop := fun K => Z ⊆ K ∧ ∀ w ∈ K, w ∉ Z → outN D (A ∪ B) w ⊆ K
  have hne : ((B.powerset).filter P).Nonempty :=
    ⟨Z, mem_filter.mpr ⟨mem_powerset.mpr ZB, subset_rfl, fun w wm wZ => absurd wm wZ⟩⟩
  obtain ⟨K, Km, Kmax⟩ := exists_max_image ((B.powerset).filter P) Finset.card hne
  obtain ⟨KB', ZK, Kcl⟩ := mem_filter.mp Km
  have KB : K ⊆ B := mem_powerset.mp KB'
  have out : ∀ b ∈ B, b ∉ K → ∃ y ∈ outN D (A ∪ B) b, y ∉ K := by
    intro b bB bK
    by_contra h
    push Not at h
    have PK : P (insert b K) := ⟨ZK.trans (subset_insert _ _), fun w wm wZ => by
      rcases mem_insert.mp wm with rfl | h'
      · exact fun y ym => mem_insert_of_mem (h y ym)
      · exact (Kcl w h' wZ).trans (subset_insert _ _)⟩
    have := Kmax (insert b K) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset bB KB), PK⟩)
    rw [card_insert_of_notMem bK] at this
    omega
  set B' := B \ K with hB'
  have B'B : B' ⊆ B := sdiff_subset
  have hBc : B'.card + K.card = B.card := card_sdiff_add_card_eq_card KB
  have disj' : Disjoint A B' := disjoint_of_subset_right B'B disj
  have W'sub : A ∪ B' ⊆ A ∪ B := union_subset_union subset_rfl B'B
  have K1 : 1 ≤ K.card := card_pos.mpr ⟨z0, ZK z0Z⟩
  by_cases cyc : ∃ c g, 1 ≤ g ∧ Walk D (A ∪ B') c c g
  · refine local_cyc (α := r - 1) (ρ := r) (m := K.card) disj' (free.mono_set W'sub) hA
      (by omega) (by omega) K1 (by omega) (fun a => (outN D (A ∪ B) a ∩ K).card) ?_ ?_ cyc
    · have hs := sum_arcs_le (D := D) (W := A ∪ B) (A := A) (Z := K)
        (fun x => if x = z0 then 0 else r - 1) (KB.trans BW) (by
          intro x xm
          by_cases hx : x = z0
          · rw [if_pos hx, hx]
            refine le_of_eq (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_))
            intro a aA; exact c1 z0 z0Z a aA
          · rw [if_neg hx, ← hA]; exact card_filter_le _ _)
      rw [← add_sum_erase K _ (ZK z0Z), if_pos rfl,
        sum_congr rfl (fun x xm => if_neg (mem_erase.mp xm).1), sum_const, smul_eq_mul,
        card_erase_of_mem (ZK z0Z)] at hs
      have e : K.card * (r - 1) = (K.card - 1) * (r - 1) + (r - 1) := by
        obtain ⟨c, hc⟩ : ∃ c, K.card = c + 1 := ⟨K.card - 1, by omega⟩
        rw [hc, Nat.add_sub_cancel, Nat.succ_mul]
      omega
    · intro a aA
      have sp : outN D (A ∪ B) a ⊆ outN D (A ∪ B') a ∪ (outN D (A ∪ B) a ∩ K) := by
        intro y ym
        obtain ⟨yW, ay⟩ := mem_outN.mp ym
        by_cases yK : y ∈ K
        · exact mem_union_right _ (mem_inter.mpr ⟨ym, yK⟩)
        · refine mem_union_left _ (mem_outN.mpr ⟨?_, ay⟩)
          rcases mem_union.mp yW with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yK⟩)
      have := (card_le_card sp).trans (card_union_le _ _)
      have := degA a aA
      omega
  · have fr : QFree D (A ∪ B') (A ∪ B').card := fun a ℓ h1 _ w => cyc ⟨a, ℓ, h1, w⟩
    have hA0 : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, vm, hv⟩ := exists_sink fr (hA0.mono subset_union_left) le_rfl
    have inK : ∀ y ∈ outN D (A ∪ B) v, y ∈ K := by
      intro y ym
      obtain ⟨yW, vy⟩ := mem_outN.mp ym
      by_contra yK
      refine hv y ?_ vy
      rcases mem_union.mp yW with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yK⟩)
    rcases mem_union.mp vm with vA | vB'
    · -- all heads of `v` in `K \ Z`: then `Z = {z0}`, `K = B`
      have sub1 : outN D (A ∪ B) v ⊆ K \ Z := fun y ym =>
        mem_sdiff.mpr ⟨inK y ym, fun yZ => c1 y yZ v vA (mem_outN.mp ym).2⟩
      have c2 := card_le_card sub1
      rw [card_sdiff_of_subset ZK] at c2
      have dv := degA v vA
      have Kc := card_le_card KB
      have Zc : Z.card ≤ 1 := by omega
      have KeqB : K = B := eq_of_subset_of_card_le KB (by have := card_pos.mpr ⟨z0, z0Z⟩; omega)
      have Zeq : Z = {z0} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨z0Z, fun x xZ => ?_⟩
        by_contra h
        have : ({x, z0} : Finset ℕ) ⊆ Z := by
          intro w wm
          rcases mem_insert.mp wm with rfl | h'
          · exact xZ
          · rw [mem_singleton.mp h']; exact z0Z
        have := card_le_card this
        rw [card_pair h] at this
        omega
      have z0B := ZB z0Z
      have Bq : (B.erase z0).card ≤ q := by rw [card_erase_of_mem z0B]; omega
      have Bne : (B.erase z0).Nonempty := by
        rw [← card_pos, card_erase_of_mem z0B]; have := card_le_card sub1; omega
      obtain ⟨w, wm, hw⟩ := exists_sink (free.mono_set ((erase_subset _ _).trans BW)) Bne Bq
      obtain ⟨wz, wB⟩ := mem_erase.mp wm
      have wZ : w ∉ Z := by rw [Zeq]; simpa using wz
      have hcl := Kcl w (KeqB ▸ wB) wZ
      rw [KeqB] at hcl
      have : outN D (A ∪ B) w ⊆ {z0} := by
        intro y ym
        have yB := hcl ym
        by_contra h
        exact hw y (mem_erase.mpr ⟨by simpa using h, yB⟩) (mem_outN.mp ym).2
      have := card_le_card this
      have := degB w wB wZ
      simp at *; omega
    · obtain ⟨vB, vK⟩ := mem_sdiff.mp vB'
      obtain ⟨y, ym, yK⟩ := out v vB vK
      exact yK (inK y ym)

/-! ## Diag4, part 4: reach facts in a tailed flat prefix (claude, 29 Nov) -/

namespace DiagH
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **Full propagation.** If every non-tail of `L l` is reached within `d`, every vertex of
`L (l+1)` is reached within `d + 1` (the top non-tail of `L l` points to all of `L (l+1)`). -/
theorem fullprop (H : DiagH D V L q r k u) {y d l : ℕ} (l1 : 1 ≤ l) (lk : l + 1 < k)
    (full : ∀ x ∈ L l, NT D V L l x → Near D V y d x) :
    ∀ x ∈ L (l+1), Near D V y (d+1) x := by
  classical
  have TFall := H.tail_facts
  have r3 := H.r3
  set M := (L l).filter (fun v => NT D V L l v) with hM
  have MV : M ⊆ V := (filter_subset _ _).trans (H.sub l)
  have Mne : M.Nonempty := by
    by_cases tl : ∃ s ∈ L l, ¬ NT D V L l s
    · obtain ⟨s, sm, ns⟩ := tl
      obtain ⟨-, -, -, un, -⟩ := TFall l l1 (by omega) s sm ns
      have : ((L l).erase s).Nonempty := by
        rw [← card_pos, card_erase_of_mem sm, H.size l l1 (by omega)]; omega
      obtain ⟨v, vm⟩ := this
      exact ⟨v, mem_filter.mpr ⟨(mem_erase.mp vm).2, un v (mem_erase.mp vm).2
        (mem_erase.mp vm).1⟩⟩
    · push Not at tl
      obtain ⟨v, vm⟩ := card_pos.mp
        (by rw [H.size l l1 (by omega)]; omega : 0 < (L l).card)
      exact ⟨v, mem_filter.mpr ⟨vm, tl v vm⟩⟩
  obtain ⟨h, hh⟩ := exists_rank M (H.free.mono_set MV)
    ((card_le_card (filter_subset _ _)).trans ((H.size l l1 (by omega)).le.trans H.rq))
  obtain ⟨x0, x0m, s0⟩ := top_sink hh Mne
  obtain ⟨x0L, x0N⟩ := mem_filter.mp x0m
  have zero : ∀ w ∈ L l, ¬ D x0 w = true := by
    intro w wm arc
    by_cases wN : NT D V L l w
    · exact s0 w (mem_filter.mpr ⟨wm, wN⟩) arc
    · obtain ⟨-, -, -, -, noin, -⟩ := TFall l l1 (by omega) w wm wN
      exact noin x0 x0L (by rintro rfl; exact wN x0N) arc
  have all := all_next (X := L l) (X' := L (l+1)) x0N (H.quota l l1 (by omega) x0 x0L)
    (H.size (l+1) (by omega) (by omega)).le zero
  intro x xm
  exact (full x0 x0L x0N).next (mem_outN.mpr ⟨H.sub _ xm, all x xm⟩)

/-- Full propagation iterated up to `L (k-1)`. -/
theorem fullup (H : DiagH D V L q r k u) {y d l : ℕ} (l1 : 1 ≤ l)
    (full : ∀ x ∈ L l, NT D V L l x → Near D V y d x) :
    ∀ e, l + e + 1 ≤ k - 1 → ∀ x ∈ L (l + e + 1), Near D V y (d + e + 1) x := by
  intro e
  induction e with
  | zero => intro he; simpa using H.fullprop l1 (by omega) full
  | succ e ih =>
    intro he
    have g := ih (by omega)
    have := H.fullprop (l := l + e + 1) (d := d + e + 1) (y := y) (by omega) (by omega)
      (fun x xm _ => g x xm)
    rw [show l + (e + 1) + 1 = l + e + 1 + 1 by omega,
      show d + (e + 1) + 1 = d + e + 1 + 1 by omega]
    exact this

/-- **Reach past a tail.** A non-tail `y ∈ L j`, with a tailed layer in `(j, k-1]`, reaches
every non-tail of `L (k-1)` within `k - 1 - j`. -/
theorem reach_tail (H : DiagH D V L q r k u) {y j : ℕ} (j1 : 1 ≤ j) (ym : y ∈ L j)
    (yN : NT D V L j y)
    (tl : ∃ i, j < i ∧ i ≤ k - 1 ∧ ∃ s ∈ L i, ¬ NT D V L i s) :
    ∀ x ∈ L (k-1), NT D V L (k-1) x → Near D V y (k - 1 - j) x := by
  classical
  have TFall := H.tail_facts
  have r3 := H.r3
  have ex := tl
  obtain ⟨ji1, i1k, s1, s1m, ns1⟩ := Nat.find_spec ex
  have below : ∀ l, j < l → l < Nat.find ex → ∀ v ∈ L l, NT D V L l v := by
    intro l jl li v vm
    by_contra hv
    exact Nat.find_min ex li ⟨jl, by omega, v, vm, hv⟩
  generalize hi1 : Nat.find ex = i1 at ji1 i1k s1m ns1 below
  obtain ⟨-, -, fan1, -, -, -⟩ := TFall i1 (by omega) (by omega) s1 s1m ns1
  -- a walk from `y` to `L (i1 - 1)` of length `i1 - 1 - j`
  have walk : ∃ v ∈ L (i1 - 1), Walk D V y v (i1 - 1 - j) := by
    by_cases e : i1 - 1 = j
    · exact ⟨y, e ▸ ym, by rw [show i1 - 1 - j = 0 by omega]; exact .refl y⟩
    · have hy : ∃ y1 ∈ outN D V y, y1 ∈ L (j+1) := by
        by_contra h
        push Not at h
        have sub : outN D V y ⊆ (L j).erase y := by
          intro z zm
          rcases mem_union.mp (yN zm) with h1 | h1
          · refine mem_erase.mpr ⟨?_, h1⟩
            rintro rfl
            exact H.free z 1 le_rfl (by have := H.rq; omega)
              (.step (mem_outN.mp zm).1 (mem_outN.mp zm).2 (.refl z))
          · exact absurd h1 (h z zm)
        have := card_le_card sub
        rw [card_erase_of_mem ym, H.size j j1 (by omega)] at this
        have := H.quota j j1 (by omega) y ym
        omega
      obtain ⟨y1, y1o, y1m⟩ := hy
      obtain ⟨v, vm, wk⟩ := H.fwd (j := j + 1) (by omega) (i1 - 1 - (j+1)) (by omega)
        (fun l a b => below l (by omega) (by omega)) y1 y1m
      rw [show j + 1 + (i1 - 1 - (j + 1)) = i1 - 1 by omega] at vm
      refine ⟨v, vm, ?_⟩
      rw [show i1 - 1 - j = (i1 - 1 - (j+1)) + 1 by omega]
      exact .step (mem_outN.mp y1o).1 (mem_outN.mp y1o).2 wk
  obtain ⟨v, vm, wk⟩ := walk
  have atI : ∀ x ∈ L i1, NT D V L i1 x → Near D V y (i1 - j) x := by
    intro x xm xN
    have vx := fan1 v vm x xm (by rintro rfl; exact ns1 xN)
    exact ⟨i1 - 1 - j + 1, by omega, wk.snoc (H.sub _ xm) vx⟩
  by_cases e : i1 = k - 1
  · subst e; exact atI
  · intro x xm _
    have := H.fullup (by omega) atI (k - 1 - i1 - 1) (by omega)
    rw [show i1 + (k - 1 - i1 - 1) + 1 = k - 1 by omega] at this
    exact (this x xm).mono (by omega)

/-- **Reach from a tail.** A tail `y ∈ L j` (`j + 1 ≤ k - 1`) reaches all of `L (k-1)` within
`k + 1 - j`. -/
theorem reach_from_tail (H : DiagH D V L q r k u) {y j : ℕ} (j1 : 1 ≤ j) (jk : j + 1 ≤ k - 1)
    (ym : y ∈ L j) (yT : ¬ NT D V L j y) :
    2 ≤ j ∧ ∀ x ∈ L (k-1), Near D V y (k + 1 - j) x := by
  obtain ⟨j2, -, fan, -, -, w, wm, yw⟩ := H.tail_facts j j1 (by omega) y ym yT
  have atJ : ∀ x ∈ L j, NT D V L j x → Near D V y 2 x := by
    intro x xm xN
    exact ⟨2, le_rfl, .step (H.sub _ wm) yw (.step (H.sub _ xm)
      (fan w wm x xm (by rintro rfl; exact yT xN)) (.refl x))⟩
  refine ⟨j2, fun x xm => ?_⟩
  have := H.fullup j1 atJ (k - 1 - j - 1) (by omega)
  rw [show j + (k - 1 - j - 1) + 1 = k - 1 by omega] at this
  exact (this x xm).mono (by omega)

end DiagH

/-! ## Diag4, part 5: Law U at a wide top with deep heads (claude, 29 Nov) -/

/-- **Law U at a wide top.** Flat `L 1 … L (k-1)` (width `r`, out-degree `≥ r`, heads of `L i`
in `L 0 … L (i+1)`; no forward-closed hypothesis), BFS depth walks from `u`, `4 ≤ r ≤ q`,
`2 ≤ k`, `k + 1 ≤ r`, `|L k| ≤ r + 1`, `L (k-1)` and `L k` disjoint, BFS predecessors on `L k`.
Deep heads (into `L 0 … L (k-2)`) are allowed. Then some `z ∈ L k` has at most one head
outside `L (k+1)`. -/
theorem lawU_wide_top {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ r + 1)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    ∃ z ∈ L k, (outN D V z \ L (k+1)).card ≤ 1 := by
  classical
  have H : DiagH D V L q r k u := ⟨free, sub, by omega, rq, kr, depth, size, quota, step⟩
  by_contra hno
  push Not at hno
  set Z := (L k).filter (fun z => ∃ y ∈ outN D V z, ∃ j, j + 2 ≤ k ∧ y ∈ L j) with hZ
  have ZB : Z ⊆ L k := filter_subset _ _
  have nf : ∀ z ∈ L k, z ∉ Z → ∀ y ∈ outN D V z, y ∉ L (k+1) → y ∈ L (k-1) ∪ L k := by
    intro z zm zZ y ym yn
    obtain ⟨j, jle, yj⟩ := step k (by omega) le_rfl z zm y ym
    rcases (show j + 2 ≤ k ∨ j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h | h | h | h
    · exact absurd (mem_filter.mpr ⟨zm, y, ym, j, h, yj⟩) zZ
    · exact mem_union_left _ (h ▸ yj)
    · exact mem_union_right _ (h ▸ yj)
    · exact absurd (h ▸ yj) yn
  -- a deep head is a non-tail of some `L j`, `j ≥ 1`, far from the predecessor
  have deepinfo : ∀ z ∈ Z, ∃ y j p, y ∈ outN D V z ∧ 1 ≤ j ∧ j + 2 ≤ k ∧ y ∈ L j ∧
      NT D V L j y ∧ p ∈ L (k-1) ∧ D p z = true ∧ ¬ ∃ n, n + 2 ≤ q ∧ Walk D V y p n := by
    intro z zm
    obtain ⟨zk, y, ym, j, jk, yj⟩ := mem_filter.mp zm
    obtain ⟨p, pm, pz⟩ := pred z zk
    have far := deep_rigid free (sub k zk) (mem_outN.mp ym).1 pz (mem_outN.mp ym).2
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exfalso
      have e := walk_zero (depth 0 (by omega) y yj)
      exact far ⟨k-1, by omega, e ▸ depth (k-1) (by omega) p pm⟩
    by_cases yN : NT D V L j y
    · exact ⟨y, j, p, ym, jpos, jk, yj, yN, pm, pz, far⟩
    · exfalso
      obtain ⟨j2, hr⟩ := H.reach_from_tail jpos (by omega) yj yN
      obtain ⟨n, hn, w⟩ := hr p pm
      exact far ⟨n, by omega, w⟩
  have Wsub : L (k-1) ∪ L k ⊆ V := union_subset (sub _) (sub k)
  by_cases tk : ∃ s ∈ L (k-1), ¬ NT D V L (k-1) s
  · -- a tail `s ∈ L (k-1)`: `A = L (k-1) \ {s}`, `core_tail`
    obtain ⟨s, sA, ns⟩ := tk
    obtain ⟨-, -, fan, uniq, noIntoS, w, wm, sw⟩ :=
      H.tail_facts (k-1) (by omega) (by omega) s sA ns
    have noZs : ∀ z ∈ L k, ¬ D z s = true := by
      intro z zm zs
      obtain ⟨p, pm, pz⟩ := pred z zm
      by_cases ps : p = s
      · subst ps
        exact free z (1+1) (by omega) (by omega)
          (.step (sub _ pm) zs (.step (sub k zm) pz (.refl z)))
      · have wp := fan w wm p pm ps
        exact free z (1+1+1+1) (by omega) (by omega)
          (.step (sub _ sA) zs (.step (sub _ wm) sw (.step (sub _ pm) wp
            (.step (sub k zm) pz (.refl z)))))
    have hA := size (k-1) (by omega) (by omega)
    have A'card : ((L (k-1)).erase s).card = r - 1 := by rw [card_erase_of_mem sA, hA]
    have keepA' : ∀ a ∈ (L (k-1)).erase s, outN D V a ⊆ (L (k-1)).erase s ∪ L k := by
      intro a am y ym
      obtain ⟨as, aA⟩ := mem_erase.mp am
      have nt : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := uniq a aA as
      rcases mem_union.mp (nt ym) with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noIntoS a aA as (mem_outN.mp ym).2
      · rw [show k - 1 + 1 = k by omega] at h1; exact mem_union_right _ h1
    have disj' : Disjoint ((L (k-1)).erase s) (L k) :=
      disjoint_of_subset_left (erase_subset _ _) disj
    have Wsub' : (L (k-1)).erase s ∪ L k ⊆ V :=
      union_subset ((erase_subset _ _).trans (sub _)) (sub k)
    refine core_tail (Z := Z) disj' (free.mono_set Wsub') r4 rq A'card wide ?_ ZB ?_ ?_
    · intro a am
      have s1 : outN D V a ⊆ outN D ((L (k-1)).erase s ∪ L k) a :=
        fun y ym => mem_outN.mpr ⟨keepA' a am ym, (mem_outN.mp ym).2⟩
      exact (quota (k-1) (by omega) (by omega) a (mem_erase.mp am).2).trans (card_le_card s1)
    · intro z zm zZ
      refine (show 2 ≤ (outN D V z \ L (k+1)).card from hno z zm).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yo, yn⟩ := mem_sdiff.mp ym
      refine mem_outN.mpr ⟨?_, (mem_outN.mp yo).2⟩
      rcases mem_union.mp (nf z zm zZ y yo yn) with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noZs z zm (mem_outN.mp yo).2
      · exact mem_union_right _ h1
    · intro z zm a am az
      obtain ⟨y, j, p, ym, j1, jk, yj, yN, pm, pz, far⟩ := deepinfo z zm
      obtain ⟨as, aA⟩ := mem_erase.mp am
      have ra := H.reach_tail j1 yj yN ⟨k-1, by omega, le_rfl, s, sA, ns⟩ a aA (uniq a aA as)
      obtain ⟨n, hn, wk⟩ := ra
      exact deep_rigid free (sub k (ZB zm)) (mem_outN.mp ym).1 az (mem_outN.mp ym).2
        ⟨n, by omega, wk⟩
  · -- no tail in `L (k-1)`: `core_wide`
    push Not at tk
    have keepTop : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
      intro a am
      have : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := tk a am
      rwa [show k - 1 + 1 = k by omega] at this
    have pk : ∀ z, ∃ pp : ℕ × ℕ, z ∈ Z →
        (∀ a ∈ L (k-1), a ≠ pp.1 → ¬ D a z = true) ∧
        (∀ a ∈ L (k-1), a ≠ pp.1 → a ≠ pp.2 → ∀ t ∈ L k, D t z = true → ¬ D a t = true) ∧
        (∀ a ∈ L (k-1), a ≠ pp.1 → a ≠ pp.2 → ¬ D a pp.1 = true) := by
      intro z
      by_cases zm : z ∈ Z
      swap
      · exact ⟨(0, 0), fun h => absurd h zm⟩
      obtain ⟨y, j, p, ym, j1, jk, yj, yN, pm, pz, far⟩ := deepinfo z zm
      have zV := sub k (ZB zm)
      have yV := (mem_outN.mp ym).1
      have zy := (mem_outN.mp ym).2
      by_cases ht : ∃ i, j < i ∧ i ≤ k - 1 ∧ ∃ s ∈ L i, ¬ NT D V L i s
      · exfalso
        obtain ⟨n, hn, wk⟩ := H.reach_tail j1 yj yN ht p pm (tk p pm)
        exact far ⟨n, by omega, wk⟩
      push Not at ht
      let M : ℕ → Finset ℕ := fun l => (L l).filter (fun v => NT D V L l v)
      have MV : ∀ l, M l ⊆ V := fun l => (filter_subset _ _).trans (sub l)
      have Mtop : M (k-1) = L (k-1) := filter_true_of_mem tk
      obtain ⟨p₂, reach⟩ := rigid_reach3 M free MV (by omega) rq jk (by omega)
        (fun i _ b => (card_le_card (filter_subset _ _)).trans (size i (by omega) (by omega)).le)
        (by rw [Mtop]; exact size (k-1) (by omega) (by omega))
        (fun i a b v vm => quota i (by omega) (by omega) v (mem_filter.mp vm).1)
        (by
          intro i ji ik v vm x xm
          obtain ⟨vL, vN⟩ := mem_filter.mp vm
          rcases mem_union.mp (vN xm) with h1 | h1
          · refine mem_union_left _ (mem_filter.mpr ⟨h1, ?_⟩)
            by_contra xN
            obtain ⟨-, -, -, -, noin, -⟩ := H.tail_facts i (by omega) (by omega) x h1 xN
            exact noin v vL (by rintro rfl; exact xN vN) (mem_outN.mp xm).2
          · exact mem_union_right _ (mem_filter.mpr ⟨h1, ht (i+1) (by omega) (by omega) x h1⟩))
        (mem_filter.mpr ⟨yj, yN⟩) (by rw [Mtop]; exact pm)
        (fun ⟨n, hn, wk⟩ => far ⟨n, by omega, wk⟩)
      refine ⟨(p, p₂), fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro a aA ap az
        obtain ⟨⟨n, hn, wk⟩, -⟩ := reach a (by rw [Mtop]; exact aA) ap
        exact deep_rigid free zV yV az zy ⟨n, by omega, wk⟩
      · intro a aA ap ap2 t tk' tz at'
        obtain ⟨-, h3⟩ := reach a (by rw [Mtop]; exact aA) ap
        obtain ⟨n, hn, wk⟩ := h3 ap2
        exact deep_rigid free zV yV tz zy ⟨n+1, by omega, wk.snoc (sub k tk') at'⟩
      · intro a aA ap ap2 ap'
        obtain ⟨-, h3⟩ := reach a (by rw [Mtop]; exact aA) ap
        obtain ⟨n, hn, wk⟩ := h3 ap2
        exact far ⟨n+1, by omega, wk.snoc (sub _ pm) ap'⟩
    choose pp hpp using pk
    refine core_wide (Z := Z) disj (free.mono_set Wsub) r4 rq (size (k-1) (by omega) (by omega))
      wide ?_ ZB ?_ (fun z => (pp z).1) (fun z => (pp z).2) (fun z zm => (hpp z zm).1)
      (fun z zm => (hpp z zm).2.1) (fun z zm => (hpp z zm).2.2)
    · intro a am
      have s1 : outN D V a ⊆ outN D (L (k-1) ∪ L k) a :=
        fun y ym => mem_outN.mpr ⟨keepTop a am ym, (mem_outN.mp ym).2⟩
      exact (quota (k-1) (by omega) (by omega) a am).trans (card_le_card s1)
    · intro z zm zZ
      refine (show 2 ≤ (outN D V z \ L (k+1)).card from hno z zm).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yo, yn⟩ := mem_sdiff.mp ym
      exact mem_outN.mpr ⟨nf z zm zZ y yo yn, (mem_outN.mp yo).2⟩

/-- **Law U payment at a wide top:** `r ≤ |L (k+1)| + 1`. -/
theorem lawU_wide_top_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ}
    (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ r + 1)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true) :
    r ≤ (L (k+1)).card + 1 := by
  classical
  obtain ⟨z, zm, hz⟩ := lawU_wide_top L free sub r4 rq k2 kr depth size wide disj
    (fun i a b => quota i a b.le) step pred
  have sp : outN D V z ⊆ (outN D V z \ L (k+1)) ∪ L (k+1) := by
    intro y ym
    by_cases h : y ∈ L (k+1)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ym, h⟩)
  have := (card_le_card sp).trans (card_union_le _ _)
  have := quota k (by omega) le_rfl z zm
  omega

/-! ## Diag5, part 1: windows on a cycle that is shortest only inside `B` (claude, 29 Nov) -/

section Win
variable {D : CH.Digraph} {W B : Finset ℕ} {F : ℕ → ℕ} {g q σ : ℕ}

/-- `F` is injective on `[0, g)`. -/
theorem Finj2 (arcF : ∀ n, F (n+1) ∈ B ∧ D (F n) (F (n+1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D B c c ℓ) {x y : ℕ} (e : F x = F y)
    (hx : x < g) (hy : y < g) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (F_inj arcF minw h (by omega))
  · exact h
  · exact absurd e.symm (F_inj arcF minw h (by omega))

/-- **Reach with slack.** The cycle `F` (arcs in `B ⊆ W`, period `g ≤ q + 1 + σ`) and `W` with no
closed walk of length `1..q`: a walk of length `ℓ ≥ 1` in `W` from `F i` to `F j` lands
`d ∈ [1, ℓ + σ]` steps further along the cycle. -/
theorem reach_slack (BW : B ⊆ W) (arcF : ∀ n, F (n+1) ∈ B ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + g) = F n) (free : QFree D W q) (hg : g ≤ q + 1 + σ)
    {i j ℓ : ℕ} (ig : i < g) (jg : j < g) (wk : Walk D W (F i) (F j) ℓ) (l1 : 1 ≤ ℓ) :
    ∃ d, 1 ≤ d ∧ d ≤ ℓ + σ ∧ F (i + d) = F j := by
  obtain ⟨j', ij', j'i, e⟩ : ∃ j', i < j' ∧ j' ≤ i + g ∧ F j' = F j := by
    by_cases h : i < j
    · exact ⟨j, h, by omega, rfl⟩
    · exact ⟨j + g, by omega, by omega, per j⟩
  have back := (F_walk arcF j' (i + g - j')).mono BW
  rw [show j' + (i + g - j') = i + g by omega, per i] at back
  have cl := back.append wk
  rw [← e] at cl
  refine ⟨j' - i, by omega, ?_, by rw [show i + (j' - i) = j' by omega, e]⟩
  by_contra h
  exact free _ _ (by omega) (by omega) cl

/-- **In-window.** If `v` reaches `F t0` by a walk of length `L`, every cycle vertex pointing to
`v` is `F (t0 + g - d)` for some `d ∈ [1, L + 1 + σ]`. -/
theorem in_win (BW : B ⊆ W) (arcF : ∀ n, F (n+1) ∈ B ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + g) = F n) (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D B c c ℓ)
    (free : QFree D W q) (hg : g ≤ q + 1 + σ) {v t0 L i : ℕ} (vW : v ∈ W) (t0g : t0 < g)
    (wv : Walk D W v (F t0) L) (hL : L + 1 + σ ≤ g) (ig : i < g) (arc : D (F i) v = true) :
    ∃ d, 1 ≤ d ∧ d ≤ L + 1 + σ ∧ F i = F (t0 + g - d) := by
  obtain ⟨d, d1, d2, e⟩ := reach_slack BW arcF per free hg ig t0g (.step vW arc wv) (by omega)
  refine ⟨d, d1, d2, ?_⟩
  by_cases h : i + d < g
  · have := Finj2 arcF minw e h t0g
    rw [show t0 + g - d = i + g by omega, per]
  · have e' : F (i + d - g) = F t0 := by
      have p := per (i + d - g); rw [show i + d - g + g = i + d by omega] at p
      rw [← p]; exact e
    have := Finj2 arcF minw e' (by omega) t0g
    rw [show t0 + g - d = i by omega]

/-- Card form of `in_win`. -/
theorem in_card (BW : B ⊆ W) (arcF : ∀ n, F (n+1) ∈ B ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + g) = F n) (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D B c c ℓ)
    (free : QFree D W q) (hg : g ≤ q + 1 + σ) {v t0 L : ℕ} (vW : v ∈ W) (t0g : t0 < g)
    (wv : Walk D W v (F t0) L) (hL : L + 1 + σ ≤ g) :
    (((range g).image F).filter (fun c => D c v = true)).card ≤ L + 1 + σ := by
  classical
  have sub : ((range g).image F).filter (fun c => D c v = true) ⊆
      (Icc 1 (L + 1 + σ)).image (fun d => F (t0 + g - d)) := by
    intro c cm
    obtain ⟨cm', arc⟩ := mem_filter.mp cm
    obtain ⟨i, im, rfl⟩ := mem_image.mp cm'
    obtain ⟨d, d1, d2, e⟩ := in_win BW arcF per minw free hg vW t0g wv hL (mem_range.mp im) arc
    exact mem_image.mpr ⟨d, mem_Icc.mpr ⟨d1, d2⟩, e.symm⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp

/-- **Out-window.** A vertex `v` entered from `F i` has its cycle heads among
`F (i + 1) … F (i + 2 + σ)`. -/
theorem out_card (BW : B ⊆ W) (arcF : ∀ n, F (n+1) ∈ B ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + g) = F n) (free : QFree D W q) (hg : g ≤ q + 1 + σ) {v i : ℕ}
    (vW : v ∈ W) (ig : i < g) (arc : D (F i) v = true) :
    (outN D W v ∩ (range g).image F).card ≤ 2 + σ := by
  classical
  have sub : outN D W v ∩ (range g).image F ⊆ (Icc 1 (2 + σ)).image (fun d => F (i + d)) := by
    intro w wm
    obtain ⟨wo, wC⟩ := mem_inter.mp wm
    obtain ⟨j, jm, rfl⟩ := mem_image.mp wC
    obtain ⟨wW, arc2⟩ := mem_outN.mp wo
    obtain ⟨d, d1, d2, e⟩ := reach_slack BW arcF per free hg ig (mem_range.mp jm)
      (.step vW arc (.step wW arc2 (.refl _))) (by omega)
    exact mem_image.mpr ⟨d, mem_Icc.mpr ⟨d1, by omega⟩, e⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp

/-- Cycle heads of a cycle vertex: among `F (i + 1) … F (i + 1 + σ)`. -/
theorem cyc_out (BW : B ⊆ W) (arcF : ∀ n, F (n+1) ∈ B ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + g) = F n) (free : QFree D W q) (hg : g ≤ q + 1 + σ) {i w : ℕ}
    (ig : i < g) (wo : w ∈ outN D W (F i)) (wC : w ∈ (range g).image F) :
    ∃ d, 1 ≤ d ∧ d ≤ 1 + σ ∧ F (i + d) = w := by
  obtain ⟨j, jm, rfl⟩ := mem_image.mp wC
  obtain ⟨wW, arc2⟩ := mem_outN.mp wo
  obtain ⟨d, d1, d2, e⟩ := reach_slack BW arcF per free hg ig (mem_range.mp jm)
    (.step wW arc2 (.refl _)) le_rfl
  exact ⟨d, d1, by omega, e⟩

end Win

/-- Split of an out-neighbourhood in `A ∪ B`. -/
theorem outN_split2 {D : CH.Digraph} {A B : Finset ℕ} (x : ℕ) :
    (outN D (A ∪ B) x).card ≤ (outN D (A ∪ B) x ∩ A).card + (outN D (A ∪ B) x ∩ B).card := by
  classical
  have sp : outN D (A ∪ B) x ⊆ (outN D (A ∪ B) x ∩ A) ∪ (outN D (A ∪ B) x ∩ B) := by
    intro w wm
    rcases mem_union.mp (mem_outN.mp wm).1 with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨wm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨wm, h⟩)
  exact (card_le_card sp).trans (card_union_le _ _)

/-- **Cycle case of LCV(0, 2).** `A ∪ B` (disjoint) q-free, `5 ≤ q`, `|A| = r ≤ q`,
`|B| = q + 2`, every `a ∈ A` with `≥ r` heads and every `b ∈ B` with `≥ 3` heads in `A ∪ B`, and
`G[B]` without a source: impossible.
Proof: a shortest cycle `C` of `G[B]` has length `q + 2` (then `C = B`) or `q + 1` (then
`B = C ∪ {b*}`). Each cycle vertex has few heads on `B`, so many in `A`; each vertex of `A`
receives at most a window's worth of arcs from `C`; few vertices of `A` (a sink argument)
receive arcs from `C` at all. Double count the arcs from `C` to `A`. -/
theorem lcv3_cyc {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (q5 : 5 ≤ q) (rq : r ≤ q) (hA : A.card = r)
    (hB : B.card = q + 2)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, 3 ≤ (outN D (A ∪ B) b).card)
    (nosrc : ∀ b ∈ B, ∃ b' ∈ B, D b' b = true) : False := by
  classical
  have AW : A ⊆ A ∪ B := subset_union_left
  have BW : B ⊆ A ∪ B := subset_union_right
  have noloop : ∀ x ∈ A ∪ B, ¬ D x x = true := fun x xm h =>
    free x 1 le_rfl (by omega) (.step xm h (.refl x))
  have no2 : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, D x y = true → ¬ D y x = true := fun x xm y ym h1 h2 =>
    free x 2 (by omega) (by omega) (.step ym h1 (.step xm h2 (.refl x)))
  have Ahd : ∀ x ∈ A, (outN D (A ∪ B) x ∩ A).card + 1 ≤ r := by
    intro x xA
    have s : outN D (A ∪ B) x ∩ A ⊆ A.erase x := by
      intro w wm
      refine mem_erase.mpr ⟨?_, (mem_inter.mp wm).2⟩
      rintro rfl
      exact noloop _ (AW xA) (mem_outN.mp (mem_inter.mp wm).1).2
    have := card_le_card s
    rw [card_erase_of_mem xA] at this
    have := card_pos.mpr ⟨x, xA⟩
    omega
  -- a closed walk in `B`, and a shortest one
  have notfree : ¬ QFree D B B.card := by
    intro fB
    obtain ⟨h, hh⟩ := exists_rank B fB le_rfl
    obtain ⟨z, zm, zmin⟩ := exists_min_image B h (card_pos.mp (by omega))
    obtain ⟨b, bB, arc⟩ := nosrc z zm
    have := hh b bB z zm arc; have := zmin b bB; omega
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk D B c c g := by
    by_contra h
    push Not at h
    exact notfree (fun a ℓ h1 _ w => h ℓ a h1 w)
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk D B c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk D B c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) (wc.mono BW)
  obtain ⟨F, -, per, arcF⟩ := periodic_of_closed (by omega) wc
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D B c c ℓ := fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  have memFB : ∀ n, F n ∈ B := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  set C := (range g).image F with hC
  have Ccard : C.card = g := cycle_card arcF minw per (by omega)
  have CB : C ⊆ B := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memFB n
  have gB : g ≤ q + 2 := by have := card_le_card CB; omega
  have Finj : Set.InjOn F (range g : Set ℕ) := fun x hx y hy e =>
    Finj2 arcF minw e (mem_range.mp hx) (mem_range.mp hy)
  have sumC : ∀ f : ℕ → ℕ, ∑ c ∈ C, f c = ∑ i ∈ range g, f (F i) := fun f =>
    sum_image (fun x hx y hy e => Finj hx hy e)
  -- in-neighbourhoods from the cycle
  set I : ℕ → Finset ℕ := fun x => C.filter (fun c => D c x = true) with hI
  have dc : ∑ i ∈ range g, (outN D (A ∪ B) (F i) ∩ A).card ≤ ∑ x ∈ A, (I x).card := by
    rw [← sumC (fun c => (outN D (A ∪ B) c ∩ A).card)]
    exact sum_arcs_le (fun x => (I x).card) AW (fun z _ => le_rfl)
  set X := A.filter (fun x => (I x).card ≠ 0) with hX
  have XA : X ⊆ A := filter_subset _ _
  have sumX : ∑ x ∈ A, (I x).card = ∑ x ∈ X, (I x).card := (sum_filter_ne_zero _).symm
  have Xin : ∀ x ∈ X, ∃ i, i < g ∧ D (F i) x = true := by
    intro x xm
    obtain ⟨c, cm⟩ := card_pos.mp (Nat.pos_of_ne_zero (mem_filter.mp xm).2)
    obtain ⟨cC, arc⟩ := mem_filter.mp cm
    obtain ⟨i, im, rfl⟩ := mem_image.mp cC
    exact ⟨i, mem_range.mp im, arc⟩
  -- the sink of `G[X]`: its heads outside `X ∪ B` number at most `r - |X|`
  have sinkX : X.Nonempty → ∃ s ∈ X, (outN D (A ∪ B) s ∩ A).card + X.card ≤ r := by
    intro ne
    obtain ⟨s, sm, hs⟩ := exists_sink (free.mono_set (XA.trans AW)) ne
      ((card_le_card XA).trans (by omega))
    refine ⟨s, sm, ?_⟩
    have sub : outN D (A ∪ B) s ∩ A ⊆ A \ X := by
      intro w wm
      exact mem_sdiff.mpr ⟨(mem_inter.mp wm).2, fun wX => hs w wX (mem_outN.mp (mem_inter.mp wm).1).2⟩
    have := card_le_card sub
    rw [card_sdiff_of_subset XA] at this
    have := card_le_card XA
    omega
  rcases (show g = q + 2 ∨ g = q + 1 by omega) with hg | hg
  · ----- case (a): `C = B`, a Hamiltonian cycle of `G[B]`, slack `σ = 1`
    have CeqB : C = B := eq_of_subset_of_card_le CB (by omega)
    have hg' : g ≤ q + 1 + 1 := by omega
    have freeW := free
    -- chords `F i → F (i+2)` pairwise overlap
    set P := (range g).filter (fun i => D (F i) (F (i + 2)) = true) with hP
    have chord : ∀ i ∈ P, ∀ j ∈ P, i + 2 ≤ j → i + g < j + 2 := by
      intro i im j jm h1
      by_contra h2
      obtain ⟨-, a1⟩ := mem_filter.mp im
      obtain ⟨jr, a2⟩ := mem_filter.mp jm
      have jg := mem_range.mp jr
      have w1 : Walk D B (F i) (F (i + 2)) 1 := .step (memFB _) a1 (.refl _)
      have w2 := F_walk arcF (i + 2) (j - (i + 2))
      rw [show i + 2 + (j - (i + 2)) = j by omega] at w2
      have w3 : Walk D B (F j) (F (j + 2)) 1 := .step (memFB _) a2 (.refl _)
      have w4 := F_walk arcF (j + 2) (i + g - (j + 2))
      rw [show j + 2 + (i + g - (j + 2)) = i + g by omega, per] at w4
      have cl := ((w1.append w2).append w3).append w4
      exact free _ _ (by omega) (by omega) (cl.mono BW)
    have Pc : P.card ≤ 2 := by
      by_contra h
      push Not at h
      obtain ⟨a, am, b, bm, c', cm, hab, hac, hbc⟩ := two_lt_card.mp h
      have ag := mem_range.mp (mem_filter.mp am).1
      have bg := mem_range.mp (mem_filter.mp bm).1
      have cg := mem_range.mp (mem_filter.mp cm).1
      have h1 := chord a am b bm; have h2 := chord b bm a am
      have h3 := chord a am c' cm; have h4 := chord c' cm a am
      have h5 := chord b bm c' cm; have h6 := chord c' cm b bm
      omega
    -- each cycle vertex has `≥ 2 - [i ∈ P]` heads in `A`
    have lowC : ∀ i ∈ range g, 2 ≤ (outN D (A ∪ B) (F i) ∩ A).card +
        (if D (F i) (F (i + 2)) = true then 1 else 0) := by
      intro i im
      have ig := mem_range.mp im
      have hBc : (outN D (A ∪ B) (F i) ∩ B).card ≤
          1 + (if D (F i) (F (i + 2)) = true then 1 else 0) := by
        have pos : ∀ w ∈ outN D (A ∪ B) (F i) ∩ B, w = F (i + 1) ∨ w = F (i + 2) := by
          intro w wm
          obtain ⟨wo, wB⟩ := mem_inter.mp wm
          obtain ⟨d, d1, d2, e⟩ := cyc_out (σ := 1) BW arcF per freeW hg' ig wo
            (show w ∈ C by rw [CeqB]; exact wB)
          rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
          · exact Or.inl e.symm
          · exact Or.inr e.symm
        split_ifs with hch
        · have sub : outN D (A ∪ B) (F i) ∩ B ⊆ {F (i + 1), F (i + 2)} := by
            intro w wm
            rcases pos w wm with h | h
            · rw [h]; exact mem_insert_self _ _
            · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
          exact (card_le_card sub).trans card_le_two
        · have sub : outN D (A ∪ B) (F i) ∩ B ⊆ {F (i + 1)} := by
            intro w wm
            rcases pos w wm with h | h
            · rw [h]; exact mem_singleton_self _
            · exact absurd (h ▸ (mem_outN.mp (mem_inter.mp wm).1).2) hch
          exact (card_le_card sub).trans (card_singleton _).le
      have := outN_split2 (A := A) (B := B) (D := D) (F i)
      have := degB (F i) (memFB i)
      omega
    have low : 2 * g ≤ ∑ i ∈ range g, (outN D (A ∪ B) (F i) ∩ A).card + P.card := by
      have := sum_le_sum lowC
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at this
      rw [hP, card_filter]
      omega
    have hi : ∀ x ∈ X, (I x).card ≤ 3 := by
      intro x xm
      have xA := XA xm
      have := outN_split2 (A := A) (B := B) (D := D) x
      have := degA x xA
      have := Ahd x xA
      obtain ⟨w, wm⟩ := card_pos.mp (show 0 < (outN D (A ∪ B) x ∩ B).card by omega)
      obtain ⟨wo, wB⟩ := mem_inter.mp wm
      obtain ⟨t0, t0m, rfl⟩ := mem_image.mp (CeqB ▸ wB : w ∈ C)
      exact in_card (σ := 1) (L := 1) BW arcF per minw freeW hg' (AW xA) (mem_range.mp t0m)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)) (by omega)
    have Xc : X.card ≤ 3 := by
      rcases X.eq_empty_or_nonempty with he | ne
      · rw [he]; simp
      obtain ⟨s, sm, hs⟩ := sinkX ne
      obtain ⟨i, ig, arc⟩ := Xin s sm
      have h1 := out_card (σ := 1) BW arcF per freeW hg' (AW (XA sm)) ig arc
      rw [← hC, CeqB] at h1
      have := outN_split2 (A := A) (B := B) (D := D) s
      have := degA s (XA sm)
      omega
    have sX : ∑ x ∈ X, (I x).card ≤ 9 := by
      have := sum_le_card_nsmul X (fun x => (I x).card) 3 hi
      rw [smul_eq_mul] at this
      omega
    omega
  · ----- case (b): `B = C ∪ {b*}`, `C` a shortest cycle of `A ∪ B`, slack `σ = 0`
    have hg' : g ≤ q + 1 + 0 := by omega
    have freeW := free
    obtain ⟨bs, hbs⟩ := card_eq_one.mp (show (B \ C).card = 1 by
      rw [card_sdiff_of_subset CB]; omega)
    have bsm : bs ∈ B \ C := by rw [hbs]; exact mem_singleton_self _
    obtain ⟨bsB, bsC⟩ := mem_sdiff.mp bsm
    have Bsp : ∀ b ∈ B, b ∈ C ∨ b = bs := by
      intro b bB
      by_cases h : b ∈ C
      · exact Or.inl h
      · right; have : b ∈ B \ C := mem_sdiff.mpr ⟨bB, h⟩
        rw [hbs] at this; exact mem_singleton.mp this
    have Bcard : ∀ x, (outN D (A ∪ B) x ∩ B).card ≤ (outN D (A ∪ B) x ∩ C).card +
        (if D x bs = true then 1 else 0) := by
      intro x
      have sp : outN D (A ∪ B) x ∩ B ⊆ (outN D (A ∪ B) x ∩ C) ∪
          (if D x bs = true then {bs} else ∅) := by
        intro w wm
        obtain ⟨wo, wB⟩ := mem_inter.mp wm
        rcases Bsp w wB with h | rfl
        · exact mem_union_left _ (mem_inter.mpr ⟨wo, h⟩)
        · refine mem_union_right _ ?_
          rw [if_pos (mem_outN.mp wo).2]; exact mem_singleton_self _
      refine (card_le_card sp).trans ((card_union_le _ _).trans ?_)
      split_ifs <;> simp
    have cyc1 : ∀ i, i < g → (outN D (A ∪ B) (F i) ∩ C).card ≤ 1 := by
      intro i ig
      have sub : outN D (A ∪ B) (F i) ∩ C ⊆ {F (i + 1)} := by
        intro w wm
        obtain ⟨d, d1, d2, e⟩ := cyc_out (σ := 0) BW arcF per freeW hg' ig
          (mem_inter.mp wm).1 (mem_inter.mp wm).2
        obtain rfl : d = 1 := by omega
        rw [← e]; exact mem_singleton_self _
      exact (card_le_card sub).trans (card_singleton _).le
    have lowC : ∀ i ∈ range g, 2 ≤ (outN D (A ∪ B) (F i) ∩ A).card +
        (if D (F i) bs = true then 1 else 0) := by
      intro i im
      have := cyc1 i (mem_range.mp im)
      have := Bcard (F i)
      have := outN_split2 (A := A) (B := B) (D := D) (F i)
      have := degB (F i) (memFB i)
      omega
    -- `b*` reaches the cycle within two steps
    have bsreach : ∃ t0 L, t0 < g ∧ 1 ≤ L ∧ L ≤ 2 ∧ Walk D (A ∪ B) bs (F t0) L := by
      by_cases hc : ∃ w ∈ outN D (A ∪ B) bs, w ∈ C
      · obtain ⟨w, wo, wC⟩ := hc
        obtain ⟨t0, t0m, rfl⟩ := mem_image.mp wC
        exact ⟨t0, 1, mem_range.mp t0m, le_rfl, by omega,
          .step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)⟩
      · push Not at hc
        obtain ⟨y, yo⟩ := card_pos.mp (show 0 < (outN D (A ∪ B) bs).card by
          have := degB bs bsB; omega)
        obtain ⟨yW, arcy⟩ := mem_outN.mp yo
        have yA : y ∈ A := by
          rcases mem_union.mp yW with h | h
          · exact h
          · rcases Bsp y h with h' | rfl
            · exact absurd h' (hc y yo)
            · exact absurd arcy (noloop _ (BW bsB))
        by_cases hy : ∃ w ∈ outN D (A ∪ B) y, w ∈ C
        · obtain ⟨w, wo, wC⟩ := hy
          obtain ⟨t0, t0m, rfl⟩ := mem_image.mp wC
          exact ⟨t0, 2, mem_range.mp t0m, by omega, le_rfl,
            .step yW arcy (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _))⟩
        · push Not at hy
          exfalso
          have h0 : (outN D (A ∪ B) y ∩ C).card = 0 := by
            rw [card_eq_zero]; ext w; simp only [mem_inter, notMem_empty, iff_false, not_and]
            exact hy w
          have := Bcard y
          have := outN_split2 (A := A) (B := B) (D := D) y
          have := degA y yA
          have := Ahd y yA
          by_cases hyb : D y bs = true
          · exact no2 _ (BW bsB) _ yW arcy hyb
          · rw [if_neg hyb] at *; omega
    obtain ⟨t1, L1, t1g, L11, L12, wb⟩ := bsreach
    have Ibs : (C.filter (fun c => D c bs = true)).card ≤ 3 := by
      have := in_card (σ := 0) BW arcF per minw freeW hg' (BW bsB) t1g wb (by omega)
      exact le_trans this (by omega)
    have Pbs : ((range g).filter (fun i => D (F i) bs = true)).card ≤ 3 := by
      rw [← card_image_of_injOn (fun x hx y hy e =>
        Finj (mem_range.mpr (mem_range.mp (mem_filter.mp hx).1))
          (mem_range.mpr (mem_range.mp (mem_filter.mp hy).1)) e)]
      refine (card_le_card ?_).trans Ibs
      intro c cm
      obtain ⟨i, im, rfl⟩ := mem_image.mp cm
      obtain ⟨ir, arc⟩ := mem_filter.mp im
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i, ir, rfl⟩, arc⟩
    have low : 2 * g ≤ ∑ i ∈ range g, (outN D (A ∪ B) (F i) ∩ A).card + 3 := by
      have := sum_le_sum lowC
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← card_filter] at this
      omega
    -- vertices of `A` with no head on the cycle
    set N0 := A.filter (fun x => ∀ w ∈ outN D (A ∪ B) x, w ∉ C) with hN0
    have N0bs : ∀ x ∈ N0, D x bs = true ∧ ∀ x' ∈ A, x' ≠ x → D x x' = true := by
      intro x xm
      obtain ⟨xA, hx⟩ := mem_filter.mp xm
      have h0 : (outN D (A ∪ B) x ∩ C).card = 0 := by
        rw [card_eq_zero]; ext w; simp only [mem_inter, notMem_empty, iff_false, not_and]
        exact hx w
      have h1 := Bcard x
      have h2 := outN_split2 (A := A) (B := B) (D := D) x
      have h3 := degA x xA
      have h4 := Ahd x xA
      have hxb : D x bs = true := by
        by_contra h; rw [if_neg h] at h1; omega
      rw [if_pos hxb] at h1
      refine ⟨hxb, fun x' x'A ne => ?_⟩
      have s : outN D (A ∪ B) x ∩ A ⊆ A.erase x := by
        intro w wm
        refine mem_erase.mpr ⟨?_, (mem_inter.mp wm).2⟩
        rintro rfl
        exact noloop _ (AW xA) (mem_outN.mp (mem_inter.mp wm).1).2
      have eq : outN D (A ∪ B) x ∩ A = A.erase x := eq_of_subset_of_card_le s (by
        rw [card_erase_of_mem xA]; omega)
      have : x' ∈ outN D (A ∪ B) x ∩ A := by rw [eq]; exact mem_erase.mpr ⟨ne, x'A⟩
      exact (mem_outN.mp (mem_inter.mp this).1).2
    have N0c : N0.card ≤ 1 := by
      refine card_le_one.mpr (fun a am b bm => ?_)
      by_contra ne
      have ha := (N0bs a am).2 b (mem_filter.mp bm).1 (Ne.symm ne)
      have hb := (N0bs b bm).2 a (mem_filter.mp am).1 ne
      exact no2 _ (AW (mem_filter.mp am).1) _ (AW (mem_filter.mp bm).1) ha hb
    have hi : ∀ x ∈ X, (I x).card ≤ 2 + (if x ∈ N0 then 2 else 0) := by
      intro x xm
      have xA := XA xm
      by_cases hx : x ∈ N0
      · rw [if_pos hx]
        have := in_card (σ := 0) BW arcF per minw freeW hg' (AW xA) t1g
          (.step (BW bsB) (N0bs x hx).1 wb) (by omega)
        exact le_trans this (by omega)
      · rw [if_neg hx]
        have : ∃ w ∈ outN D (A ∪ B) x, w ∈ C := by
          by_contra h; push Not at h; exact hx (mem_filter.mpr ⟨xA, h⟩)
        obtain ⟨w, wo, wC⟩ := this
        obtain ⟨t0, t0m, rfl⟩ := mem_image.mp wC
        have := in_card (σ := 0) (L := 1) BW arcF per minw freeW hg' (AW xA) (mem_range.mp t0m)
          (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)) (by omega)
        exact le_trans this (by omega)
    have Xc : X.card ≤ 3 := by
      rcases X.eq_empty_or_nonempty with he | ne
      · rw [he]; simp
      obtain ⟨s, sm, hs⟩ := sinkX ne
      obtain ⟨i, ig, arc⟩ := Xin s sm
      have h1 := out_card (σ := 0) BW arcF per freeW hg' (AW (XA sm)) ig arc
      rw [← hC] at h1
      have h2 := Bcard s
      have h3 := outN_split2 (A := A) (B := B) (D := D) s
      have h4 := degA s (XA sm)
      have h5 : (if D s bs = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    have sX : ∑ x ∈ X, (I x).card ≤ 8 := by
      have h1 := sum_le_sum hi
      rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, sum_const, smul_eq_mul] at h1
      have := card_le_card (inter_subset_right : X ∩ N0 ⊆ N0)
      omega
    omega


/-- **LCV(0, 2).** `A ∪ B` (disjoint) q-free, `5 ≤ r ≤ q`, `|A| = r`, `|B| ≤ q + 2`, every
`a ∈ A` with `≥ r` heads and every `b ∈ B` with `≥ 3` heads in `A ∪ B`: impossible.
Proof: `|B| ≤ q + 1` is `lcv2`. A source `b0` of `G[B]` is deleted: the vertices of `B` keep
`3` heads, those of `A` lose at most one, and `lcv2_wide` at `(r - 1, a = 1)` applies. Without a
source, `lcv3_cyc`. -/
theorem lcv3 {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r5 : 5 ≤ r) (rq : r ≤ q) (hA : A.card = r)
    (hB : B.card ≤ q + 2)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, 3 ≤ (outN D (A ∪ B) b).card) : False := by
  classical
  by_cases h1 : B.card ≤ q + 1
  · exact lcv2 disj free (by omega) rq hA h1 degA (fun b bm => by have := degB b bm; omega)
  by_cases src : ∃ b0 ∈ B, ∀ b ∈ B, ¬ D b b0 = true
  · obtain ⟨b0, b0B, hb0⟩ := src
    have b0A : b0 ∉ A := disjoint_right.mp disj b0B
    have eW : A ∪ B.erase b0 = (A ∪ B).erase b0 := by
      ext y; simp only [mem_union, mem_erase]; constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨fun e => b0A (e ▸ h), Or.inl h⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h⟩
    have degA' : ∀ x ∈ A, r - 1 ≤ (outN D (A ∪ B.erase b0) x).card := by
      intro x xA
      rw [eW, outN_erase]
      have := degA x xA
      have := pred_card_le_card_erase (s := outN D (A ∪ B) x) (a := b0)
      omega
    have degB' : ∀ b ∈ B.erase b0, 1 + 2 ≤ (outN D (A ∪ B.erase b0) b).card := by
      intro b bm
      obtain ⟨-, bB⟩ := mem_erase.mp bm
      rw [eW, outN_erase, erase_eq_of_notMem]
      · exact degB b bB
      · intro h; exact hb0 b bB (mem_outN.mp h).2
    have disj' : Disjoint A (B.erase b0) := disjoint_of_subset_right (erase_subset _ _) disj
    have free' := free.mono_set (union_subset_union subset_rfl (erase_subset b0 B))
    have hB' : (B.erase b0).card ≤ q + 1 := by rw [card_erase_of_mem b0B]; omega
    exact lcv2_wide (r := r - 1) (q := q) (B := B.erase b0) (by omega) (by omega) hB' 1 A disj'
      free' (by omega) (by omega) degA' degB'
  push Not at src
  exact lcv3_cyc disj free (by omega) rq hA (by omega) degA degB src

/-- **LCV(a, 2).** `A ∪ B` (disjoint) q-free, `|A| = r + a ≤ q`, `5 ≤ r ≤ q`, `|B| ≤ q + 2`,
every vertex of `A` with `≥ r` heads in `A ∪ B`, every vertex of `B` with `≥ a + 3` heads in
`A ∪ B`: impossible. (Induction on `a`, deleting a source of `G[A]`; base `lcv3`.) -/
theorem lcv3_wide {D : CH.Digraph} {q r : ℕ} {B : Finset ℕ} (r5 : 5 ≤ r) (rq : r ≤ q)
    (hB : B.card ≤ q + 2) :
    ∀ a (A : Finset ℕ), Disjoint A B → QFree D (A ∪ B) q → A.card = r + a → A.card ≤ q →
      (∀ x ∈ A, r ≤ (outN D (A ∪ B) x).card) →
      (∀ b ∈ B, a + 3 ≤ (outN D (A ∪ B) b).card) → False := by
  classical
  intro a
  induction a with
  | zero =>
    intro A disj free hA _ degA degB
    exact lcv3 disj free r5 rq (by simpa using hA) hB degA (fun b bm => by simpa using degB b bm)
  | succ a ih =>
    intro A disj free hA hAq degA degB
    obtain ⟨h, hh⟩ := exists_rank A (free.mono_set subset_union_left) hAq
    obtain ⟨z, zm, zmin⟩ := exists_min_image A h (card_pos.mp (by omega))
    have noin : ∀ x ∈ A, ¬ D x z = true := by
      intro x xm arc
      have := hh x xm z zm arc
      have := zmin x xm
      omega
    have sub' : A.erase z ∪ B ⊆ A ∪ B := union_subset_union (erase_subset _ _) subset_rfl
    refine ih (A.erase z) (disjoint_of_subset_left (erase_subset _ _) disj)
      (free.mono_set sub') (by rw [card_erase_of_mem zm]; omega)
      ((card_le_card (erase_subset _ _)).trans hAq) ?_ ?_
    · intro x xm
      have xA := mem_of_mem_erase xm
      refine (degA x xA).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yW, arc⟩ := mem_outN.mp ym
      refine mem_outN.mpr ⟨?_, arc⟩
      rcases mem_union.mp yW with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noin x xA arc
      · exact mem_union_right _ h1
    · intro b bm
      have := degB b bm
      have sub2 : (outN D (A ∪ B) b).erase z ⊆ outN D (A.erase z ∪ B) b := by
        intro y ym
        obtain ⟨yz, yo⟩ := mem_erase.mp ym
        obtain ⟨yW, arc⟩ := mem_outN.mp yo
        refine mem_outN.mpr ⟨?_, arc⟩
        rcases mem_union.mp yW with h1 | h1
        · exact mem_union_left _ (mem_erase.mpr ⟨yz, h1⟩)
        · exact mem_union_right _ h1
      have := card_le_card sub2
      have := pred_card_le_card_erase (s := outN D (A ∪ B) b) (a := z)
      omega

/-- **LCV(0, 2), degree form.** `|A| = ρ`, A-heads `≥ d` with `ρ ≤ d`, and `5 ≤ ρ` or
(`4 ≤ ρ` and `ρ + 1 ≤ d`); `ρ ≤ q`, `5 ≤ q`, `|B| ≤ q + 2`, B-heads `≥ 3`: impossible. -/
theorem lcv3g {D : CH.Digraph} {q ρ d : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (q5 : 5 ≤ q) (ρq : ρ ≤ q) (ρd : ρ ≤ d)
    (hρ : 5 ≤ ρ ∨ (4 ≤ ρ ∧ ρ + 1 ≤ d)) (hA : A.card = ρ) (hB : B.card ≤ q + 2)
    (degA : ∀ a ∈ A, d ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, 3 ≤ (outN D (A ∪ B) b).card) : False := by
  classical
  by_cases h1 : B.card ≤ q + 1
  · exact lcv2g disj free (by omega) ρq ρd (by omega) hA h1 degA
      (fun b bm => by have := degB b bm; omega)
  by_cases src : ∃ b0 ∈ B, ∀ b ∈ B, ¬ D b b0 = true
  · obtain ⟨b0, b0B, hb0⟩ := src
    have b0A : b0 ∉ A := disjoint_right.mp disj b0B
    have eW : A ∪ B.erase b0 = (A ∪ B).erase b0 := by
      ext y; simp only [mem_union, mem_erase]; constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨fun e => b0A (e ▸ h), Or.inl h⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h⟩
    have degA' : ∀ x ∈ A, d - 1 ≤ (outN D (A ∪ B.erase b0) x).card := by
      intro x xA
      rw [eW, outN_erase]
      have := degA x xA
      have := pred_card_le_card_erase (s := outN D (A ∪ B) x) (a := b0)
      omega
    have degB' : ∀ b ∈ B.erase b0, 1 + 2 ≤ (outN D (A ∪ B.erase b0) b).card := by
      intro b bm
      obtain ⟨-, bB⟩ := mem_erase.mp bm
      rw [eW, outN_erase, erase_eq_of_notMem]
      · exact degB b bB
      · intro h; exact hb0 b bB (mem_outN.mp h).2
    have disj' : Disjoint A (B.erase b0) := disjoint_of_subset_right (erase_subset _ _) disj
    have free' := free.mono_set (union_subset_union subset_rfl (erase_subset b0 B))
    have hB' : (B.erase b0).card ≤ q + 1 := by rw [card_erase_of_mem b0B]; omega
    by_cases hd : ρ + 1 ≤ d
    · exact lcv2 disj' free' (by omega) ρq hA hB' (fun x xA => by have := degA' x xA; omega)
        (fun b bm => by have := degB' b bm; omega)
    · exact lcv2_wide (r := ρ - 1) (q := q) (B := B.erase b0) (by omega) (by omega) hB' 1 A disj'
        free' (by omega) (by omega) (fun x xA => by have := degA' x xA; omega) degB'
  push Not at src
  exact lcv3_cyc disj free q5 ρq hA (by omega) (fun a am => (le_trans ρd (degA a am))) degB src

/-- **Law U at a top of width `q + 2`, no deep heads.** Flat `L 1 … L (k-1)` (no `keep`),
`5 ≤ r ≤ q`, `k + 1 ≤ r`, `|L k| ≤ q + 2`, BFS predecessors on `L k`, no head of `L k` in
`L 0 … L (k-2)`: some `z ∈ L k` has at most two heads outside `L (k+1)`.
(The proof of `lawU_wide_nodeep` with `lcv3g` in place of `lcv2g` / `lcv2`.) -/
theorem lawU2_nodeep {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r5 : 5 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ q + 2)
    (disj : Disjoint (L (k-1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true)
    (nodeep : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, j + 2 ≤ k → y ∉ L j) :
    ∃ z ∈ L k, (outN D V z \ L (k+1)).card ≤ 2 := by
  classical
  have H : DiagH D V L q r k u := ⟨free, sub, by omega, rq, kr, depth, size, quota, step⟩
  by_contra hno
  push Not at hno
  have nf : ∀ z ∈ L k, ∀ y ∈ outN D V z, y ∉ L (k+1) → y ∈ L (k-1) ∪ L k := by
    intro z zm y ym yn
    obtain ⟨j, jle, yj⟩ := step k (by omega) le_rfl z zm y ym
    rcases (show j + 2 ≤ k ∨ j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h | h | h | h
    · exact absurd yj (nodeep z zm y ym j h)
    · exact mem_union_left _ (h ▸ yj)
    · exact mem_union_right _ (h ▸ yj)
    · exact absurd (h ▸ yj) yn
  by_cases tk : ∃ s ∈ L (k-1), ¬ NT D V L (k-1) s
  · obtain ⟨s, sA, ns⟩ := tk
    obtain ⟨-, -, fan, uniq, noIntoS, w, wm, sw⟩ :=
      H.tail_facts (k-1) (by omega) (by omega) s sA ns
    have noZs : ∀ z ∈ L k, ¬ D z s = true := by
      intro z zm zs
      obtain ⟨p, pm, pz⟩ := pred z zm
      by_cases ps : p = s
      · subst ps
        exact free z (1+1) (by omega) (by omega)
          (.step (sub _ pm) zs (.step (sub k zm) pz (.refl z)))
      · have wp := fan w wm p pm ps
        exact free z (1+1+1+1) (by omega) (by omega)
          (.step (sub _ sA) zs (.step (sub _ wm) sw (.step (sub _ pm) wp
            (.step (sub k zm) pz (.refl z)))))
    have hA := size (k-1) (by omega) (by omega)
    have A'card : ((L (k-1)).erase s).card = r - 1 := by rw [card_erase_of_mem sA, hA]
    have keepA' : ∀ a ∈ (L (k-1)).erase s, outN D V a ⊆ (L (k-1)).erase s ∪ L k := by
      intro a am y ym
      obtain ⟨as, aA⟩ := mem_erase.mp am
      have nt : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := uniq a aA as
      rcases mem_union.mp (nt ym) with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noIntoS a aA as (mem_outN.mp ym).2
      · rw [show k - 1 + 1 = k by omega] at h1; exact mem_union_right _ h1
    have disj' : Disjoint ((L (k-1)).erase s) (L k) :=
      disjoint_of_subset_left (erase_subset _ _) disj
    have Wsub : (L (k-1)).erase s ∪ L k ⊆ V :=
      union_subset ((erase_subset _ _).trans (sub _)) (sub k)
    refine lcv3g (ρ := r - 1) (d := r) disj' (free.mono_set Wsub) (by omega) (by omega)
      (by omega) (Or.inr ⟨by omega, by omega⟩) A'card wide ?_ ?_
    · intro a am
      have s1 : outN D V a ⊆ outN D ((L (k-1)).erase s ∪ L k) a :=
        fun y ym => mem_outN.mpr ⟨keepA' a am ym, (mem_outN.mp ym).2⟩
      exact (quota (k-1) (by omega) (by omega) a (mem_erase.mp am).2).trans (card_le_card s1)
    · intro z zm
      refine (show 3 ≤ (outN D V z \ L (k+1)).card from hno z zm).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yo, yn⟩ := mem_sdiff.mp ym
      refine mem_outN.mpr ⟨?_, (mem_outN.mp yo).2⟩
      rcases mem_union.mp (nf z zm y yo yn) with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noZs z zm (mem_outN.mp yo).2
      · exact mem_union_right _ h1
  · push Not at tk
    have keepTop : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
      intro a am
      have : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := tk a am
      rwa [show k - 1 + 1 = k by omega] at this
    refine lcv3 disj (free.mono_set (union_subset (sub _) (sub k))) r5 rq
      (size (k-1) (by omega) (by omega)) wide ?_ ?_
    · intro a am
      have s1 : outN D V a ⊆ outN D (L (k-1) ∪ L k) a :=
        fun y ym => mem_outN.mpr ⟨keepTop a am ym, (mem_outN.mp ym).2⟩
      exact (quota (k-1) (by omega) (by omega) a am).trans (card_le_card s1)
    · intro z zm
      refine (show 3 ≤ (outN D V z \ L (k+1)).card from hno z zm).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yo, yn⟩ := mem_sdiff.mp ym
      exact mem_outN.mpr ⟨nf z zm y yo yn, (mem_outN.mp yo).2⟩

/-! ## Diag5, part 2: LCV(a, e) for every `e`, with `q ≥ 3e² + 2e + 1` and `r ≥ e + 3` (claude) -/

/-- **Reach bound.** In a q-free `W` where every vertex has a head, if every vertex without a head
in `S` lies in `N` and `|N| ≤ q`, then every vertex reaches `S` by a walk of length
`1 … |N| + 1`. -/
theorem reach_bound {D : CH.Digraph} {W S N : Finset ℕ} {q : ℕ} (free : QFree D W q)
    (deg : ∀ v ∈ W, (outN D W v).Nonempty)
    (hN : ∀ v ∈ W, (∀ w ∈ outN D W v, w ∉ S) → v ∈ N) (Nq : N.card ≤ q) :
    ∀ v ∈ W, ∃ ℓ s, 1 ≤ ℓ ∧ ℓ ≤ N.card + 1 ∧ s ∈ S ∧ Walk D W v s ℓ := by
  classical
  set R : ℕ → Finset ℕ := fun j =>
    W.filter (fun v => ∃ ℓ s, 1 ≤ ℓ ∧ ℓ ≤ j ∧ s ∈ S ∧ Walk D W v s ℓ) with hR
  have Rmono : ∀ j, R j ⊆ R (j + 1) := by
    intro j v vm
    obtain ⟨vW, ℓ, s, h1, h2, hs, w⟩ := mem_filter.mp vm
    exact mem_filter.mpr ⟨vW, ℓ, s, h1, by omega, hs, w⟩
  have T1 : W \ R 1 ⊆ N := by
    intro v vm
    obtain ⟨vW, vR⟩ := mem_sdiff.mp vm
    refine hN v vW (fun w wo wS => vR (mem_filter.mpr ⟨vW, 1, w, le_rfl, le_rfl, wS, ?_⟩))
    exact .step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)
  have TN : ∀ j, 1 ≤ j → W \ R j ⊆ N := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simpa using T1
      · exact (sdiff_subset_sdiff subset_rfl (Rmono j)).trans (ih hpos)
  have strict : ∀ j, 1 ≤ j → (W \ R j).Nonempty → (W \ R (j+1)).card < (W \ R j).card := by
    intro j hj ne
    have sub : W \ R (j+1) ⊆ W \ R j := sdiff_subset_sdiff subset_rfl (Rmono j)
    rcases (card_le_card sub).lt_or_eq with h | h
    · exact h
    exfalso
    have eq : W \ R (j+1) = W \ R j := eq_of_subset_of_card_le sub h.ge
    have closed : ∀ v ∈ W \ R j, ∀ w ∈ outN D W v, w ∈ W \ R j := by
      intro v vm w wo
      obtain ⟨wW, arc⟩ := mem_outN.mp wo
      refine mem_sdiff.mpr ⟨wW, fun wR => ?_⟩
      obtain ⟨-, ℓ, s, h1, h2, hs, wk⟩ := mem_filter.mp wR
      have : v ∈ R (j+1) := mem_filter.mpr ⟨(mem_sdiff.mp vm).1, ℓ + 1, s, by omega, by omega,
        hs, .step wW arc wk⟩
      rw [← eq] at vm
      exact (mem_sdiff.mp vm).2 this
    obtain ⟨t, tm, ht⟩ := exists_sink (free.mono_set sdiff_subset) ne
      ((card_le_card (TN j hj)).trans Nq)
    obtain ⟨w, wo⟩ := deg t (mem_sdiff.mp tm).1
    exact ht w (closed t tm w wo) (mem_outN.mp wo).2
  have bound : ∀ j, 1 ≤ j → W \ R j = ∅ ∨ (W \ R j).card + j ≤ N.card + 1 := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · right; have := card_le_card T1; simpa using (show (W \ R 1).card + 1 ≤ N.card + 1 by omega)
      · rcases (W \ R j).eq_empty_or_nonempty with he | ne
        · left
          exact subset_empty.mp (he ▸ sdiff_subset_sdiff subset_rfl (Rmono j))
        · rcases ih hpos with h | h
          · exact absurd h (nonempty_iff_ne_empty.mp ne)
          · right; have := strict j hpos ne; omega
  intro v vW
  by_contra hv
  have hb := bound (N.card + 1) (by omega)
  have hv' : v ∈ W \ R (N.card + 1) := by
    refine mem_sdiff.mpr ⟨vW, fun vR => hv ?_⟩
    obtain ⟨-, ℓ, s, h1, h2, hs, wk⟩ := mem_filter.mp vR
    exact ⟨ℓ, s, h1, h2, hs, wk⟩
  rcases hb with h | h
  · rw [h] at hv'; exact absurd hv' (notMem_empty v)
  · have := card_pos.mpr ⟨v, hv'⟩; omega

/-- **Cycle case of LCV(0, e).** `A ∪ B` (disjoint) q-free, `|A| = r ≤ q`, `1 ≤ r`,
`|B| = q + e`, `3e² + 2e + 1 ≤ q`, every `a ∈ A` with `≥ r` heads and every `b ∈ B` with `≥ e + 1`
heads in `A ∪ B`, `G[B]` without a source: impossible.
Proof: a shortest cycle `C` of `G[B]` has length `g = q + 1 + σ`; `M = B \ C` has `e - 1 - σ`
vertices. Every cycle vertex has `≤ 1 + σ` heads on `C`, so at least one head in `A`: `≥ g` arcs
`C → A`. The vertices with no head on `C` lie in `A ∪ M`, and at most `|M|` of them in `A` (sink of
that set), so every vertex reaches `C` within `2|M| + 1` steps (`reach_bound`). The vertices of `A`
entered from `C` number at most `2 + σ + |M|` (sink); each receives `≤ 2 + σ` arcs from `C`, or
`≤ 2|M| + 2 + σ` if it has no head on `C`. So `g ≤ (e + 1)² + 2(e - 1)² < q + 1`. -/
theorem lcvE_cyc {D : CH.Digraph} {q r e : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (hq : 3 * e * e + 2 * e + 1 ≤ q) (r1 : 1 ≤ r) (rq : r ≤ q)
    (hA : A.card = r) (hB : B.card = q + e)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, e + 1 ≤ (outN D (A ∪ B) b).card)
    (nosrc : ∀ b ∈ B, ∃ b' ∈ B, D b' b = true) : False := by
  classical
  have AW : A ⊆ A ∪ B := subset_union_left
  have BW : B ⊆ A ∪ B := subset_union_right
  have q1 : 1 ≤ q := by omega
  have noloop : ∀ x ∈ A ∪ B, ¬ D x x = true := fun x xm h =>
    free x 1 le_rfl q1 (.step xm h (.refl x))
  have Ahd : ∀ x ∈ A, (outN D (A ∪ B) x ∩ A).card + 1 ≤ r := by
    intro x xA
    have s : outN D (A ∪ B) x ∩ A ⊆ A.erase x := by
      intro w wm
      refine mem_erase.mpr ⟨?_, (mem_inter.mp wm).2⟩
      rintro rfl
      exact noloop _ (AW xA) (mem_outN.mp (mem_inter.mp wm).1).2
    have := card_le_card s
    rw [card_erase_of_mem xA] at this
    have := card_pos.mpr ⟨x, xA⟩
    omega
  have Bne : B.Nonempty := card_pos.mp (by omega)
  -- a shortest closed walk in `B`
  have notfree : ¬ QFree D B B.card := by
    intro fB
    obtain ⟨h, hh⟩ := exists_rank B fB le_rfl
    obtain ⟨z, zm, zmin⟩ := exists_min_image B h Bne
    obtain ⟨b, bB, arc⟩ := nosrc z zm
    have := hh b bB z zm arc; have := zmin b bB; omega
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk D B c c g := by
    by_contra h
    push Not at h
    exact notfree (fun a ℓ h1 _ w => h ℓ a h1 w)
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk D B c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk D B c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) (wc.mono BW)
  obtain ⟨F, -, per, arcF⟩ := periodic_of_closed (by omega) wc
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D B c c ℓ := fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  have memFB : ∀ n, F n ∈ B := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  set C := (range g).image F with hC
  have Ccard : C.card = g := cycle_card arcF minw per (by omega)
  have CB : C ⊆ B := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memFB n
  have gB : g ≤ q + e := by have := card_le_card CB; omega
  set σ := g - (q + 1) with hσ
  have hg : g ≤ q + 1 + σ := by omega
  set M := B \ C with hM
  have Mcard : M.card + g = q + e := by
    rw [hM, card_sdiff_of_subset CB]; omega
  have Finj : Set.InjOn F (range g : Set ℕ) := fun x hx y hy e =>
    Finj2 arcF minw e (mem_range.mp hx) (mem_range.mp hy)
  have sumC : ∀ f : ℕ → ℕ, ∑ c ∈ C, f c = ∑ i ∈ range g, f (F i) := fun f =>
    sum_image (fun x hx y hy e => Finj hx hy e)
  -- `B`-heads split into `C` and `M`
  have Bsplit : ∀ x, (outN D (A ∪ B) x ∩ B).card ≤ (outN D (A ∪ B) x ∩ C).card + M.card := by
    intro x
    have sp : outN D (A ∪ B) x ∩ B ⊆ (outN D (A ∪ B) x ∩ C) ∪ M := by
      intro w wm
      obtain ⟨wo, wB⟩ := mem_inter.mp wm
      by_cases h : w ∈ C
      · exact mem_union_left _ (mem_inter.mpr ⟨wo, h⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨wB, h⟩)
    exact (card_le_card sp).trans (card_union_le _ _)
  -- each cycle vertex has a head in `A`
  have cycC : ∀ i, i < g → (outN D (A ∪ B) (F i) ∩ C).card ≤ 1 + σ := by
    intro i ig
    have sub : outN D (A ∪ B) (F i) ∩ C ⊆ (Icc 1 (1 + σ)).image (fun d => F (i + d)) := by
      intro w wm
      obtain ⟨d, d1, d2, e'⟩ := cyc_out BW arcF per free hg ig
        (mem_inter.mp wm).1 (mem_inter.mp wm).2
      exact mem_image.mpr ⟨d, mem_Icc.mpr ⟨d1, d2⟩, e'⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    simp
  have lowC : ∀ i ∈ range g, 1 ≤ (outN D (A ∪ B) (F i) ∩ A).card := by
    intro i im
    have := cycC i (mem_range.mp im)
    have := Bsplit (F i)
    have := outN_split2 (A := A) (B := B) (D := D) (F i)
    have := degB (F i) (memFB i)
    omega
  have low : g ≤ ∑ i ∈ range g, (outN D (A ∪ B) (F i) ∩ A).card := by
    have := sum_le_sum lowC
    simpa using this
  -- vertices with no head on `C`
  set N0 := (A ∪ B).filter (fun v => ∀ w ∈ outN D (A ∪ B) v, w ∉ C) with hN0
  set N0A := A.filter (fun v => ∀ w ∈ outN D (A ∪ B) v, w ∉ C) with hN0A
  have N0Asub : N0A ⊆ A := filter_subset _ _
  have N0Ac : N0A.card ≤ M.card := by
    rcases N0A.eq_empty_or_nonempty with he | ne
    · rw [he]; simp
    obtain ⟨t, tm, ht⟩ := exists_sink (free.mono_set (N0Asub.trans AW)) ne
      ((card_le_card N0Asub).trans (by omega))
    obtain ⟨tA, tC⟩ := mem_filter.mp tm
    have sA : outN D (A ∪ B) t ∩ A ⊆ A \ N0A := by
      intro w wm
      exact mem_sdiff.mpr ⟨(mem_inter.mp wm).2,
        fun wN => ht w wN (mem_outN.mp (mem_inter.mp wm).1).2⟩
    have c1 := card_le_card sA
    rw [card_sdiff_of_subset N0Asub] at c1
    have h0 : (outN D (A ∪ B) t ∩ C).card = 0 := by
      rw [card_eq_zero]; ext w; simp only [mem_inter, notMem_empty, iff_false, not_and]
      exact tC w
    have := Bsplit t
    have := outN_split2 (A := A) (B := B) (D := D) t
    have := degA t tA
    have := card_le_card N0Asub
    omega
  have N0sub : N0 ⊆ N0A ∪ M := by
    intro v vm
    obtain ⟨vW, hv⟩ := mem_filter.mp vm
    rcases mem_union.mp vW with vA | vB
    · exact mem_union_left _ (mem_filter.mpr ⟨vA, hv⟩)
    · refine mem_union_right _ (mem_sdiff.mpr ⟨vB, fun vC => ?_⟩)
      obtain ⟨i, im, rfl⟩ := mem_image.mp vC
      exact hv (F (i + 1)) (mem_outN.mpr ⟨BW (memFB _), (arcF i).2⟩)
        (mem_image.mpr ⟨(i + 1) % g, mem_range.mpr (Nat.mod_lt _ (by omega)), by
          have key : ∀ m n, F (m + g * n) = F m := by
            intro m n
            induction n with
            | zero => simp
            | succ n ih => rw [show m + g * (n + 1) = (m + g * n) + g by ring, per, ih]
          have := key ((i + 1) % g) ((i + 1) / g)
          rw [Nat.mod_add_div] at this
          exact this.symm⟩)
  have N0c : N0.card ≤ 2 * M.card := by
    have := (card_le_card N0sub).trans (card_union_le _ _); omega
  have Mle : M.card + σ + 1 = e := by omega
  -- every vertex reaches `C` within `2|M| + 1` steps
  have deg : ∀ v ∈ A ∪ B, (outN D (A ∪ B) v).Nonempty := by
    intro v vm
    rcases mem_union.mp vm with h | h
    · exact card_pos.mp (by have := degA v h; omega)
    · exact card_pos.mp (by have := degB v h; omega)
  have reach := reach_bound (S := C) (N := N0) free deg
    (fun v vW hv => mem_filter.mpr ⟨vW, hv⟩) (by omega)
  -- in-neighbourhoods from the cycle
  set I : ℕ → Finset ℕ := fun x => C.filter (fun c => D c x = true) with hI
  have dc : ∑ i ∈ range g, (outN D (A ∪ B) (F i) ∩ A).card ≤ ∑ x ∈ A, (I x).card := by
    rw [← sumC (fun c => (outN D (A ∪ B) c ∩ A).card)]
    exact sum_arcs_le (fun x => (I x).card) AW (fun z _ => le_rfl)
  set X := A.filter (fun x => (I x).card ≠ 0) with hX
  have XA : X ⊆ A := filter_subset _ _
  have sumX : ∑ x ∈ A, (I x).card = ∑ x ∈ X, (I x).card := (sum_filter_ne_zero _).symm
  have Xin : ∀ x ∈ X, ∃ i, i < g ∧ D (F i) x = true := by
    intro x xm
    obtain ⟨c, cm⟩ := card_pos.mp (Nat.pos_of_ne_zero (mem_filter.mp xm).2)
    obtain ⟨cC, arc⟩ := mem_filter.mp cm
    obtain ⟨i, im, rfl⟩ := mem_image.mp cC
    exact ⟨i, mem_range.mp im, arc⟩
  have Xc : X.card ≤ 2 + σ + M.card := by
    rcases X.eq_empty_or_nonempty with he | ne
    · rw [he]; simp
    obtain ⟨s, sm, hs⟩ := exists_sink (free.mono_set (XA.trans AW)) ne
      ((card_le_card XA).trans (by omega))
    have sA : outN D (A ∪ B) s ∩ A ⊆ A \ X := by
      intro w wm
      exact mem_sdiff.mpr ⟨(mem_inter.mp wm).2,
        fun wX => hs w wX (mem_outN.mp (mem_inter.mp wm).1).2⟩
    have c1 := card_le_card sA
    rw [card_sdiff_of_subset XA] at c1
    obtain ⟨i, ig, arc⟩ := Xin s sm
    have h1 := out_card BW arcF per free hg (AW (XA sm)) ig arc
    rw [← hC] at h1
    have := Bsplit s
    have := outN_split2 (A := A) (B := B) (D := D) s
    have := degA s (XA sm)
    have := card_le_card XA
    omega
  have hi : ∀ x ∈ X, (I x).card ≤ 2 + σ + (if x ∈ N0A then 2 * M.card else 0) := by
    intro x xm
    have xA := XA xm
    by_cases hx : x ∈ N0A
    · rw [if_pos hx]
      obtain ⟨ℓ, s, l1, l2, sC, wk⟩ := reach x (AW xA)
      obtain ⟨t0, t0m, rfl⟩ := mem_image.mp sC
      have := in_card BW arcF per minw free hg (AW xA) (mem_range.mp t0m) wk (by omega)
      exact le_trans this (by omega)
    · rw [if_neg hx]
      have : ∃ w ∈ outN D (A ∪ B) x, w ∈ C := by
        by_contra h; push Not at h; exact hx (mem_filter.mpr ⟨xA, h⟩)
      obtain ⟨w, wo, wC⟩ := this
      obtain ⟨t0, t0m, rfl⟩ := mem_image.mp wC
      have := in_card (L := 1) BW arcF per minw free hg (AW xA) (mem_range.mp t0m)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)) (by omega)
      exact le_trans this (by omega)
  have sX : ∑ x ∈ X, (I x).card ≤ (2 + σ) * (2 + σ + M.card) + 2 * M.card * M.card := by
    have h1 := sum_le_sum hi
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, sum_const, smul_eq_mul] at h1
    have h2 : (X ∩ N0A).card ≤ M.card := (card_le_card inter_subset_right).trans N0Ac
    have h3 : X.card * (2 + σ) ≤ (2 + σ + M.card) * (2 + σ) := Nat.mul_le_mul_right _ Xc
    have h4 : (X ∩ N0A).card * (2 * M.card) ≤ M.card * (2 * M.card) := Nat.mul_le_mul_right _ h2
    nlinarith
  -- the count
  have e1 : 2 + σ ≤ e + 1 := by omega
  have e2 : M.card + 1 ≤ e := by omega
  have f1 : (2 + σ) * (2 + σ + M.card) ≤ (e + 1) * (e + 1) := Nat.mul_le_mul e1 (by omega)
  have f2 : M.card * M.card ≤ e * e := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **LCV(a, e) for every `e`.** `A ∪ B` (disjoint) q-free, `e + 3 ≤ r`, `3e² + 2e + 1 ≤ q`,
`|A| = r + a ≤ q`, `|B| ≤ q + e`, every vertex of `A` with `≥ r` heads in `A ∪ B`, every vertex of
`B` with `≥ a + e + 1` heads in `A ∪ B`: impossible.
Induction on `e`, inside it on `a`: a source of `G[A]` is deleted (`a ↦ a - 1`); at `a = 0`,
`|B| ≤ q + e - 1` is the case `e - 1`; a source of `G[B]` is deleted (case `(r - 1, 1, e - 1)`);
otherwise `lcvE_cyc`. Base `e = 0`: `local_lcv`. -/
theorem lcvE {D : CH.Digraph} {q : ℕ} : ∀ e r a (A B : Finset ℕ), e + 3 ≤ r →
    3 * e * e + 2 * e + 1 ≤ q → Disjoint A B → QFree D (A ∪ B) q → A.card = r + a →
    A.card ≤ q → B.card ≤ q + e → (∀ x ∈ A, r ≤ (outN D (A ∪ B) x).card) →
    (∀ b ∈ B, a + e + 1 ≤ (outN D (A ∪ B) b).card) → False := by
  classical
  intro e
  induction e with
  | zero =>
    intro r a A B hr hq disj free hA hAq hB degA degB
    exact local_lcv (r := r) (q := q) (B := B) (by omega) (by omega) (by simpa using hB) a A
      disj free hA hAq degA (fun b bm => by have := degB b bm; omega)
  | succ e ih =>
    intro r a
    induction a with
    | zero =>
      intro A B hr hq disj free hA hAq hB degA degB
      have hq' : 3 * e * e + 2 * e + 1 ≤ q := by nlinarith
      by_cases hB1 : B.card ≤ q + e
      · exact ih r 0 A B (by omega) hq' disj free hA hAq hB1 degA
          (fun b bm => by have := degB b bm; omega)
      by_cases src : ∃ b0 ∈ B, ∀ b ∈ B, ¬ D b b0 = true
      · obtain ⟨b0, b0B, hb0⟩ := src
        have b0A : b0 ∉ A := disjoint_right.mp disj b0B
        have eW : A ∪ B.erase b0 = (A ∪ B).erase b0 := by
          ext y; simp only [mem_union, mem_erase]; constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact ⟨fun e => b0A (e ▸ h), Or.inl h⟩
            · exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, h | h⟩
            · exact Or.inl h
            · exact Or.inr ⟨h1, h⟩
        have degA' : ∀ x ∈ A, r - 1 ≤ (outN D (A ∪ B.erase b0) x).card := by
          intro x xA
          rw [eW, outN_erase]
          have := degA x xA
          have := pred_card_le_card_erase (s := outN D (A ∪ B) x) (a := b0)
          omega
        have degB' : ∀ b ∈ B.erase b0, 1 + e + 1 ≤ (outN D (A ∪ B.erase b0) b).card := by
          intro b bm
          obtain ⟨-, bB⟩ := mem_erase.mp bm
          rw [eW, outN_erase, erase_eq_of_notMem]
          · have := degB b bB; omega
          · intro h; exact hb0 b bB (mem_outN.mp h).2
        have disj' : Disjoint A (B.erase b0) := disjoint_of_subset_right (erase_subset _ _) disj
        have free' := free.mono_set (union_subset_union subset_rfl (erase_subset b0 B))
        have hB' : (B.erase b0).card ≤ q + e := by rw [card_erase_of_mem b0B]; omega
        exact ih (r - 1) 1 A (B.erase b0) (by omega) hq' disj' free' (by omega) hAq hB'
          degA' degB'
      push Not at src
      exact lcvE_cyc (e := e + 1) disj free (by nlinarith) (by omega) (by omega)
        (by simpa using hA) (by omega) degA (fun b bm => by have := degB b bm; omega) src
    | succ a iha =>
      intro A B hr hq disj free hA hAq hB degA degB
      obtain ⟨h, hh⟩ := exists_rank A (free.mono_set subset_union_left) hAq
      obtain ⟨z, zm, zmin⟩ := exists_min_image A h (card_pos.mp (by omega))
      have noin : ∀ x ∈ A, ¬ D x z = true := by
        intro x xm arc
        have := hh x xm z zm arc
        have := zmin x xm
        omega
      have sub' : A.erase z ∪ B ⊆ A ∪ B := union_subset_union (erase_subset _ _) subset_rfl
      refine iha (A.erase z) B hr hq (disjoint_of_subset_left (erase_subset _ _) disj)
        (free.mono_set sub') (by rw [card_erase_of_mem zm]; omega)
        ((card_le_card (erase_subset _ _)).trans hAq) hB ?_ ?_
      · intro x xm
        have xA := mem_of_mem_erase xm
        refine (degA x xA).trans (card_le_card ?_)
        intro y ym
        obtain ⟨yW, arc⟩ := mem_outN.mp ym
        refine mem_outN.mpr ⟨?_, arc⟩
        rcases mem_union.mp yW with h1 | h1
        · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
          rintro rfl; exact noin x xA arc
        · exact mem_union_right _ h1
      · intro b bm
        have := degB b bm
        have sub2 : (outN D (A ∪ B) b).erase z ⊆ outN D (A.erase z ∪ B) b := by
          intro y ym
          obtain ⟨yz, yo⟩ := mem_erase.mp ym
          obtain ⟨yW, arc⟩ := mem_outN.mp yo
          refine mem_outN.mpr ⟨?_, arc⟩
          rcases mem_union.mp yW with h1 | h1
          · exact mem_union_left _ (mem_erase.mpr ⟨yz, h1⟩)
          · exact mem_union_right _ h1
        have := card_le_card sub2
        have := pred_card_le_card_erase (s := outN D (A ∪ B) b) (a := z)
        omega

/-! ## Diag5, part 3: a narrow layer after a unit-wide layer (claude, 29 Nov) -/

/-- **Narrow after wide, local.** `P ∪ N` (disjoint) q-free, `|P| = q + 1`, `|N| + 1 ≤ r`, every
`p ∈ P` with `≥ r` heads in `P ∪ N`. Then `G[P]` is a Hamiltonian cycle, every `p ∈ P` points to
all of `N`, and no vertex of `N` points into `P`. -/
theorem nw_local {D : CH.Digraph} {q r : ℕ} {P N : Finset ℕ} (disj : Disjoint P N)
    (free : QFree D (P ∪ N) q) (q2 : 2 ≤ q) (hP : P.card = q + 1) (hN : N.card + 1 ≤ r)
    (degP : ∀ p ∈ P, r ≤ (outN D (P ∪ N) p).card) :
    (∀ p ∈ P, N ⊆ outN D (P ∪ N) p) ∧ ∀ z ∈ N, ∀ p ∈ P, ¬ D z p = true := by
  classical
  have PW : P ⊆ P ∪ N := subset_union_left
  have NW : N ⊆ P ∪ N := subset_union_right
  have Nsplit : ∀ p, (outN D (P ∪ N) p).card ≤
      (outN D (P ∪ N) p ∩ P).card + (outN D (P ∪ N) p ∩ N).card := fun p => outN_split2 p
  have Phd : ∀ p ∈ P, 1 ≤ (outN D (P ∪ N) p ∩ P).card := by
    intro p pP
    have := Nsplit p
    have := card_le_card (inter_subset_right : outN D (P ∪ N) p ∩ N ⊆ N)
    have := degP p pP
    omega
  -- a closed walk in `P`
  have notfree : ¬ QFree D P (q + 1) := by
    intro fP
    obtain ⟨t, tm, ht⟩ := exists_sink fP (card_pos.mp (by omega)) (by omega)
    obtain ⟨w, wm⟩ := card_pos.mp (show 0 < (outN D (P ∪ N) t ∩ P).card from Phd t tm)
    exact ht w (mem_inter.mp wm).2 (mem_outN.mp (mem_inter.mp wm).1).2
  obtain ⟨c, g, g1, gq, wc⟩ : ∃ c g, 1 ≤ g ∧ g ≤ q + 1 ∧ Walk D P c c g := by
    by_contra h
    push Not at h
    exact notfree (fun a ℓ h1 h2 w => h a ℓ h1 h2 w)
  have gq' : g = q + 1 := by
    by_contra h
    exact free c g g1 (by omega) (wc.mono PW)
  obtain ⟨F, -, per, arcP⟩ := periodic_of_closed (by omega) wc
  have arcF : ∀ n, F (n+1) ∈ P ∪ N ∧ D (F n) (F (n+1)) = true :=
    fun n => ⟨PW (arcP n).1, (arcP n).2⟩
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (P ∪ N) c c ℓ :=
    fun c ℓ h1 h2 w => free c ℓ h1 (by omega) w
  have memFP : ∀ n, F n ∈ P := by
    intro n
    have := (arcP (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have CP : (range g).image F = P := by
    refine eq_of_subset_of_card_le ?_ (by rw [cycle_card arcF minw per (by omega)]; omega)
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memFP n
  have memP : ∀ w, w ∈ P → ∃ j, j < g ∧ F j = w := by
    intro w wm
    rw [← CP] at wm
    obtain ⟨n, nm, e⟩ := mem_image.mp wm
    exact ⟨n, mem_range.mp nm, e⟩
  have fan : ∀ p ∈ P, N ⊆ outN D (P ∪ N) p := by
    intro p pP
    obtain ⟨i, ig, rfl⟩ := memP p pP
    have one : outN D (P ∪ N) (F i) ∩ P ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wo, wP⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig (memP w wP)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    have c1 := (card_le_card one).trans (card_singleton _).le
    have := Nsplit (F i)
    have := degP (F i) pP
    have eq : outN D (P ∪ N) (F i) ∩ N = N :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    intro z zN
    rw [← eq] at zN
    exact (mem_inter.mp zN).1
  refine ⟨fan, fun z zN p pP zp => ?_⟩
  have pz := (mem_outN.mp (fan p pP zN)).2
  exact free z 2 (by omega) q2 (.step (PW pP) zp (.step (NW zN) pz (.refl z)))

/-- **The cumulative floor after a returned unit excess, deep heads excluded.** A layer
`L (k-1)` of width `q + 1` whose heads lie in `L (k-1) ∪ L k`, a narrow layer `L k`
(`|L k| + 1 ≤ r`) whose heads lie in `L (k-1) ∪ L k ∪ L (k+1)`, `L (k-1)` and `L k`
disjoint, out-degree `≥ r`, `V` q-free: some `z ∈ L k` has all its heads in `L (k+1)`, so
`r ≤ |L (k+1)|`. -/
theorem nw_floor {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (q2 : 2 ≤ q)
    (hP : (L (k-1)).card = q + 1) (hN : (L k).card + 1 ≤ r) (rq : r ≤ q + 1)
    (d01 : Disjoint (L (k-1)) (L k))
    (quota : ∀ v ∈ L (k-1) ∪ L k, r ≤ (outN D V v).card)
    (keepP : ∀ v ∈ L (k-1), outN D V v ⊆ L (k-1) ∪ L k)
    (keepN : ∀ v ∈ L k, outN D V v ⊆ L (k-1) ∪ L k ∪ L (k+1))
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ r ≤ (L (k+1)).card := by
  classical
  have Wsub : L (k-1) ∪ L k ⊆ V := union_subset (sub _) (sub _)
  obtain ⟨fan, noback⟩ := nw_local (r := r) d01 (free.mono_set Wsub) q2 hP hN (by
    intro p pP
    refine (quota p (mem_union_left _ pP)).trans (card_le_card ?_)
    intro y ym
    exact mem_outN.mpr ⟨keepP p pP ym, (mem_outN.mp ym).2⟩)
  obtain ⟨z, zm, hz⟩ := exists_sink (free.mono_set (sub k)) ne (by omega)
  have zsub : outN D V z ⊆ L (k+1) := by
    intro y ym
    have arc := (mem_outN.mp ym).2
    rcases mem_union.mp (keepN z zm ym) with h | h
    · rcases mem_union.mp h with h1 | h1
      · exact absurd arc (noback z zm y h1)
      · exact absurd arc (hz y h1)
    · exact h
  exact ⟨z, zm, zsub, (quota z (mem_union_right _ zm)).trans (card_le_card zsub)⟩


/-! ## H3a, part 1: local stability of a width-`(q+1)` layer over a width-`r` layer (claude, 29 Nov) -/

section H3Win
variable {D : CH.Digraph} {W : Finset ℕ} {F : ℕ → ℕ} {g q : ℕ}

/-- Cycle heads of a vertex reached from `F i` by a walk of length `L ≥ 1`: at most `L + 1`
(`g ≤ q + 1`, `W` q-free). -/
theorem walk_out_card (arcF : ∀ n, F (n+1) ∈ W ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + g) = F n) (free : QFree D W q) (hg : g ≤ q + 1) {v i L : ℕ}
    (ig : i < g) (wk : Walk D W (F i) v L) :
    (outN D W v ∩ (range g).image F).card ≤ L + 1 := by
  classical
  have sub : outN D W v ∩ (range g).image F ⊆ (Icc 1 (L + 1)).image (fun d => F (i + d)) := by
    intro w wm
    obtain ⟨wo, wC⟩ := mem_inter.mp wm
    obtain ⟨j, jm, rfl⟩ := mem_image.mp wC
    obtain ⟨wW, arc2⟩ := mem_outN.mp wo
    obtain ⟨d, d1, d2, e⟩ := reach_slack (σ := 0) (subset_refl W) arcF per free (by omega) ig
      (mem_range.mp jm) (wk.snoc wW arc2) (by omega)
    exact mem_image.mpr ⟨d, mem_Icc.mpr ⟨d1, by omega⟩, e⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp

/-- Index form of the two-step law: `F i → y → F j` forces `j ≡ i + 1` or `i + 2`. -/
theorem two_rel (arcF : ∀ n, F (n+1) ∈ W ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + g) = F n) (free : QFree D W q) (hg : g = q + 1) (g3 : 3 ≤ g)
    {y i j : ℕ} (yW : y ∈ W) (ig : i < g) (jg : j < g) (a1 : D (F i) y = true)
    (a2 : D y (F j) = true) :
    j = i + 1 ∨ j = i + 2 ∨ j + g = i + 1 ∨ j + g = i + 2 := by
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ :=
    fun c ℓ h1 h2 w => free c ℓ h1 (by omega) w
  have FjW : F j ∈ W := by
    have := (arcF (j + g - 1)).1
    rwa [show j + g - 1 + 1 = j + g by omega, per] at this
  obtain ⟨d, d1, d2, e⟩ := reach_slack (σ := 0) (subset_refl W) arcF per free (by omega) ig jg
    (.step yW a1 (.step FjW a2 (.refl _))) (by omega)
  rcases F_eq arcF minw per (by omega) e (by omega) (by omega) with h | h | h <;> omega

/-- **Hit–head law.** On a cycle `F` of period `g = q + 1` in a q-free `W`, a vertex `y` with
`h ≥ 1` cycle in-neighbours and `c ≥ 1` cycle heads has `h + c ≤ 3`. -/
theorem hit_head (arcF : ∀ n, F (n+1) ∈ W ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + g) = F n) (free : QFree D W q) (hg : g = q + 1) (g3 : 3 ≤ g)
    {y : ℕ} (yW : y ∈ W)
    (h1 : 1 ≤ (((range g).image F).filter (fun c => D c y = true)).card)
    (c1 : 1 ≤ (outN D W y ∩ (range g).image F).card) :
    (((range g).image F).filter (fun c => D c y = true)).card +
      (outN D W y ∩ (range g).image F).card ≤ 3 := by
  classical
  have rel := fun {i j : ℕ} (ig : i < g) (jg : j < g) (a1 : D (F i) y = true)
    (a2 : D y (F j) = true) => two_rel arcF per free hg g3 yW ig jg a1 a2
  have hitE : ∀ c ∈ ((range g).image F).filter (fun c => D c y = true),
      ∃ i, i < g ∧ F i = c ∧ D (F i) y = true := by
    intro c cm
    obtain ⟨cm', arc⟩ := mem_filter.mp cm
    obtain ⟨i, im, rfl⟩ := mem_image.mp cm'
    exact ⟨i, mem_range.mp im, rfl, arc⟩
  have hdE : ∀ w ∈ outN D W y ∩ (range g).image F, ∃ j, j < g ∧ F j = w ∧ D y (F j) = true := by
    intro w wm
    obtain ⟨wo, wC⟩ := mem_inter.mp wm
    obtain ⟨j, jm, rfl⟩ := mem_image.mp wC
    exact ⟨j, mem_range.mp jm, rfl, (mem_outN.mp wo).2⟩
  by_contra hc
  push Not at hc
  rcases (show 2 < (((range g).image F).filter (fun c => D c y = true)).card ∨
      2 < (outN D W y ∩ (range g).image F).card ∨
      (1 < (((range g).image F).filter (fun c => D c y = true)).card ∧
        1 < (outN D W y ∩ (range g).image F).card) by omega) with h | h | ⟨h, h'⟩
  · obtain ⟨c1', c1m, c2', c2m, c3', c3m, n12, n13, n23⟩ := two_lt_card.mp h
    obtain ⟨w, wm⟩ := card_pos.mp (show 0 < (outN D W y ∩ (range g).image F).card by omega)
    obtain ⟨i1, i1g, rfl, a1⟩ := hitE _ c1m
    obtain ⟨i2, i2g, rfl, a2⟩ := hitE _ c2m
    obtain ⟨i3, i3g, rfl, a3⟩ := hitE _ c3m
    obtain ⟨j, jg, rfl, b⟩ := hdE _ wm
    have e12 : i1 ≠ i2 := by rintro rfl; exact n12 rfl
    have e13 : i1 ≠ i3 := by rintro rfl; exact n13 rfl
    have e23 : i2 ≠ i3 := by rintro rfl; exact n23 rfl
    have := rel i1g jg a1 b; have := rel i2g jg a2 b; have := rel i3g jg a3 b
    omega
  · obtain ⟨w1, w1m, w2, w2m, w3, w3m, n12, n13, n23⟩ := two_lt_card.mp h
    obtain ⟨c, cm⟩ := card_pos.mp
      (show 0 < (((range g).image F).filter (fun c => D c y = true)).card by omega)
    obtain ⟨j1, j1g, rfl, b1⟩ := hdE _ w1m
    obtain ⟨j2, j2g, rfl, b2⟩ := hdE _ w2m
    obtain ⟨j3, j3g, rfl, b3⟩ := hdE _ w3m
    obtain ⟨i, ig, rfl, a⟩ := hitE _ cm
    have e12 : j1 ≠ j2 := by rintro rfl; exact n12 rfl
    have e13 : j1 ≠ j3 := by rintro rfl; exact n13 rfl
    have e23 : j2 ≠ j3 := by rintro rfl; exact n23 rfl
    have := rel ig j1g a b1; have := rel ig j2g a b2; have := rel ig j3g a b3
    omega
  · obtain ⟨c1', c1m, c2', c2m, n12⟩ := one_lt_card.mp h
    obtain ⟨w1, w1m, w2, w2m, m12⟩ := one_lt_card.mp h'
    obtain ⟨i1, i1g, rfl, a1⟩ := hitE _ c1m
    obtain ⟨i2, i2g, rfl, a2⟩ := hitE _ c2m
    obtain ⟨j1, j1g, rfl, b1⟩ := hdE _ w1m
    obtain ⟨j2, j2g, rfl, b2⟩ := hdE _ w2m
    have e12 : i1 ≠ i2 := by rintro rfl; exact n12 rfl
    have f12 : j1 ≠ j2 := by rintro rfl; exact m12 rfl
    have := rel i1g j1g a1 b1; have := rel i1g j2g a1 b2
    have := rel i2g j1g a2 b1; have := rel i2g j2g a2 b2
    omega

end H3Win

/-- **Hamiltonian case of local stability.** `A ∪ B` q-free, `5 ≤ r ≤ q`, `|A| = r`, A-heads
`≥ r`, and `B` is the vertex set of a closed walk `F` of length `q + 1`: no arc from `B` to `A`.
Proof: if `F i0 → a0 ∈ A`, then `a0` has `≤ 2` cycle heads, so a set `X` of `≥ r - 2` heads in
`A`; a sink `x` of `G[X]` has `≤ 3` cycle heads (walk of length 2 from `F i0`) and its heads in
`A` avoid `X ∪ {a0}`, so `x` has `≤ 4` heads. -/
theorem ham_noback {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r5 : 5 ≤ r) (rq : r ≤ q) (hA : A.card = r)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    {F : ℕ → ℕ} (arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + (q+1)) = F n) (CB : (range (q+1)).image F = B)
    {i0 a0 : ℕ} (i0g : i0 < q + 1) (a0A : a0 ∈ A) (arc : D (F i0) a0 = true) : False := by
  classical
  have AW : A ⊆ A ∪ B := subset_union_left
  have a0W := AW a0A
  have c0 : (outN D (A ∪ B) a0 ∩ B).card ≤ 2 := by
    have := walk_out_card arcF per free le_rfl i0g (.step a0W arc (.refl a0))
    rw [CB] at this; omega
  have sp0 := outN_split2 (D := D) (A := A) (B := B) a0
  set X := outN D (A ∪ B) a0 ∩ A with hX
  have Xc : r - 2 ≤ X.card := by
    have := degA a0 a0A
    omega
  have XA : X ⊆ A := inter_subset_right
  obtain ⟨x, xX, xs⟩ := exists_sink (free.mono_set (XA.trans AW))
    (card_pos.mp (by omega)) ((card_le_card XA).trans (by omega))
  have xA := XA xX
  have ax : D a0 x = true := (mem_outN.mp (mem_inter.mp xX).1).2
  have cx : (outN D (A ∪ B) x ∩ B).card ≤ 3 := by
    have := walk_out_card arcF per free le_rfl i0g
      (.step a0W arc (.step (AW xA) ax (.refl x)))
    rw [CB] at this; omega
  have a0X : a0 ∉ X := by
    intro h
    exact free a0 1 le_rfl (by omega) (.step a0W (mem_outN.mp (mem_inter.mp h).1).2 (.refl a0))
  have ins : insert a0 X ⊆ A := insert_subset a0A XA
  have sub : outN D (A ∪ B) x ∩ A ⊆ A \ insert a0 X := by
    intro z zm
    obtain ⟨zo, zA⟩ := mem_inter.mp zm
    have xz := (mem_outN.mp zo).2
    refine mem_sdiff.mpr ⟨zA, ?_⟩
    intro h
    rcases mem_insert.mp h with e | h
    · rw [e] at xz
      exact free a0 2 (by omega) (by omega) (.step (AW xA) ax (.step a0W xz (.refl a0)))
    · exact xs z h xz
  have c2 := card_le_card sub
  rw [card_sdiff_of_subset ins, card_insert_of_notMem a0X, hA] at c2
  have := outN_split2 (D := D) (A := A) (B := B) x
  have := degA x xA
  omega

/-- **Three vertices each pointing to one of the other two** close a walk of length 2 or 3. -/
theorem tri_cycle {D : CH.Digraph} {W : Finset ℕ} {q : ℕ} (free : QFree D W q) (q3 : 3 ≤ q)
    {x1 x2 x3 : ℕ} (m1 : x1 ∈ W) (m2 : x2 ∈ W) (m3 : x3 ∈ W)
    (h1 : D x1 x2 = true ∨ D x1 x3 = true) (h2 : D x2 x1 = true ∨ D x2 x3 = true)
    (h3 : D x3 x1 = true ∨ D x3 x2 = true) : False := by
  have two : ∀ a b, a ∈ W → b ∈ W → D a b = true → D b a = true → False :=
    fun a b am bm ab ba => free a 2 (by omega) (by omega) (.step bm ab (.step am ba (.refl a)))
  have three : ∀ a b c, a ∈ W → b ∈ W → c ∈ W → D a b = true → D b c = true → D c a = true →
      False := fun a b c am bm cm ab bc ca =>
    free a 3 (by omega) q3 (.step bm ab (.step cm bc (.step am ca (.refl a))))
  rcases h1 with a | a
  · rcases h2 with b | b
    · exact two _ _ m1 m2 a b
    · rcases h3 with c | c
      · exact three _ _ _ m1 m2 m3 a b c
      · exact two _ _ m2 m3 b c
  · rcases h3 with c | c
    · exact two _ _ m1 m3 a c
    · rcases h2 with b | b
      · exact three _ _ _ m1 m3 m2 a c b
      · exact two _ _ m2 m3 b c

/-- **(★) No shortest cycle through `A`.** `A ∪ B` (disjoint) q-free, `5 ≤ r ≤ q`, `|A| = r`,
`|B| = q + 1`, A-heads `≥ r`, B-heads `≥ 1`: no closed walk `F` of length `q + 1` passes through
`A`.
Proof. Let `C` be the cycle, `O` the other `r` vertices, `m = |A ∩ C| ≥ 1`. Each `a ∈ A ∩ C` has
one cycle head, so it misses at most one vertex of `O`; the miss sets `Mis y` of distinct
`y ∈ O` are disjoint. A vertex of `O` with a walk of length `L` to `C` is hit from `C` at most
`L + 1` times (`in_card`), and hit–head (`hit_head`) gives `h + c ≤ 3`. So a vertex of `A \ C`
hit once misses at most one vertex of `O`, and one hit twice dominates `O`. Three successive
sinks `o1, o2, o3` of `G[O]` miss at least `m - 2, m - 3, m - 4`. Case analysis on an unhit vertex
of `O` and on `|A \ C| ≤ 2` closes every case for `r ≥ 5`. -/
theorem star {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r5 : 5 ≤ r) (rq : r ≤ q) (hA : A.card = r) (hB : B.card = q + 1)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, (outN D (A ∪ B) b).Nonempty)
    {F : ℕ → ℕ} (arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true)
    (per : ∀ n, F (n + (q+1)) = F n) {i0 : ℕ} (i0g : i0 < q + 1) (meet : F i0 ∈ A) : False := by
  classical
  set W := A ∪ B with hW
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < q + 1 → ¬ Walk D W c c ℓ :=
    fun c ℓ h1 h2 w => free c ℓ h1 (by omega) w
  set C := (range (q+1)).image F with hC
  have Ccard : C.card = q + 1 := cycle_card arcF minw per (by omega)
  have memF : ∀ n, F n ∈ W := by
    intro n
    have := (arcF (n + (q+1) - 1)).1
    rwa [show n + (q+1) - 1 + 1 = n + (q+1) by omega, per] at this
  have CW : C ⊆ W := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  have memC : ∀ w, w ∈ C ↔ ∃ j, j < q + 1 ∧ F j = w := by
    intro w; simp [hC, mem_image, mem_range]
  have Wc : W.card = r + (q + 1) := by rw [hW, card_union_of_disjoint disj, hA, hB]
  set O := W \ C with hO
  have Ocard : O.card = r := by
    rw [hO, card_sdiff_of_subset CW, Ccard, Wc]; omega
  have OW : O ⊆ W := sdiff_subset
  have split : ∀ v, (outN D W v).card ≤ (outN D W v ∩ C).card + (outN D W v ∩ O).card := by
    intro v
    have sp : outN D W v ⊆ (outN D W v ∩ C) ∪ (outN D W v ∩ O) := by
      intro w wm
      by_cases h : w ∈ C
      · exact mem_union_left _ (mem_inter.mpr ⟨wm, h⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨wm, mem_sdiff.mpr ⟨(mem_outN.mp wm).1, h⟩⟩)
    exact (card_le_card sp).trans (card_union_le _ _)
  have noloop : ∀ v ∈ W, ¬ D v v = true :=
    fun v vm h => free v 1 le_rfl (by omega) (.step vm h (.refl v))
  have hasHead : ∀ y ∈ W, (outN D W y).Nonempty := by
    intro y ym
    rcases mem_union.mp ym with h | h
    · exact card_pos.mp (by have := degA y h; omega)
    · exact degB y h
  -- `A` on and off the cycle
  set AC := A ∩ C with hAC
  set m := AC.card with hm
  have m1 : 1 ≤ m := card_pos.mpr
    ⟨F i0, mem_inter.mpr ⟨meet, mem_image.mpr ⟨i0, mem_range.mpr i0g, rfl⟩⟩⟩
  have Asplit : m + (A \ C).card = r := by rw [hm, hAC, card_inter_add_card_sdiff, hA]
  have AOsub : A \ C ⊆ O := by
    intro x xm
    obtain ⟨xA, xC⟩ := mem_sdiff.mp xm
    exact mem_sdiff.mpr ⟨mem_union_left _ xA, xC⟩
  -- (P1) a vertex of `A ∩ C` misses at most one vertex of `O`
  have P1 : ∀ a ∈ AC, r - 1 ≤ (outN D W a ∩ O).card := by
    intro a am
    obtain ⟨aA, aC⟩ := mem_inter.mp am
    obtain ⟨i, ig, rfl⟩ := (memC _).mp aC
    have one : outN D W (F i) ∩ C ⊆ {F (i+1)} := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := cyc_out (σ := 0) (subset_refl W) arcF per free (by omega) ig wo wC
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    have := (card_le_card one).trans (card_singleton _).le
    have := split (F i); have := degA _ aA
    omega
  -- hits and misses
  let Hit : ℕ → Finset ℕ := fun y => AC.filter (fun a => D a y = true)
  let Mis : ℕ → Finset ℕ := fun y => AC.filter (fun a => ¬ D a y = true)
  let HitC : ℕ → Finset ℕ := fun y => C.filter (fun c => D c y = true)
  have hmis : ∀ y, (Hit y).card + (Mis y).card = m :=
    fun y => card_filter_add_card_filter_not _
  have hitC : ∀ y, (Hit y).card ≤ (HitC y).card := by
    intro y
    apply card_le_card
    intro a am
    obtain ⟨am', arc⟩ := mem_filter.mp am
    exact mem_filter.mpr ⟨(mem_inter.mp am').2, arc⟩
  have K1 : ∀ y ∈ O, ∀ y' ∈ O, y ≠ y' → Disjoint (Mis y) (Mis y') := by
    intro y ym y' ym' ne
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨aAC, n1⟩ := mem_filter.mp ha
    obtain ⟨-, n2⟩ := mem_filter.mp ha'
    have s : outN D W a ∩ O ⊆ (O.erase y).erase y' := by
      intro z zm
      obtain ⟨zo, zO⟩ := mem_inter.mp zm
      have az := (mem_outN.mp zo).2
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, zO⟩⟩
      · intro e; rw [e] at az; exact n2 az
      · intro e; rw [e] at az; exact n1 az
    have := card_le_card s
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, ym'⟩), card_erase_of_mem ym, Ocard] at this
    have := P1 a aAC
    omega
  have pair : ∀ y ∈ O, ∀ y' ∈ O, y ≠ y' → (Mis y).card + (Mis y').card ≤ m := by
    intro y ym y' ym' ne
    rw [← card_union_of_disjoint (K1 y ym y' ym' ne)]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have tri : ∀ y1 ∈ O, ∀ y2 ∈ O, ∀ y3 ∈ O, y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
      (Mis y1).card + (Mis y2).card + (Mis y3).card ≤ m := by
    intro y1 m1' y2 m2' y3 m3' n12 n13 n23
    rw [← card_union_of_disjoint (K1 y1 m1' y2 m2' n12),
      ← card_union_of_disjoint (disjoint_union_left.mpr
        ⟨K1 y1 m1' y3 m3' n13, K1 y2 m2' y3 m3' n23⟩)]
    exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (filter_subset _ _))
  -- windows
  have hitWalk : ∀ y ∈ W, ∀ t, t < q + 1 → ∀ L, Walk D W y (F t) L → (HitC y).card ≤ L + 1 := by
    intro y yW t tg L wk
    by_cases hL : L + 1 ≤ q + 1
    · have := in_card (σ := 0) (subset_refl W) arcF per minw free (by omega) yW tg wk (by omega)
      exact this.trans (by omega)
    · have : (HitC y).card ≤ C.card := card_le_card (filter_subset _ _)
      omega
  have K3 : ∀ y ∈ W, 1 ≤ (HitC y).card → 1 ≤ (outN D W y ∩ C).card →
      (HitC y).card + (outN D W y ∩ C).card ≤ 3 :=
    fun y yW h c => hit_head arcF per free rfl (by omega) yW h c
  -- vertices of `A` off the cycle
  have Ac : ∀ x ∈ A \ C, 1 ≤ (outN D W x ∩ C).card := by
    intro x xm
    have xO := AOsub xm
    have s : outN D W x ∩ O ⊆ O.erase x := by
      intro z zm
      refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
      intro e; rw [e] at zm
      exact noloop x (OW xO) (mem_outN.mp (mem_inter.mp zm).1).2
    have := card_le_card s
    rw [card_erase_of_mem xO, Ocard] at this
    have := split x; have := degA x (mem_sdiff.mp xm).1
    omega
  have Ahit : ∀ x ∈ A \ C, (HitC x).card ≤ 2 := by
    intro x xm
    by_cases h : 1 ≤ (HitC x).card
    · have := K3 x (OW (AOsub xm)) h (Ac x xm); have := Ac x xm; omega
    · omega
  have Aout1 : ∀ x ∈ A \ C, 1 ≤ (HitC x).card → r - 2 ≤ (outN D W x ∩ O).card := by
    intro x xm h
    have := K3 x (OW (AOsub xm)) h (Ac x xm)
    have := split x; have := degA x (mem_sdiff.mp xm).1
    omega
  have Adom : ∀ x ∈ A \ C, 2 ≤ (HitC x).card → ∀ y ∈ O, y ≠ x → D x y = true := by
    intro x xm h y yO yx
    by_contra hxy
    have xO := AOsub xm
    have K := K3 x (OW xO) (by omega) (Ac x xm)
    have s : outN D W x ∩ O ⊆ (O.erase x).erase y := by
      intro z zm
      obtain ⟨zo, zO⟩ := mem_inter.mp zm
      have xz := (mem_outN.mp zo).2
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, zO⟩⟩
      · intro e; rw [e] at xz; exact hxy xz
      · intro e; rw [e] at xz; exact noloop x (OW xO) xz
    have := card_le_card s
    rw [card_erase_of_mem (mem_erase.mpr ⟨yx, yO⟩), card_erase_of_mem xO, Ocard] at this
    have := split x; have := degA x (mem_sdiff.mp xm).1
    omega
  have Aone : ∀ x ∈ A \ C, 1 ≤ (HitC x).card → ∀ y ∈ O, ∀ y' ∈ O, y ≠ x → y' ≠ x → y ≠ y' →
      D x y = true ∨ D x y' = true := by
    intro x xm h y yO y' yO' yx yx' ne
    by_contra hc
    obtain ⟨hc1, hc2⟩ := not_or.mp hc
    have xO := AOsub xm
    have s : outN D W x ∩ O ⊆ ((O.erase x).erase y).erase y' := by
      intro z zm
      obtain ⟨zo, zO⟩ := mem_inter.mp zm
      have xz := (mem_outN.mp zo).2
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, zO⟩⟩⟩
      · intro e; rw [e] at xz; exact hc2 xz
      · intro e; rw [e] at xz; exact hc1 xz
      · intro e; rw [e] at xz; exact noloop x (OW xO) xz
    have := card_le_card s
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, mem_erase.mpr ⟨yx', yO'⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨yx, yO⟩), card_erase_of_mem xO, Ocard] at this
    have := Aout1 x xm h
    omega
  have K5 : ∀ x1 ∈ A \ C, ∀ x2 ∈ A \ C, ∀ x3 ∈ A \ C, x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      1 ≤ (HitC x1).card → 1 ≤ (HitC x2).card → 1 ≤ (HitC x3).card → False := by
    intro x1 h1 x2 h2 x3 h3 n12 n13 n23 c1 c2 c3
    have o1 := AOsub h1; have o2 := AOsub h2; have o3 := AOsub h3
    exact tri_cycle free (by omega) (OW o1) (OW o2) (OW o3)
      (Aone x1 h1 c1 x2 o2 x3 o3 n12.symm n13.symm n23)
      (Aone x2 h2 c2 x1 o1 x3 o3 n12 n23.symm n13)
      (Aone x3 h3 c3 x1 o1 x2 o2 n13 n23 n12)
  have dom2 : ∀ x ∈ A \ C, ∀ x' ∈ A \ C, x ≠ x' → 2 ≤ (HitC x).card → 2 ≤ (HitC x').card →
      False := by
    intro x xm x' xm' ne h h'
    have a := Adom x xm h x' (AOsub xm') ne.symm
    have b := Adom x' xm' h' x (AOsub xm) ne
    exact free x 2 (by omega) (by omega)
      (.step (OW (AOsub xm')) a (.step (OW (AOsub xm)) b (.refl x)))
  -- three successive sinks of `G[O]`
  have Oq : O.card ≤ q := by omega
  obtain ⟨o1, o1O, s1⟩ := exists_sink (free.mono_set OW) (card_pos.mp (by omega)) Oq
  have O1sub : O.erase o1 ⊆ W := (erase_subset _ _).trans OW
  obtain ⟨o2, o2O1, s2⟩ := exists_sink (free.mono_set O1sub)
    (card_pos.mp (by rw [card_erase_of_mem o1O]; omega))
    ((card_le_card (erase_subset _ _)).trans Oq)
  obtain ⟨o2ne, o2O⟩ := mem_erase.mp o2O1
  have O2sub : (O.erase o1).erase o2 ⊆ W := (erase_subset _ _).trans O1sub
  obtain ⟨o3, o3O2, s3⟩ := exists_sink (free.mono_set O2sub)
    (card_pos.mp (by rw [card_erase_of_mem o2O1, card_erase_of_mem o1O]; omega))
    ((card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans Oq)
  obtain ⟨o3ne2, o3O1⟩ := mem_erase.mp o3O2
  obtain ⟨o3ne1, o3O⟩ := mem_erase.mp o3O1
  have head1 : ∀ w ∈ outN D W o1, w ∈ C := by
    intro w wo
    by_contra wC
    exact s1 w (mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩) (mem_outN.mp wo).2
  have head2 : ∀ w ∈ outN D W o2, w ∈ C ∨ w = o1 := by
    intro w wo
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    exact s2 w (mem_erase.mpr ⟨h2, mem_sdiff.mpr ⟨(mem_outN.mp wo).1, h1⟩⟩) (mem_outN.mp wo).2
  have head3 : ∀ w ∈ outN D W o3, w ∈ C ∨ w = o1 ∨ w = o2 := by
    intro w wo
    by_contra h
    obtain ⟨h1, h23⟩ := not_or.mp h
    obtain ⟨h2, h3⟩ := not_or.mp h23
    exact s3 w (mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, mem_sdiff.mpr ⟨(mem_outN.mp wo).1, h1⟩⟩⟩)
      (mem_outN.mp wo).2
  have walk1 : ∃ t, t < q + 1 ∧ Walk D W o1 (F t) 1 := by
    obtain ⟨w, wo⟩ := hasHead o1 (OW o1O)
    obtain ⟨t, tg, e⟩ := (memC w).mp (head1 w wo)
    rw [← e] at wo
    exact ⟨t, tg, .step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)⟩
  have walk2 : ∃ t L, t < q + 1 ∧ L ≤ 2 ∧ Walk D W o2 (F t) L := by
    obtain ⟨w, wo⟩ := hasHead o2 (OW o2O)
    rcases head2 w wo with h | e
    · obtain ⟨t, tg, e⟩ := (memC w).mp h
      rw [← e] at wo
      exact ⟨t, 1, tg, by omega, .step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)⟩
    · rw [e] at wo
      obtain ⟨t, tg, wk⟩ := walk1
      exact ⟨t, 2, tg, le_rfl, .step (mem_outN.mp wo).1 (mem_outN.mp wo).2 wk⟩
  have walk3 : ∃ t L, t < q + 1 ∧ L ≤ 3 ∧ Walk D W o3 (F t) L := by
    obtain ⟨w, wo⟩ := hasHead o3 (OW o3O)
    rcases head3 w wo with h | e | e
    · obtain ⟨t, tg, e⟩ := (memC w).mp h
      rw [← e] at wo
      exact ⟨t, 1, tg, by omega, .step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)⟩
    · rw [e] at wo
      obtain ⟨t, tg, wk⟩ := walk1
      exact ⟨t, 2, tg, by omega, .step (mem_outN.mp wo).1 (mem_outN.mp wo).2 wk⟩
    · rw [e] at wo
      obtain ⟨t, L, tg, hL, wk⟩ := walk2
      exact ⟨t, L + 1, tg, by omega, .step (mem_outN.mp wo).1 (mem_outN.mp wo).2 wk⟩
  have hit1 : (HitC o1).card ≤ 2 := by
    obtain ⟨t, tg, wk⟩ := walk1
    have := hitWalk o1 (OW o1O) t tg 1 wk; omega
  have hit2 : (HitC o2).card ≤ 3 := by
    obtain ⟨t, L, tg, hL, wk⟩ := walk2
    have := hitWalk o2 (OW o2O) t tg L wk; omega
  have hit3 : (HitC o3).card ≤ 4 := by
    obtain ⟨t, L, tg, hL, wk⟩ := walk3
    have := hitWalk o3 (OW o3O) t tg L wk; omega
  have M1 := hmis o1; have M2 := hmis o2; have H1 := hitC o1; have H2 := hitC o2
  by_cases hU : ∃ w ∈ O, (Hit w).card = 0
  · -- an unhit vertex `w`: every other vertex of `O` is hit by all of `A ∩ C`
    obtain ⟨w, wO, hw⟩ := hU
    have allHit : ∀ y ∈ O, y ≠ w → (Hit y).card = m := by
      intro y yO ne
      have := pair w wO y yO ne.symm; have := hmis w; have := hmis y
      omega
    have m3 : m ≤ 3 := by
      by_cases e : o1 = w
      · have := allHit o2 o2O (by rw [← e]; exact o2ne)
        omega
      · have := allHit o1 o1O e
        omega
    have Sc : (A \ C).card - 1 ≤ ((A \ C).erase w).card := pred_card_le_card_erase
    have hS : ∀ x ∈ (A \ C).erase w, m ≤ (HitC x).card := by
      intro x xm
      obtain ⟨xw, xAC⟩ := mem_erase.mp xm
      have := allHit x (AOsub xAC) xw; have := hitC x
      omega
    have m2 : m ≤ 2 := by
      obtain ⟨x, xm⟩ := card_pos.mp (show 0 < ((A \ C).erase w).card by omega)
      have := hS x xm; have := Ahit x (mem_erase.mp xm).2
      omega
    rcases (show m = 1 ∨ m = 2 by omega) with e | e
    · obtain ⟨x1, h1, x2, h2, x3, h3, n12, n13, n23⟩ :=
        two_lt_card.mp (show 2 < ((A \ C).erase w).card by omega)
      exact K5 x1 (mem_erase.mp h1).2 x2 (mem_erase.mp h2).2 x3 (mem_erase.mp h3).2 n12 n13 n23
        (by have := hS x1 h1; omega) (by have := hS x2 h2; omega) (by have := hS x3 h3; omega)
    · obtain ⟨x1, h1, x2, h2, n12⟩ := one_lt_card.mp (show 1 < ((A \ C).erase w).card by omega)
      exact dom2 x1 (mem_erase.mp h1).2 x2 (mem_erase.mp h2).2 n12
        (by have := hS x1 h1; omega) (by have := hS x2 h2; omega)
  · -- every vertex of `O` is hit from `A ∩ C`
    have hitO : ∀ y ∈ O, 1 ≤ (HitC y).card := by
      intro y yO
      by_contra h
      exact hU ⟨y, yO, by have := hitC y; omega⟩
    have o1A : o1 ∉ A := by
      intro h
      have s : outN D W o1 ⊆ outN D W o1 ∩ C := fun w wo => mem_inter.mpr ⟨wo, head1 w wo⟩
      have c := card_le_card s
      have := degA o1 h
      have := K3 o1 (OW o1O) (hitO o1 o1O) (by omega)
      omega
    have o2A : o2 ∉ A := by
      intro h
      have s : outN D W o2 ∩ O ⊆ {o1} := by
        intro w wm
        rcases head2 w (mem_inter.mp wm).1 with h' | h'
        · exact absurd h' (mem_sdiff.mp (mem_inter.mp wm).2).2
        · exact mem_singleton.mpr h'
      have := (card_le_card s).trans (card_singleton _).le
      have := split o2; have := degA o2 h
      by_cases c : 1 ≤ (outN D W o2 ∩ C).card
      · have := K3 o2 (OW o2O) (hitO o2 o2O) c; omega
      · omega
    have AC2 : (A \ C).card ≤ 2 := by
      by_contra hc
      obtain ⟨x1, h1, x2, h2, x3, h3, n12, n13, n23⟩ :=
        two_lt_card.mp (show 2 < (A \ C).card by omega)
      exact K5 x1 h1 x2 h2 x3 h3 n12 n13 n23 (hitO x1 (AOsub h1)) (hitO x2 (AOsub h2))
        (hitO x3 (AOsub h3))
    rcases (show (A \ C).card = 0 ∨ (A \ C).card = 1 ∨ (A \ C).card = 2 by omega) with e | e | e
    · have := tri o1 o1O o2 o2O o3 o3O (Ne.symm o2ne) (Ne.symm o3ne1) (Ne.symm o3ne2)
      have := hmis o3; have := hitC o3
      omega
    · obtain ⟨x, hx⟩ := card_eq_one.mp e
      have xm : x ∈ A \ C := by rw [hx]; exact mem_singleton_self x
      have x1 : o1 ≠ x := fun h => o1A (h ▸ (mem_sdiff.mp xm).1)
      have x2 : o2 ≠ x := fun h => o2A (h ▸ (mem_sdiff.mp xm).1)
      have := tri o1 o1O o2 o2O x (AOsub xm) (Ne.symm o2ne) x1 x2
      have := hmis x; have := hitC x; have := Ahit x xm
      omega
    · obtain ⟨x, x', ne, hx⟩ := card_eq_two.mp e
      have xm : x ∈ A \ C := by rw [hx]; simp
      have xm' : x' ∈ A \ C := by rw [hx]; simp
      have x1 : o1 ≠ x := fun h => o1A (h ▸ (mem_sdiff.mp xm).1)
      have x1' : o1 ≠ x' := fun h => o1A (h ▸ (mem_sdiff.mp xm').1)
      have := hmis x; have := hitC x; have := Ahit x xm
      have := hmis x'; have := hitC x'; have := Ahit x' xm'
      have := tri o1 o1O x (AOsub xm) x' (AOsub xm') x1 x1' ne
      by_cases d : 2 ≤ (HitC x).card
      · by_cases d' : 2 ≤ (HitC x').card
        · exact dom2 x xm x' xm' ne d d'
        · omega
      · omega

/-- **Local stability.** `A ∪ B` (disjoint) q-free, `5 ≤ r ≤ q`, `|A| = r`, `|B| = q + 1`, every
`a ∈ A` with `≥ r` heads and every `b ∈ B` with a head in `A ∪ B`: no arc goes from `B` to `A`.
Proof: if `A ∪ B` is `(q+1)`-free, `local_cv` at `q + 1` is contradicted. Otherwise a closed
walk of length `q + 1` is a cycle; through `A` it contradicts `star`, inside `B` it is all of
`B` and `ham_noback` applies. -/
theorem stab_local {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r5 : 5 ≤ r) (rq : r ≤ q) (hA : A.card = r) (hB : B.card = q + 1)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, (outN D (A ∪ B) b).Nonempty) :
    ∀ b ∈ B, ∀ a ∈ A, ¬ D b a = true := by
  classical
  intro b bB a aA arc
  by_cases fq : QFree D (A ∪ B) (q + 1)
  · exact local_cv disj fq (by omega) (by omega) hA (by omega) degA degB
  · obtain ⟨c, ℓ, l1, lq, wc⟩ : ∃ c ℓ, 1 ≤ ℓ ∧ ℓ ≤ q + 1 ∧ Walk D (A ∪ B) c c ℓ := by
      by_contra h
      push Not at h
      exact fq (fun c ℓ h1 h2 w => h c ℓ h1 h2 w)
    have lq' : ℓ = q + 1 := by
      by_contra h
      exact free c ℓ l1 (by omega) wc
    subst lq'
    obtain ⟨F, -, per, arcF⟩ := periodic_of_closed (by omega) wc
    have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < q + 1 → ¬ Walk D (A ∪ B) c c ℓ :=
      fun c ℓ h1 h2 w => free c ℓ h1 (by omega) w
    by_cases hm : ∃ i, i < q + 1 ∧ F i ∈ A
    · obtain ⟨i, ig, iA⟩ := hm
      exact star disj free r5 rq hA hB degA degB arcF per ig iA
    · have memF : ∀ n, F n ∈ A ∪ B := by
        intro n
        have := (arcF (n + (q+1) - 1)).1
        rwa [show n + (q+1) - 1 + 1 = n + (q+1) by omega, per] at this
      have CB' : (range (q+1)).image F ⊆ B := by
        intro w wm
        obtain ⟨n, nm, rfl⟩ := mem_image.mp wm
        rcases mem_union.mp (memF n) with h | h
        · exact (hm ⟨n, mem_range.mp nm, h⟩).elim
        · exact h
      have CB : (range (q+1)).image F = B :=
        eq_of_subset_of_card_le CB' (by rw [cycle_card arcF minw per (by omega), hB])
      have bC : b ∈ (range (q+1)).image F := CB ▸ bB
      obtain ⟨i0, i0m, rfl⟩ := mem_image.mp bC
      exact ham_noback disj free r5 rq hA degA arcF per CB (mem_range.mp i0m) aA arc

/-- **H3 at the shortest diagonal survivor, no `keep`.** BFS layers from `u`: `|L 1| = r`,
`|L 2| = q + 1`, `|L 3| + 1 ≤ r` (the profile `(r, r+1, r-1)` at `q = r`), `5 ≤ r ≤ q`,
out-degree `≥ r` on `L 1 … L 3`, heads of `L i` in `L 0 … L (i+1)`, `L 1`/`L 2` and `L 2`/`L 3`
disjoint, `V` q-free. Then some `z ∈ L 3` has all its heads in `L 4`, so `r ≤ |L 4|`.
Proof: `stab_local` on `(L 1, L 2)` removes the back arcs of `L 2`; `nw_local` gives the
Hamiltonian `L 2` with full fans into `L 3`; an arc `z → a ∈ L 1` closes `z → a → b → z`
through a head `b ∈ L 2` of `a`; `nw_floor` finishes. -/
theorem nw_floor3 {D : CH.Digraph} {V : Finset ℕ} {q r u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r5 : 5 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 3 → ∀ x ∈ L i, Walk D V u x i)
    (h1 : (L 1).card = r) (h2 : (L 2).card = q + 1) (h3 : (L 3).card + 1 ≤ r)
    (quota : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (d12 : Disjoint (L 1) (L 2)) (d23 : Disjoint (L 2) (L 3)) (ne : (L 3).Nonempty) :
    ∃ z ∈ L 3, outN D V z ⊆ L 4 ∧ r ≤ (L 4).card := by
  classical
  have noRoot : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, ∀ y ∈ outN D V v, y ∉ L 0 := by
    intro i i1 i3 v vm y ym y0
    have e := walk_zero (depth 0 (by omega) y y0)
    have wk := depth i i3 v vm
    rw [e] at wk
    exact free y (i+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)
  have W12 : L 1 ∪ L 2 ⊆ V := union_subset (sub 1) (sub 2)
  have W23 : L 2 ∪ L 3 ⊆ V := union_subset (sub 2) (sub 3)
  have degA : ∀ a ∈ L 1, r ≤ (outN D (L 1 ∪ L 2) a).card := by
    intro a am
    refine (quota 1 le_rfl (by omega) a am).trans (card_le_card ?_)
    intro y ym
    obtain ⟨j, jle, yj⟩ := step 1 le_rfl (by omega) a am y ym
    have j0 : j ≠ 0 := by
      intro e; rw [e] at yj; exact noRoot 1 le_rfl (by omega) a am y ym yj
    refine mem_outN.mpr ⟨?_, (mem_outN.mp ym).2⟩
    rcases (show j = 1 ∨ j = 2 by omega) with e | e
    · rw [e] at yj; exact mem_union_left _ yj
    · rw [e] at yj; exact mem_union_right _ yj
  have degB : ∀ b ∈ L 2, (outN D (L 1 ∪ L 2) b).Nonempty := by
    intro b bm
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have sub3 : outN D V b ⊆ L 3 := by
      intro y ym
      obtain ⟨j, jle, yj⟩ := step 2 (by omega) (by omega) b bm y ym
      have j0 : j ≠ 0 := by
        intro e; rw [e] at yj; exact noRoot 2 (by omega) (by omega) b bm y ym yj
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with e | e | e
      · rw [e] at yj
        have : y ∈ outN D (L 1 ∪ L 2) b :=
          mem_outN.mpr ⟨mem_union_left _ yj, (mem_outN.mp ym).2⟩
        rw [hne] at this; simp at this
      · rw [e] at yj
        have : y ∈ outN D (L 1 ∪ L 2) b :=
          mem_outN.mpr ⟨mem_union_right _ yj, (mem_outN.mp ym).2⟩
        rw [hne] at this; simp at this
      · rw [e] at yj; exact yj
    have := (quota 2 (by omega) (by omega) b bm).trans (card_le_card sub3)
    omega
  have S1 := stab_local d12 (free.mono_set W12) r5 rq h1 h2 degA degB
  have keepP : ∀ v ∈ L 2, outN D V v ⊆ L 2 ∪ L 3 := by
    intro v vm y ym
    obtain ⟨j, jle, yj⟩ := step 2 (by omega) (by omega) v vm y ym
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with e | e | e | e
    · rw [e] at yj; exact absurd yj (noRoot 2 (by omega) (by omega) v vm y ym)
    · rw [e] at yj; exact absurd (mem_outN.mp ym).2 (S1 v vm y yj)
    · rw [e] at yj; exact mem_union_left _ yj
    · rw [e] at yj; exact mem_union_right _ yj
  obtain ⟨fan, -⟩ := nw_local (r := r) d23 (free.mono_set W23) (by omega) h2 h3 (by
    intro p pP
    refine (quota 2 (by omega) (by omega) p pP).trans (card_le_card ?_)
    intro y ym
    exact mem_outN.mpr ⟨keepP p pP ym, (mem_outN.mp ym).2⟩)
  have keepN : ∀ v ∈ L 3, outN D V v ⊆ L 2 ∪ L 3 ∪ L 4 := by
    intro z zm y ym
    obtain ⟨j, jle, yj⟩ := step 3 (by omega) le_rfl z zm y ym
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with e | e | e | e | e
    · rw [e] at yj; exact absurd yj (noRoot 3 (by omega) le_rfl z zm y ym)
    · rw [e] at yj
      exfalso
      have sp := outN_split2 (D := D) (A := L 1) (B := L 2) y
      have c1 : (outN D (L 1 ∪ L 2) y ∩ L 1).card ≤ r - 1 := by
        have s1 : outN D (L 1 ∪ L 2) y ∩ L 1 ⊆ (L 1).erase y := by
          intro w wm
          refine mem_erase.mpr ⟨?_, (mem_inter.mp wm).2⟩
          intro e'; rw [e'] at wm
          exact free y 1 le_rfl (by omega)
            (.step (sub 1 yj) (mem_outN.mp (mem_inter.mp wm).1).2 (.refl y))
        have := card_le_card s1
        rw [card_erase_of_mem yj, h1] at this
        exact this
      have dy := degA y yj
      obtain ⟨b, bm⟩ : (outN D (L 1 ∪ L 2) y ∩ L 2).Nonempty := card_pos.mp (by omega)
      have yb := (mem_outN.mp (mem_inter.mp bm).1).2
      have bL := (mem_inter.mp bm).2
      have bz := (mem_outN.mp (fan b bL zm)).2
      exact free z 3 (by omega) (by omega) (.step (sub 1 yj) (mem_outN.mp ym).2
        (.step (sub 2 bL) yb (.step (sub 3 zm) bz (.refl z))))
    · rw [e] at yj; exact mem_union_left _ (mem_union_left _ yj)
    · rw [e] at yj; exact mem_union_left _ (mem_union_right _ yj)
    · rw [e] at yj; exact mem_union_right _ yj
  exact nw_floor (k := 3) L free sub (by omega) h2 h3 (by omega) d23 (by
      intro v vm
      rcases mem_union.mp vm with h | h
      · exact quota 2 (by omega) (by omega) v h
      · exact quota 3 (by omega) le_rfl v h) keepP keepN ne

/-- Payment form: `r ≤ |L 4| + E_3` with `E_3 = 0` at the profile `(r, q + 1, ≤ r - 1)`. -/
theorem nw_floor3_payment {D : CH.Digraph} {V : Finset ℕ} {q r u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r5 : 5 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 3 → ∀ x ∈ L i, Walk D V u x i)
    (h1 : (L 1).card = r) (h2 : (L 2).card = q + 1) (h3 : (L 3).card + 1 ≤ r)
    (quota : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (d12 : Disjoint (L 1) (L 2)) (d23 : Disjoint (L 2) (L 3)) (ne : (L 3).Nonempty) :
    r ≤ (L 4).card := by
  obtain ⟨_, _, _, h⟩ := nw_floor3 L free sub r5 rq depth h1 h2 h3 quota step d12 d23 ne
  exact h

/-! ## H3a, part 2: the clean-vertex core over a wide inner layer (claude, 30 Nov) -/

/-- **Short local lemma.** `A ∪ B` (disjoint, nonempty) q-free, every `a ∈ A` with `≥ r` heads
and every `b ∈ B` with a head in `A ∪ B`, `|B| ≤ q`, `|A| + |B| + 1 ≤ q + r`: impossible.
Proof: a shortest cycle has length `g ≥ q + 1 > |B|`, so it meets `A`; that vertex has one head on
the cycle and `≥ r - 1` off it, so `|A ∪ B| ≥ g + r - 1 ≥ q + r`. -/
theorem lc_short {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (q1 : 1 ≤ q) (r1 : 1 ≤ r) (hB : B.card ≤ q)
    (hW : A.card + B.card + 1 ≤ q + r) (hne : (A ∪ B).Nonempty)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, (outN D (A ∪ B) b).Nonempty) : False := by
  classical
  have hWc : (A ∪ B).card = A.card + B.card := card_union_of_disjoint disj
  have nosink : ∀ v ∈ A ∪ B, ∃ z ∈ A ∪ B, D v z = true := by
    intro v vm
    rcases mem_union.mp vm with h | h
    · obtain ⟨z, zm⟩ := card_pos.mp (by have := degA v h; omega : 0 < (outN D (A ∪ B) v).card)
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
    · obtain ⟨z, zm⟩ := degB v h
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g := by
    by_contra hno
    have fr : QFree D (A ∪ B) (A ∪ B).card := fun a ℓ h1 _ w => hno ⟨ℓ, a, h1, w⟩
    obtain ⟨t, tm, ht⟩ := exists_sink fr hne le_rfl
    obtain ⟨z, zm, hz⟩ := nosink t tm
    exact ht z zm hz
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk D (A ∪ B) c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) wc
  obtain ⟨F, -, per, arcF⟩ := periodic_of_closed (by omega) wc
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  set C := (range g).image F with hC
  have Ccard : C.card = g := cycle_card arcF minw per (by omega)
  have memF : ∀ n, F n ∈ A ∪ B := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have CW : C ⊆ A ∪ B := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  obtain ⟨i, ig, iA⟩ : ∃ i, i < g ∧ F i ∈ A := by
    by_contra h
    push Not at h
    have : C ⊆ B := by
      intro w wm
      obtain ⟨n, nm, rfl⟩ := mem_image.mp wm
      rcases mem_union.mp (memF n) with h1 | h1
      · exact absurd h1 (h n (mem_range.mp nm))
      · exact h1
    have := card_le_card this
    omega
  have one : outN D (A ∪ B) (F i) ∩ C ⊆ {F (i + 1)} := by
    intro w wm
    obtain ⟨wo, wC⟩ := mem_inter.mp wm
    obtain ⟨j, jm, rfl⟩ := mem_image.mp wC
    obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig ⟨j, mem_range.mp jm, rfl⟩
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)) le_rfl
    obtain rfl : d = 1 := by omega
    exact mem_singleton.mpr e.symm
  have c1 := (card_le_card one).trans (card_singleton _).le
  have off : outN D (A ∪ B) (F i) \ C ⊆ (A ∪ B) \ C := by
    intro w wm
    obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
    exact mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩
  have c2 := card_le_card off
  rw [card_sdiff_of_subset CW, Ccard, hWc] at c2
  have sp := card_inter_add_card_sdiff (outN D (A ∪ B) (F i)) C
  have := degA _ iA
  have := card_le_card CW
  rw [Ccard] at this
  omega

/-- **Clean vertex over a wide inner layer (local core).** `P` (`r ≤ |P| ≤ q`) and `N`
(`1 ≤ |N| ≤ r`) disjoint in a q-free `V`, `3 ≤ r`; a set `T ⊆ P` ("tails") such that every
other vertex of `P` has `≥ r` heads, all in `P ∪ N`; no arc from `P ∪ N` into `T`; every head
of a vertex of `N` lies in `P ∪ N ∪ Top`. Then some `z ∈ N` has all its heads in `Top`.
Proof: `T = ∅`: `local_cv` with `A` an `r`-subset of `P`. `T ≠ ∅`: `lc_short` on `(P \ T, N)`. -/
theorem cv_inner_core {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} {P N T Top : Finset ℕ}
    (disj : Disjoint P N) (free : QFree D V q) (PV : P ⊆ V) (NV : N ⊆ V) (r3 : 3 ≤ r)
    (hPr : r ≤ P.card) (hPq : P.card ≤ q) (hN : N.card ≤ r) (TP : T ⊆ P)
    (quotaP : ∀ p ∈ P, p ∉ T → r ≤ (outN D V p).card)
    (keepP : ∀ p ∈ P, p ∉ T → outN D V p ⊆ P ∪ N)
    (noT : ∀ x ∈ P ∪ N, ∀ s ∈ T, ¬ D x s = true)
    (keepN : ∀ z ∈ N, outN D V z ⊆ P ∪ N ∪ Top) (ne : N.Nonempty) :
    ∃ z ∈ N, outN D V z ⊆ Top := by
  classical
  by_contra hno
  push Not at hno
  have Nhead : ∀ z ∈ N, ∃ y ∈ outN D V z, y ∈ P ∪ N := by
    intro z zm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (hno z zm)
    rcases mem_union.mp (keepN z zm ym) with h | h
    · exact ⟨y, ym, h⟩
    · exact absurd h yn
  have WV : P ∪ N ⊆ V := union_subset PV NV
  by_cases hT : T = ∅
  · subst hT
    obtain ⟨A, AP, hA⟩ := exists_subset_card_eq hPr
    set B := (P \ A) ∪ N with hB
    have AB : Disjoint A B := by
      rw [hB, disjoint_union_right]
      exact ⟨disjoint_sdiff, disj.mono_left AP⟩
    have WE : A ∪ B = P ∪ N := by
      rw [hB, ← union_assoc, union_sdiff_of_subset AP]
    have nT : ∀ p, p ∉ (∅ : Finset ℕ) := fun p => by simp
    have degW : ∀ p ∈ P, r ≤ (outN D (A ∪ B) p).card := by
      intro p pP
      refine (quotaP p pP (nT p)).trans (card_le_card ?_)
      intro y ym
      exact mem_outN.mpr ⟨WE ▸ keepP p pP (nT p) ym, (mem_outN.mp ym).2⟩
    refine local_cv AB (WE ▸ free.mono_set WV) r3 (by omega) hA ?_
      (fun a am => degW a (AP am)) ?_
    · rw [hB]
      refine (card_union_le _ _).trans ?_
      rw [card_sdiff_of_subset AP, hA]
      omega
    · intro b bm
      rcases mem_union.mp bm with h | h
      · exact card_pos.mp (by have := degW b (mem_sdiff.mp h).1; omega)
      · obtain ⟨y, ym, yW⟩ := Nhead b h
        exact ⟨y, mem_outN.mpr ⟨WE ▸ yW, (mem_outN.mp ym).2⟩⟩
  · obtain ⟨s, sT⟩ := nonempty_iff_ne_empty.mpr hT
    set A := P \ T with hA
    have AN : Disjoint A N := disj.mono_left sdiff_subset
    have AW : A ∪ N ⊆ V := union_subset (sdiff_subset.trans PV) NV
    have inW : ∀ x ∈ P ∪ N, ∀ y ∈ outN D V x, y ∈ P ∪ N → y ∈ A ∪ N := by
      intro x xm y ym yW
      rcases mem_union.mp yW with h | h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun yT => noT x xm y yT (mem_outN.mp ym).2⟩)
      · exact mem_union_right _ h
    refine lc_short (q := q) (r := r) AN (free.mono_set AW) (by omega) (by omega) (hN.trans (hPr.trans hPq)) ?_
      (by obtain ⟨z, zm⟩ := ne; exact ⟨z, mem_union_right _ zm⟩) ?_ ?_
    · have : A.card + 1 ≤ P.card := by
        rw [hA, card_sdiff_of_subset TP]
        have := card_pos.mpr ⟨s, sT⟩
        have := card_le_card TP
        omega
      omega
    · intro a am
      obtain ⟨aP, aT⟩ := mem_sdiff.mp am
      refine (quotaP a aP aT).trans (card_le_card ?_)
      intro y ym
      exact mem_outN.mpr ⟨inW a (mem_union_left _ aP) y ym (keepP a aP aT ym),
        (mem_outN.mp ym).2⟩
    · intro z zm
      obtain ⟨y, ym, yW⟩ := Nhead z zm
      exact ⟨y, mem_outN.mpr ⟨inW z (mem_union_right _ zm) y ym yW, (mem_outN.mp ym).2⟩⟩


/-! ## Law S, part 1: one wide layer of excess one (claude, 30 Nov)

Setting `WideH`: flat `L 1 … L (k-2)` (width `r`), `|L (k-1)| = r + 1`, `|L k| ≤ r`, out-degree
`≥ r` on `L 1 … L k`, heads of `L i` in `L 0 … L (i+1)`, BFS depth walks and predecessors on
`L (k-1)`, `L k`, `3 ≤ r`, `r + 1 ≤ q`, `3 ≤ k ≤ r`. -/

/-- Ranked walks climb. -/
theorem walk_rank {D : CH.Digraph} {X : Finset ℕ} {h : ℕ → ℕ}
    (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) :
    ∀ {x y n : ℕ}, Walk D X x y n → x ∈ X → (above h X y).card + n ≤ (above h X x).card := by
  classical
  intro x y n w
  induction w with
  | refl a => intro _; simp
  | @step a b c k hb hab _ ih =>
    intro ha
    have h1 := ih hb
    have lt0 := hr a ha b hb hab
    have sub : above h X b ⊆ (above h X a).erase b := by
      intro z zm
      obtain ⟨zX, lt⟩ := mem_filter.mp zm
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨zX, lt0.trans lt⟩⟩
      rintro rfl; omega
    have bm : b ∈ above h X a := mem_filter.mpr ⟨hb, lt0⟩
    have := card_le_card sub
    rw [card_erase_of_mem bm] at this
    have := card_pos.mpr ⟨b, bm⟩
    omega

/-- Vertices of `P` reached from `w` by a walk inside `P`. -/
noncomputable def Rch (D : CH.Digraph) (P : Finset ℕ) (w : ℕ) : Finset ℕ := by
  classical exact P.filter (fun v => ∃ n, Walk D P w v n)

section RchSec
variable {D : CH.Digraph} {P : Finset ℕ} {w : ℕ}

theorem mem_Rch {v : ℕ} : v ∈ Rch D P w ↔ v ∈ P ∧ ∃ n, Walk D P w v n := by
  classical
  unfold Rch
  exact mem_filter

theorem Rch_sub : Rch D P w ⊆ P := fun _ hv => (mem_Rch.mp hv).1

theorem Rch_closed {v x : ℕ} (hv : v ∈ Rch D P w) (xP : x ∈ P) (arc : D v x = true) :
    x ∈ Rch D P w := by
  obtain ⟨-, n, wk⟩ := mem_Rch.mp hv
  exact mem_Rch.mpr ⟨xP, n+1, wk.snoc xP arc⟩

theorem Rch_self (wP : w ∈ P) : w ∈ Rch D P w := mem_Rch.mpr ⟨wP, 0, .refl w⟩

theorem Rch_short {h : ℕ → ℕ} (hr : ∀ x ∈ P, ∀ y ∈ P, D x y = true → h x < h y) (wP : w ∈ P)
    {v : ℕ} (hv : v ∈ Rch D P w) : ∃ n, n + 1 ≤ P.card ∧ Walk D P w v n := by
  obtain ⟨-, n, wk⟩ := mem_Rch.mp hv
  have := walk_rank hr wk wP
  have := above_card_lt (h := h) wP
  exact ⟨n, by omega, wk⟩

theorem Rch_sink {V : Finset ℕ} {h : ℕ → ℕ} (PV : P ⊆ V)
    (hr : ∀ x ∈ P, ∀ y ∈ P, D x y = true → h x < h y) (wP : w ∈ P) :
    ∃ s ∈ Rch D P w, Near D V w ((Rch D P w).card - 1) s ∧ ∀ x ∈ P, ¬ D s x = true := by
  have RV : Rch D P w ⊆ V := Rch_sub.trans PV
  have hrR : ∀ x ∈ Rch D P w, ∀ y ∈ Rch D P w, D x y = true → h x < h y :=
    fun x xm y ym arc => hr x (Rch_sub xm) y (Rch_sub ym) arc
  have wR := Rch_self (D := D) wP
  have := above_card_lt (h := h) wR
  obtain ⟨s, sm, ns, sk⟩ := descend_sink RV hrR ((Rch D P w).card - 1) w wR 0
    ⟨0, le_rfl, .refl w⟩ (by omega)
  exact ⟨s, sm, by simpa using ns, fun x xP arc => sk x (Rch_closed sm xP arc) arc⟩

end RchSec

structure WideH (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  rq : r + 1 ≤ q
  k3 : 3 ≤ k
  kr : k ≤ r
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r
  wide : (L (k-1)).card = r + 1
  narrow : (L k).card ≤ r
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  predW : ∀ c ∈ L (k-1), ∃ v ∈ L (k-2), D v c = true
  predN : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true
  disj : Disjoint (L (k-1)) (L k)

namespace WideH
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem noRoot (H : WideH D V L q r k u) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  have := H.kr; have := H.rq
  exact H.free y (i+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)

/-- **The flat prefix is forward-closed** (slack `≥ 1`): a lowest tail `v ∈ L i` with back head
`y ∈ L j` is reached from `y` within `r` (`far_low`), closing a walk of length `≤ r + 1`. -/
theorem keep (H : WideH D V L q r k u) :
    ∀ i, 1 ≤ i → i ≤ k - 2 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro i1 ik v vm y ym
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  obtain ⟨j, jle, yj⟩ := H.step i i1 (by omega) v vm y ym
  by_cases hj : j = i ∨ j = i + 1
  · rcases hj with e | e
    · rw [e] at yj; exact mem_union_left _ yj
    · rw [e] at yj; exact mem_union_right _ yj
  exfalso
  have j0 : j ≠ 0 := by
    intro e; rw [e] at yj; exact H.noRoot i1 (by omega) vm ym yj
  have ji : j < i := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (i+1-2)) (H.free.mono_set (H.sub _))
    (by rw [H.size (i+1-2) (by omega) (by omega)]; omega)
  have vm' : v ∈ L (i + 1 - 1) := by rwa [show i + 1 - 1 = i by omega]
  obtain ⟨w, wm, nw, lw⟩ := far_low (k := i+1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i' a b => H.size i' (by omega) (by omega))
    (fun i' a b => H.quota i' (by omega) (by omega))
    (fun i' a b => IH i' (by omega) (by omega) (by omega))
    h0 hr yj vm' (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free v (n+1) (by omega) (by omega) (.step (H.sub j yj) (mem_outN.mp ym).2 wk))
  have hY : ∀ x ∈ L (i+1-2), outN D V x ⊆ L (i+1-2) ∪ L i := by
    intro x xm
    have := IH (i+1-2) (by omega) (by omega) (by omega) x xm
    rwa [show i + 1 - 2 + 1 = i by omega] at this
  have z0 : (outN D V w ∩ L (i+1-2)).card = 0 := by
    have := Y_in_le hr (V := V) wm; omega
  exact nw (Y_fan0 hY (H.quota _ (by omega) (by omega)) (H.size i i1 (by omega)) wm z0 v vm)

/-- **Reach into the wide layer.** `y ∈ L j` (`j ≤ k - 2`), `E` containing a vertex `p'` of
`L (k-1)` with a predecessor in `L (k-2)`, and no vertex of `L (k-2)` reached from `y` within
`r - 1` points into `E`. Then `|L (k-1) \ E| ≥ r` and `y` reaches all of `L (k-1) \ E` within
`r - 1`. -/
theorem rw_reach (H : WideH D V L q r k u) {y j : ℕ} (j1 : 1 ≤ j) (jk : j ≤ k - 2)
    (ym : y ∈ L j) (E : Finset ℕ) {v' p' : ℕ} (v'm : v' ∈ L (k-2)) (p'E : p' ∈ E)
    (p'W : p' ∈ L (k-1)) (arc : D v' p' = true)
    (nop : ∀ v ∈ L (k-2), ∀ n, n ≤ r - 1 → Walk D V y v n → ∀ e ∈ E, ¬ D v e = true) :
    r ≤ (L (k-1) \ E).card ∧ ∀ x ∈ L (k-1), x ∉ E → Near D V y (r-1) x := by
  classical
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  have hP := H.size (k-2) (by omega) le_rfl
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set (H.sub _)) (by omega)
  have v'far : ∀ n, n ≤ r - 1 → ¬ Walk D V y v' n :=
    fun n hn wk => nop v' v'm n hn wk p' p'E arc
  obtain ⟨s, sm, ns, sk⟩ : ∃ s ∈ L (k-2), Near D V y (r-2) s ∧
      ∀ x ∈ L (k-2), ¬ D s x = true := by
    rcases eq_or_lt_of_le jk with e | lt
    · rw [e] at ym
      have v'R : v' ∉ Rch D (L (k-2)) y := by
        intro hv
        obtain ⟨n, hn, wk⟩ := Rch_short hr ym hv
        exact v'far n (by omega) (wk.mono (H.sub _))
      have Rc : (Rch D (L (k-2)) y).card + 1 ≤ r := by
        have : Rch D (L (k-2)) y ⊆ (L (k-2)).erase v' := fun x xm =>
          mem_erase.mpr ⟨fun ex => v'R (ex ▸ xm), Rch_sub xm⟩
        have := card_le_card this
        rw [card_erase_of_mem v'm, hP] at this
        have := card_pos.mpr ⟨y, Rch_self (D := D) ym⟩
        omega
      obtain ⟨s, sm, ns, sk⟩ := Rch_sink (H.sub (k-2)) hr ym
      exact ⟨s, Rch_sub sm, ns.mono (by omega), sk⟩
    · have e1 : k - 1 - 1 = k - 2 := by omega
      have rr := rigid_reach (k := k-1) (j := j) L H.free H.sub (by omega) (by omega) (by omega)
        (by omega) (fun i a b => H.size i (by omega) (by omega))
        (fun i a b => H.quota i (by omega) (by omega))
        (fun i a b => H.keep i (by omega) (by omega)) ym (by rw [e1]; exact v'm)
        (fun ⟨n, hn, wk⟩ => v'far n hn wk)
      rw [e1] at rr
      have Ene : ((L (k-2)).erase v').Nonempty := by
        rw [← card_pos, card_erase_of_mem v'm, hP]; omega
      obtain ⟨s, sm, sk⟩ := top_sink (D := D) (h := h)
        (fun x xm y ym arc => hr x (mem_of_mem_erase xm) y (mem_of_mem_erase ym) arc) Ene
      obtain ⟨n, hn, wk⟩ := rr s (mem_of_mem_erase sm) (ne_of_mem_erase sm)
      refine ⟨s, mem_of_mem_erase sm, ⟨n, by omega, wk⟩, fun x xm arc => ?_⟩
      by_cases ex : x = v'
      · rw [ex] at arc
        exact v'far (n+1) (by omega) (wk.snoc (H.sub _ v'm) arc)
      · exact sk x (mem_erase.mpr ⟨ex, xm⟩) arc
  obtain ⟨n0, hn0, wk0⟩ := ns
  have keepS : outN D V s ⊆ L (k-1) \ E := by
    intro x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact mem_sdiff.mpr ⟨h1, fun xE => nop s sm n0 (by omega) wk0 x xE (mem_outN.mp xm).2⟩
  have qs := H.quota (k-2) (by omega) (by omega) s sm
  have small : (L (k-1) \ E).card ≤ r := by
    have : L (k-1) \ E ⊆ (L (k-1)).erase p' := fun x xm =>
      mem_erase.mpr ⟨fun ex => (mem_sdiff.mp xm).2 (ex ▸ p'E), (mem_sdiff.mp xm).1⟩
    have := card_le_card this
    rw [card_erase_of_mem p'W, H.wide] at this
    omega
  have eq := eq_of_subset_of_card_le keepS (small.trans qs)
  refine ⟨qs.trans (card_le_card keepS), fun x xm xE => ?_⟩
  have : x ∈ outN D V s := by rw [eq]; exact mem_sdiff.mpr ⟨xm, xE⟩
  exact ⟨n0 + 1, by omega, wk0.snoc (mem_outN.mp this).1 (mem_outN.mp this).2⟩

/-- A tail of `L (k-1)` has a back head in `L 1 … L (k-2)`. -/
theorem tail_head (H : WideH D V L q r k u) {c : ℕ} (cm : c ∈ L (k-1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j ≤ k - 2 ∧ w ∈ L j := by
  have k3 := H.k3
  obtain ⟨w, wo, wn⟩ := not_subset.mp ct
  obtain ⟨j, jle, wj⟩ := H.step (k-1) (by omega) (by omega) c cm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at wj; exact absurd wj (H.noRoot (i := k-1) (by omega) (by omega) cm wo)
    · exact e
  · by_contra hc
    rcases (show j = k - 1 ∨ j = k by omega) with e | e
    · rw [e] at wj; exact wn (mem_union_left _ wj)
    · rw [e] at wj; exact wn (mem_union_right _ wj)

/-- **F1 (slack `≥ 2`)**: no arc from `L (k-1) ∪ L k` into a tail of `L (k-1)`. -/
theorem noIntoTail (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {c x : ℕ} (cm : c ∈ L (k-1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) (xm : x ∈ L (k-1) ∪ L k) (arc : D x c = true) :
    False := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have cV := H.sub _ cm
  have cw := (mem_outN.mp wo).2
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  obtain ⟨-, reach⟩ := H.rw_reach j1 jk wj {c} v'm (mem_singleton_self c) cm v'c (by
    intro v vm n hn wk e eE ve
    rw [mem_singleton.mp eE] at ve
    exact H.free c (n+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV ve)))
  rcases mem_union.mp xm with xW | xN
  · have xc : x ≠ c := by
      rintro rfl; exact H.free x 1 le_rfl (by omega) (.step cV arc (.refl x))
    obtain ⟨m, hm, wk⟩ := reach x xW (by simpa using xc)
    exact H.free c (m+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV arc))
  · obtain ⟨x', x'W, x'x⟩ := H.predN x xN
    have xV := H.sub _ xN
    have x'c : x' ≠ c := by
      rintro rfl
      exact H.free x' 2 (by omega) (by omega) (.step xV x'x (.step cV arc (.refl x')))
    obtain ⟨m, hm, wk⟩ := reach x' x'W (by simpa using x'c)
    exact H.free c (m+1+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 cw ((wk.snoc xV x'x).snoc cV arc))

/-- **Back heads one layer down (slack `≥ 2`)**: every back head of a vertex of `L (k-1)` lies in
`L (k-2)` (`far_low` with `N = r` reaches every vertex of `L (k-2)`, the predecessor included). -/
theorem tail_back (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {c w j : ℕ} (cm : c ∈ L (k-1))
    (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jk : j ≤ k - 2) (wj : w ∈ L j) : j = k - 2 := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  by_contra hj
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  have e1 : k - 1 - 1 = k - 2 := by omega
  have e2 : k - 1 - 2 = k - 3 := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (k-1-2)) (H.free.mono_set (H.sub _))
    (by rw [e2, H.size (k-3) (by omega) (by omega)]; omega)
  obtain ⟨x, xm, nx, lx⟩ := far_low (k := k-1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i a b => H.size i (by omega) (by omega))
    (fun i a b => H.quota i (by omega) (by omega))
    (fun i a b => H.keep i (by omega) (by omega))
    h0 hr wj (by rw [e1]; exact v'm) (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free c (n+1+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) v'c)))
  have hY : ∀ y ∈ L (k-1-2), outN D V y ⊆ L (k-1-2) ∪ L (k-2) := by
    intro y ym
    rw [e2] at ym ⊢
    have := H.keep (k-3) (by omega) (by omega) y ym
    rwa [show k - 3 + 1 = k - 2 by omega] at this
  have z0 : (outN D V x ∩ L (k-1-2)).card = 0 := by
    have := Y_in_le hr (V := V) xm; omega
  exact nx (Y_fan0 hY (fun y ym => H.quota (k-1-2) (by omega) (by omega) y ym)
    (H.size (k-2) (by omega) le_rfl) xm z0 v' v'm)

/-- A tail's back head lies in `L (k-2)` (slack `≥ 2`). -/
theorem tail_headP (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {c : ℕ} (cm : c ∈ L (k-1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) : ∃ w ∈ outN D V c, w ∈ L (k-2) := by
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have := H.tail_back q2 cm wo j1 jk wj
  rw [this] at wj
  exact ⟨w, wo, wj⟩

/-- **At most one tail (slack `≥ 2`).** The in-layer reach sets of the two back heads are
disjoint (a common sink would miss both tails), so the two sinks are reached within `r - 2`
together, and each points to the other tail: a closed walk of length `≤ r + 2`. -/
theorem tail_unique (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {c1 c2 : ℕ}
    (c1m : c1 ∈ L (k-1)) (c2m : c2 ∈ L (k-1))
    (t1 : ¬ outN D V c1 ⊆ L (k-1) ∪ L k) (t2 : ¬ outN D V c2 ⊆ L (k-1) ∪ L k) : c1 = c2 := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  by_contra ne
  obtain ⟨w1, w1o, w1P⟩ := H.tail_headP q2 c1m t1
  obtain ⟨w2, w2o, w2P⟩ := H.tail_headP q2 c2m t2
  have hP := H.size (k-2) (by omega) le_rfl
  have PV := H.sub (k-2)
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set PV) (by omega)
  have miss : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∀ v ∈ Rch D (L (k-2)) w, ¬ D v c = true := by
    intro c w cm wo wP v vm vc
    obtain ⟨n, hn, wk⟩ := Rch_short hr wP vm
    exact H.free c (n+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.mono PV).snoc (H.sub _ cm) vc))
  have headW : ∀ s ∈ L (k-2), (∀ x ∈ L (k-2), ¬ D s x = true) → outN D V s ⊆ L (k-1) := by
    intro s sm sk x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact h1
  have disjR : Disjoint (Rch D (L (k-2)) w1) (Rch D (L (k-2)) w2) := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have Xne := nonempty_iff_ne_empty.mpr hne
    obtain ⟨σ, σm, σk⟩ := top_sink (D := D) (h := h)
      (fun x xm y ym arc => hr x (Rch_sub (mem_inter.mp xm).1) y
        (Rch_sub (mem_inter.mp ym).1) arc) Xne
    obtain ⟨σ1, σ2⟩ := mem_inter.mp σm
    have σP := Rch_sub σ1
    have sub2 : outN D V σ ⊆ ((L (k-1)).erase c1).erase c2 := by
      intro x xm
      have xW := headW σ σP (fun x xP arc => σk x (mem_inter.mpr
        ⟨Rch_closed σ1 xP arc, Rch_closed σ2 xP arc⟩) arc) xm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, xW⟩⟩
      · rintro rfl; exact miss c2m w2o w2P σ σ2 (mem_outN.mp xm).2
      · rintro rfl; exact miss c1m w1o w1P σ σ1 (mem_outN.mp xm).2
    have := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, c2m⟩), card_erase_of_mem c1m,
      H.wide] at this
    have := H.quota (k-2) (by omega) (by omega) σ σP
    omega
  have sumR : (Rch D (L (k-2)) w1).card + (Rch D (L (k-2)) w2).card ≤ r := by
    rw [← card_union_of_disjoint disjR, ← hP]
    exact card_le_card (union_subset Rch_sub Rch_sub)
  have pos1 := card_pos.mpr ⟨w1, Rch_self (D := D) w1P⟩
  have pos2 := card_pos.mpr ⟨w2, Rch_self (D := D) w2P⟩
  have fanS : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∃ s ∈ L (k-2), Near D V w ((Rch D (L (k-2)) w).card - 1) s ∧
        ∀ x ∈ L (k-1), x ≠ c → D s x = true := by
    intro c w cm wo wP
    obtain ⟨s, sm, ns, sk⟩ := Rch_sink PV hr wP
    refine ⟨s, Rch_sub sm, ns, ?_⟩
    have s1 : outN D V s ⊆ (L (k-1)).erase c := by
      intro x xm
      refine mem_erase.mpr ⟨?_, headW s (Rch_sub sm) sk xm⟩
      rintro rfl; exact miss cm wo wP s sm (mem_outN.mp xm).2
    have qs := H.quota (k-2) (by omega) (by omega) s (Rch_sub sm)
    have eq := eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem cm, H.wide]; omega)
    intro x xm xc
    have : x ∈ outN D V s := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
    exact (mem_outN.mp this).2
  obtain ⟨s1, -, ⟨m1, hm1, wk1⟩, f1⟩ := fanS c1m w1o w1P
  obtain ⟨s2, -, ⟨m2, hm2, wk2⟩, f2⟩ := fanS c2m w2o w2P
  have a12 := f1 c2 c2m (Ne.symm ne)
  have a21 := f2 c1 c1m ne
  have W12 : Walk D V w1 w2 (m1 + 1 + 1) :=
    (wk1.snoc (H.sub _ c2m) a12).snoc (mem_outN.mp w2o).1 (mem_outN.mp w2o).2
  have W21 : Walk D V w2 c1 (m2 + 1) := wk2.snoc (H.sub _ c1m) a21
  exact H.free c1 (m1 + 1 + 1 + (m2 + 1) + 1) (by omega) (by omega)
    (.step (mem_outN.mp w1o).1 (mem_outN.mp w1o).2 (W12.append W21))

/-- **F2 (slack `≥ 2`)**: no vertex of `L k` has a head in `L 1 … L (k-2)`. -/
theorem noDeepN (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {z y j : ℕ} (zm : z ∈ L k)
    (yo : y ∈ outN D V z) (j1 : 1 ≤ j) (jk : j ≤ k - 2) (yj : y ∈ L j) : False := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  have zy := (mem_outN.mp yo).2
  have yV := (mem_outN.mp yo).1
  have zV := H.sub _ zm
  obtain ⟨p', p'W, p'z⟩ := H.predN z zm
  have p'E : p' ∈ (L (k-1)).filter (fun e => D e z = true) := mem_filter.mpr ⟨p'W, p'z⟩
  obtain ⟨v', v'm, v'p⟩ := H.predW p' p'W
  have closeE : ∀ x n, Walk D V y x n → n ≤ r - 1 →
      ∀ e ∈ (L (k-1)).filter (fun e => D e z = true), ¬ D x e = true := by
    intro x n wk hn e eE xe
    have ez := (mem_filter.mp eE).2
    exact H.free z (n+1+1+1) (by omega) (by omega)
      (.step yV zy ((wk.snoc (H.sub _ (mem_filter.mp eE).1) xe).snoc zV ez))
  obtain ⟨big, reach⟩ := H.rw_reach j1 jk yj _ v'm p'E p'W v'p
    (fun v _ n hn wk e eE ve => closeE v n wk hn e eE ve)
  set E := (L (k-1)).filter (fun e => D e z = true) with hE
  set A := (L (k-1) \ E).filter (fun x => outN D V x ⊆ L (k-1) ∪ L k) with hA
  have Ane : A.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : (L (k-1) \ E).card ≤ 1 := by
      rw [card_le_one]
      intro a am b bm
      have ta : ¬ outN D V a ⊆ L (k-1) ∪ L k := fun hh => by
        have : a ∈ A := mem_filter.mpr ⟨am, hh⟩
        rw [hne] at this; simp at this
      have tb : ¬ outN D V b ⊆ L (k-1) ∪ L k := fun hh => by
        have : b ∈ A := mem_filter.mpr ⟨bm, hh⟩
        rw [hne] at this; simp at this
      exact H.tail_unique q2 (mem_sdiff.mp am).1 (mem_sdiff.mp bm).1 ta tb
    omega
  have AW : A ⊆ L (k-1) := fun x xm => (mem_sdiff.mp (mem_filter.mp xm).1).1
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-1)) (H.free.mono_set (H.sub _))
    (by rw [H.wide]; have := H.rq; omega)
  obtain ⟨t, tm, tk⟩ := top_sink (D := D) (h := h)
    (fun x xm y ym arc => hr x (AW xm) y (AW ym) arc) Ane
  obtain ⟨tWE, tkeep⟩ := mem_filter.mp tm
  obtain ⟨tW, tE⟩ := mem_sdiff.mp tWE
  obtain ⟨m, hm, wk⟩ := reach t tW tE
  have heads : outN D V t ⊆ (L k).erase z := by
    intro x xm
    have tx := (mem_outN.mp xm).2
    rcases mem_union.mp (tkeep xm) with xW | xN
    · exfalso
      by_cases xE : x ∈ E
      · exact closeE t m wk hm x xE tx
      · by_cases xt : outN D V x ⊆ L (k-1) ∪ L k
        · exact tk x (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xW, xE⟩, xt⟩) tx
        · exact H.noIntoTail q2 xW xt (mem_union_left _ tW) tx
    · refine mem_erase.mpr ⟨?_, xN⟩
      rintro rfl; exact tE (mem_filter.mpr ⟨tW, tx⟩)
  have := card_le_card heads
  rw [card_erase_of_mem zm] at this
  have := H.quota (k-1) (by omega) (by omega) t tW
  have := H.narrow
  omega

end WideH

/-- **Law S, first case (one wide layer of excess one, slack `≥ 2`).** Flat `L 1 … L (k-2)`,
`|L (k-1)| = r + 1`, `|L k| ≤ r`, `r + 2 ≤ q`, `3 ≤ k ≤ r`, BFS hypotheses (`WideH`): some
`z ∈ L k` has all heads in `L (k+1)`, so `r ≤ |L (k+1)|`. -/
theorem lawS_one {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ r ≤ (L (k+1)).card := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  obtain ⟨z, zm, hz⟩ := cv_inner_core (D := D) (V := V) (q := q) (r := r) (P := L (k-1))
    (N := L k) (T := (L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k))
    (Top := L (k+1)) H.disj H.free (H.sub _) (H.sub _) H.r3 (by rw [H.wide]; omega)
    (by rw [H.wide]; omega) H.narrow (filter_subset _ _)
    (fun p pm _ => H.quota (k-1) (by omega) (by omega) p pm)
    (fun p pm pT => by
      by_contra hc
      exact pT (mem_filter.mpr ⟨pm, hc⟩))
    (fun x xm s sT arc => H.noIntoTail q2 (mem_filter.mp sT).1 (mem_filter.mp sT).2 xm arc)
    (by
      intro z zm y yo
      obtain ⟨j, jle, yj⟩ := H.step k (by omega) le_rfl z zm y yo
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e] at yj; exact absurd yj (H.noRoot (by omega) le_rfl zm yo)
      by_cases jk : j ≤ k - 2
      · exact (H.noDeepN q2 zm yo e jk yj).elim
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with e' | e' | e'
      · rw [e'] at yj; exact mem_union_left _ (mem_union_left _ yj)
      · rw [e'] at yj; exact mem_union_left _ (mem_union_right _ yj)
      · rw [e'] at yj; exact mem_union_right _ yj)
    ne
  exact ⟨z, zm, hz, (H.quota k (by omega) le_rfl z zm).trans (card_le_card hz)⟩


/-! ## Law S, part 2: the layered far bound (claude, 30 Nov)

Fix a target `x ∈ L k` and a start `y` with no walk `y ⇝ x` of length `≤ β`. Let `Y ⊆ L (k-1)`
be closed (heads in `Y ∪ L k`). A vertex of `Y` reached early has many `Y`-vertices above it
(`far_base`); so a vertex of `L (k-2)` reached early has few heads in `L (k-1)` and many in its
own layer; and recursively down the flat forward-closed prefix (`far_level`). Three steps of
in-layer descent from `y` then overflow the layer of `y` (`far_contra`). -/

/-- If every vertex of a nonempty `S ⊆ X` has at least `m` vertices of `X` above it,
then `|S| + m ≤ |X|`. -/
theorem above_count {h : ℕ → ℕ} {X S : Finset ℕ} {m : ℕ} (SX : S ⊆ X) (ne : S.Nonempty)
    (hS : ∀ w ∈ S, m ≤ (above h X w).card) : S.card + m ≤ X.card := by
  classical
  obtain ⟨w0, w0S, hw0⟩ := exists_max_image S h ne
  have dj : Disjoint S (above h X w0) := by
    rw [disjoint_left]
    intro w wS wa
    have h1 := (mem_filter.mp wa).2
    have h2 := hw0 w wS
    omega
  have sub : S ∪ above h X w0 ⊆ X := union_subset SX (filter_subset _ _)
  have c := card_le_card sub
  rw [card_union_of_disjoint dj] at c
  have := hS w0 w0S
  omega

/-- **Base of the far bound.** `Y` closed (heads in `Y ∪ N`), out-degree `≥ r` on `Y`,
`|N| ≤ r`, `x ∈ N` not reached from `y` within `β`: a vertex of `Y` reached within `m < β`
has at least `β - m` vertices of `Y` above it. -/
theorem far_base {D : CH.Digraph} {V Y N : Finset ℕ} {r β y x : ℕ} {hY : ℕ → ℕ}
    (hr : ∀ a ∈ Y, ∀ b ∈ Y, D a b = true → hY a < hY b)
    (Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ N) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hN : N.card ≤ r) (xN : x ∈ N) (far : ¬ Near D V y β x) :
    ∀ c, ∀ w ∈ Y, ∀ m, Near D V y m w → m + c + 1 = β → c + 1 ≤ (above hY Y w).card := by
  classical
  have pos : ∀ w ∈ Y, ∀ m, Near D V y m w → m + 1 ≤ β → (outN D V w ∩ Y).Nonempty := by
    intro w wY m nw hm
    have nx : x ∉ outN D V w := fun hx => far ((nw.next hx).mono hm)
    have sp : outN D V w ⊆ (outN D V w ∩ Y) ∪ N.erase x := by
      intro z zm
      rcases mem_union.mp (Ycl w wY zm) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e => nx (e ▸ zm), h⟩)
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V w ∩ Y) (N.erase x)
    have c3 := card_erase_of_mem xN
    have := qY w wY
    have := card_pos.mpr ⟨x, xN⟩
    exact card_pos.mp (by omega)
  intro c
  induction c with
  | zero =>
    intro w wY m nw hm
    have := Y_in_le hr (V := V) wY
    have := card_pos.mpr (pos w wY m nw (by omega))
    omega
  | succ c ih =>
    intro w wY m nw hm
    obtain ⟨w', w'Y, nw', -, le⟩ := Y_descend hr wY nw (pos w wY m nw (by omega))
    have := ih w' w'Y (m+1) nw' (by omega)
    have := card_pos.mpr (pos w wY m nw (by omega))
    omega

/-- **Layered far bound.** Flat forward-closed `L 1 … L (k-2)` (width `r`, out-degree `≥ r`,
ranks `h ℓ`), `|L (k-1)| = r + a`, `Y ⊆ L (k-1)` closed with `β ≤ |Y| + 1`, `|L k| ≤ r`,
`x ∈ L k` not reached from `y` within `β`. A vertex `v ∈ L ℓ` (`ℓ + i = k - 2`) reached
within `n` has at least `β - n - i - 1 - a` heads in its own layer. -/
theorem far_level {D : CH.Digraph} {V Y : Finset ℕ} {L : ℕ → Finset ℕ} {r k a β y x : ℕ}
    {hY : ℕ → ℕ} (h : ℕ → ℕ → ℕ)
    (hr : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ u ∈ L ℓ, ∀ w ∈ L ℓ, D u w = true → h ℓ u < h ℓ w)
    (hrY : ∀ u ∈ Y, ∀ w ∈ Y, D u w = true → hY u < hY w)
    (size : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → (L ℓ).card = r)
    (quota : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, r ≤ (outN D V v).card)
    (keep : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, outN D V v ⊆ L ℓ ∪ L (ℓ+1))
    (YW : Y ⊆ L (k-1)) (hW : (L (k-1)).card = r + a) (Ybig : β ≤ Y.card + 1)
    (Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ L k) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hN : (L k).card ≤ r) (xN : x ∈ L k) (far : ¬ Near D V y β x) (k3 : 3 ≤ k) (βr : β ≤ r) :
    ∀ i ℓ, ℓ + i = k - 2 → 1 ≤ ℓ → ∀ v ∈ L ℓ, ∀ n, Near D V y n v →
      β - n - i - 1 - a ≤ (outN D V v ∩ L ℓ).card := by
  classical
  have base := far_base hrY Ycl qY hN xN far
  intro i
  induction i with
  | zero =>
    intro ℓ hl l1 v vm n nv
    have hl' : ℓ = k - 2 := by omega
    subst hl'
    by_cases hb : n + 2 ≤ β
    swap
    · omega
    set S := outN D V v ∩ Y with hS
    have Sbig : S.card + (β - n - 1) ≤ Y.card := by
      rcases S.eq_empty_or_nonempty with e | ne
      · rw [e, card_empty]; omega
      · refine above_count (h := hY) inter_subset_right ne ?_
        intro w wm
        have := base (β - n - 2) w (mem_inter.mp wm).2 (n+1) (nv.next (mem_inter.mp wm).1)
          (by omega)
        omega
    set F := (L (k-1)).filter (fun c => c ∉ Y) with hF
    have sp : outN D V v ⊆ (outN D V v ∩ L (k-2)) ∪ (S ∪ F) := by
      intro z zm
      have := keep (k-2) (by omega) le_rfl v vm zm
      rw [show k - 2 + 1 = k - 1 by omega] at this
      rcases mem_union.mp this with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · by_cases zY : z ∈ Y
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨zm, zY⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h1, zY⟩))
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V v ∩ L (k-2)) (S ∪ F)
    have c3 := card_union_le S F
    have split : ((L (k-1)).filter (fun c => c ∈ Y)).card + F.card = (L (k-1)).card :=
      card_filter_add_card_filter_not _
    have fY : (L (k-1)).filter (fun c => c ∈ Y) = Y := by
      ext c; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨YW h, h⟩⟩
    rw [fY] at split
    have := quota (k-2) (by omega) le_rfl v vm
    omega
  | succ i ih =>
    intro ℓ hl l1 v vm n nv
    have hℓ1 : ℓ + 1 + i = k - 2 := by omega
    set S := outN D V v ∩ L (ℓ+1) with hS
    have hs1 := size (ℓ+1) (by omega) (by omega)
    have Sbig : S.card + (β - n - i - 2 - a) ≤ r := by
      rcases S.eq_empty_or_nonempty with e | ne
      · rw [e, card_empty]
        omega
      · rw [← hs1]
        refine above_count (h := h (ℓ+1)) inter_subset_right ne ?_
        intro w wm
        have b := ih (ℓ+1) hℓ1 (by omega) w (mem_inter.mp wm).2 (n+1)
          (nv.next (mem_inter.mp wm).1)
        have := Y_in_le (hr (ℓ+1) (by omega) (by omega)) (V := V) (mem_inter.mp wm).2
        omega
    have sp : outN D V v ⊆ (outN D V v ∩ L ℓ) ∪ S := by
      intro z zm
      rcases mem_union.mp (keep ℓ l1 (by omega) v vm zm) with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨zm, h1⟩)
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V v ∩ L ℓ) S
    have := quota ℓ l1 (by omega) v vm
    omega

/-- **Far contradiction.** Under the hypotheses of `far_level`, a start `y ∈ L j`
(`1 ≤ j ≤ k - 2`) with `C = β - (k - 2 - j) - 1 - a` and `r + 3 ≤ 3 C` is impossible:
three in-layer descents from `y` need more than `r` vertices in `L j`. -/
theorem far_contra {D : CH.Digraph} {V Y : Finset ℕ} {L : ℕ → Finset ℕ} {r k a β y x j : ℕ}
    {hY : ℕ → ℕ} (h : ℕ → ℕ → ℕ)
    (hr : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ u ∈ L ℓ, ∀ w ∈ L ℓ, D u w = true → h ℓ u < h ℓ w)
    (hrY : ∀ u ∈ Y, ∀ w ∈ Y, D u w = true → hY u < hY w)
    (size : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → (L ℓ).card = r)
    (quota : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, r ≤ (outN D V v).card)
    (keep : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, outN D V v ⊆ L ℓ ∪ L (ℓ+1))
    (YW : Y ⊆ L (k-1)) (hW : (L (k-1)).card = r + a) (Ybig : β ≤ Y.card + 1)
    (Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ L k) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hN : (L k).card ≤ r) (xN : x ∈ L k) (far : ¬ Near D V y β x) (k3 : 3 ≤ k) (βr : β ≤ r)
    (j1 : 1 ≤ j) (jk : j ≤ k - 2) (yj : y ∈ L j)
    (big : r + 3 ≤ 3 * (β - (k - 2 - j) - 1 - a)) : False := by
  classical
  have lv := far_level h hr hrY size quota keep YW hW Ybig Ycl qY hN xN far k3 βr
    (k - 2 - j) j (by omega) j1
  have hrj := hr j j1 jk
  have c0 := lv y yj 0 ⟨0, le_rfl, .refl y⟩
  obtain ⟨s1, s1m, n1, -, le1⟩ := Y_descend hrj yj ⟨0, le_rfl, .refl y⟩
    (card_pos.mp (show 0 < (outN D V y ∩ L j).card by omega))
  have c1 := lv s1 s1m 1 n1
  obtain ⟨s2, s2m, n2, -, le2⟩ := Y_descend hrj s1m n1
    (card_pos.mp (show 0 < (outN D V s1 ∩ L j).card by omega))
  have c2 := lv s2 s2m 2 n2
  have a2 := Y_in_le hrj (V := V) s2m
  have top := above_card_lt (h := h j) yj
  rw [size j j1 jk] at top
  omega

/-! ## Law S, part 3: one wide layer at slack one (claude, 30 Nov) -/

namespace WideH
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **F1 inside the wide layer (slack `≥ 1`)**: no arc from `L (k-1)` into a tail. -/
theorem noIntoTailW (H : WideH D V L q r k u) {c x : ℕ} (cm : c ∈ L (k-1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) (xW : x ∈ L (k-1)) (arc : D x c = true) :
    False := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3; have rq := H.rq
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have cV := H.sub _ cm
  have cw := (mem_outN.mp wo).2
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  obtain ⟨-, reach⟩ := H.rw_reach j1 jk wj {c} v'm (mem_singleton_self c) cm v'c (by
    intro v vm n hn wk e eE ve
    rw [mem_singleton.mp eE] at ve
    exact H.free c (n+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV ve)))
  have xc : x ≠ c := by
    rintro rfl; exact H.free x 1 le_rfl (by omega) (.step cV arc (.refl x))
  obtain ⟨m, hm, wk⟩ := reach x xW (by simpa using xc)
  exact H.free c (m+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV arc))

end WideH

/-- **Law S at one wide layer of excess one, any slack `q ≥ r + 1`, with at most two tails.**
`WideH` (flat `L 1 … L (k-2)`, `|L (k-1)| = r + 1`, `|L k| ≤ r`, `r + 1 ≤ q`), `3 k + 3 ≤ 2 r`,
at most two vertices of `L (k-1)` with a head below `L (k-1)`: some `z ∈ L k` has all heads in
`L (k+1)`, so `r ≤ |L (k+1)|`.
F1 (no arc from `L (k-1) ∪ L k` into a tail) and F2 (no head of `L k` below `L (k-1)`) come
from `far_contra` with `β = r - 1` (start: the tail's back head) and `β = r` (start: the deep
head); `cv_inner_core` finishes. -/
theorem lawS_a1_two {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : WideH D V L q r k u) (hk : 3 * k + 3 ≤ 2 * r)
    (tails : ((L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k)).card ≤ 2)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ r ≤ (L (k+1)).card := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3; have rq := H.rq
  set Y := (L (k-1)).filter (fun c => outN D V c ⊆ L (k-1) ∪ L k) with hYdef
  have split : Y.card + ((L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k)).card
      = (L (k-1)).card := card_filter_add_card_filter_not _
  rw [H.wide] at split
  have YW : Y ⊆ L (k-1) := filter_subset _ _
  have Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ L k := by
    intro v vY z zm
    obtain ⟨vW, vk⟩ := mem_filter.mp vY
    rcases mem_union.mp (vk zm) with h1 | h1
    · refine mem_union_left _ (mem_filter.mpr ⟨h1, ?_⟩)
      by_contra hc
      exact H.noIntoTailW h1 hc vW (mem_outN.mp zm).2
    · exact mem_union_right _ h1
  have qY : ∀ v ∈ Y, r ≤ (outN D V v).card :=
    fun v vY => H.quota (k-1) (by omega) (by omega) v (YW vY)
  obtain ⟨hY, hrY⟩ := exists_rank (D := D) Y (H.free.mono_set ((YW).trans (H.sub _)))
    (by have := card_le_card YW; rw [H.wide] at this; omega)
  have ranks : ∀ ℓ, ∃ g : ℕ → ℕ, 1 ≤ ℓ → ℓ ≤ k - 2 →
      ∀ a ∈ L ℓ, ∀ b ∈ L ℓ, D a b = true → g a < g b := by
    intro ℓ
    by_cases hl : 1 ≤ ℓ ∧ ℓ ≤ k - 2
    · obtain ⟨g, hg⟩ := exists_rank (D := D) (L ℓ) (H.free.mono_set (H.sub _))
        (by rw [H.size ℓ hl.1 hl.2]; omega)
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨id, fun a b => absurd ⟨a, b⟩ hl⟩
  choose h hh using ranks
  have size : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → (L ℓ).card = r := H.size
  have quota : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, r ≤ (outN D V v).card :=
    fun ℓ a b => H.quota ℓ a (by omega)
  have keep := H.keep
  have hN := H.narrow
  -- F2: no deep head
  have F2 : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j ≤ k - 2 → y ∈ L j → False := by
    intro z zm y yo j j1 jk yj
    have far : ¬ Near D V y r z := by
      rintro ⟨m, hm, wk⟩
      exact H.free z (m+1) (by omega) (by omega)
        (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk)
    exact far_contra (a := 1) (β := r) h hh hrY size quota keep YW H.wide (by omega) Ycl qY hN
      zm far k3 le_rfl j1 jk yj (by omega)
  -- F1 for vertices of L k
  have F1N : ∀ x ∈ L k, ∀ c ∈ L (k-1), ¬ outN D V c ⊆ L (k-1) ∪ L k → D x c = true → False := by
    intro x xm c cm ct arc
    obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
    have far : ¬ Near D V w (r-1) x := by
      rintro ⟨m, hm, wk⟩
      exact H.free c (m+1+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) arc))
    exact far_contra (a := 1) (β := r - 1) h hh hrY size quota keep YW H.wide (by omega) Ycl qY
      hN xm far k3 (by omega) j1 jk wj (by omega)
  obtain ⟨z, zm, hz⟩ := cv_inner_core (D := D) (V := V) (q := q) (r := r) (P := L (k-1))
    (N := L k) (T := (L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k))
    (Top := L (k+1)) H.disj H.free (H.sub _) (H.sub _) H.r3 (by rw [H.wide]; omega)
    (by rw [H.wide]; omega) H.narrow (filter_subset _ _)
    (fun p pm _ => H.quota (k-1) (by omega) (by omega) p pm)
    (fun p pm pT => by
      by_contra hc
      exact pT (mem_filter.mpr ⟨pm, hc⟩))
    (fun x xm s sT arc => by
      rcases mem_union.mp xm with xW | xN
      · exact H.noIntoTailW (mem_filter.mp sT).1 (mem_filter.mp sT).2 xW arc
      · exact F1N x xN s (mem_filter.mp sT).1 (mem_filter.mp sT).2 arc)
    (by
      intro z zm y yo
      obtain ⟨j, jle, yj⟩ := H.step k (by omega) le_rfl z zm y yo
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e] at yj; exact absurd yj (H.noRoot (by omega) le_rfl zm yo)
      by_cases jk : j ≤ k - 2
      · exact (F2 z zm y yo j e jk yj).elim
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with e' | e' | e'
      · rw [e'] at yj; exact mem_union_left _ (mem_union_left _ yj)
      · rw [e'] at yj; exact mem_union_left _ (mem_union_right _ yj)
      · rw [e'] at yj; exact mem_union_right _ yj)
    ne
  exact ⟨z, zm, hz, (H.quota k (by omega) le_rfl z zm).trans (card_le_card hz)⟩

#print axioms above_count
#print axioms far_base
#print axioms far_level
#print axioms far_contra
#print axioms WideH.noIntoTailW
#print axioms lawS_a1_two


/-! ## Law S, part 4 (claude, 30 Nov night): excess two directly below the top.
Same text as claude_LawS3.lean (which imports this file's olean). -/

structure WideA (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u a : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  rq : r + 1 ≤ q
  k3 : 3 ≤ k
  kr : k ≤ r
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r
  wide : (L (k-1)).card = r + a
  narrow : (L k).card ≤ r
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  predW : ∀ c ∈ L (k-1), ∃ v ∈ L (k-2), D v c = true
  predN : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true
  disj : Disjoint (L (k-1)) (L k)


/-- Reach sets are forward closed along walks. -/
theorem walk_in_Rch {D : CH.Digraph} {P : Finset ℕ} {w : ℕ} :
    ∀ {v x n : ℕ}, Walk D P v x n → v ∈ Rch D P w → x ∈ Rch D P w := by
  intro v x n wk
  induction wk with
  | refl a => exact id
  | step hb hab _ ih => exact fun hv => ih (Rch_closed hv hb hab)

/-- A walk inside `P` ending outside `Rch D P w` avoids `Rch D P w`. -/
theorem walk_avoid {D : CH.Digraph} {P : Finset ℕ} {w : ℕ} :
    ∀ {a b n : ℕ}, Walk D P a b n → b ∉ Rch D P w → Walk D (P \ Rch D P w) a b n := by
  intro a b n wk hb
  induction wk with
  | refl a => exact .refl a
  | step hb' hab rest ih =>
    exact .step (mem_sdiff.mpr ⟨hb', fun h => hb (walk_in_Rch rest h)⟩) hab (ih hb)

/-- The in-layer closure of the tails of `L (k-1)`: tails and their in-neighbours in `L (k-1)`. -/
noncomputable def clos (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (k : ℕ) : Finset ℕ := by
  classical exact (L (k-1)).filter (fun x => ¬ outN D V x ⊆ L (k-1) ∪ L k ∨
    ∃ c ∈ L (k-1), ¬ outN D V c ⊆ L (k-1) ∪ L k ∧ D x c = true)

theorem mem_clos {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k x : ℕ} :
    x ∈ clos D V L k ↔ x ∈ L (k-1) ∧ (¬ outN D V x ⊆ L (k-1) ∪ L k ∨
      ∃ c ∈ L (k-1), ¬ outN D V c ⊆ L (k-1) ∪ L k ∧ D x c = true) := by
  classical
  unfold clos
  exact mem_filter


namespace WideA
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u a : ℕ}

theorem noRoot (H : WideA D V L q r k u a) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  have := H.kr; have := H.rq
  exact H.free y (i+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)

/-- **The flat prefix is forward-closed** (slack `≥ 1`): a lowest tail `v ∈ L i` with back head
`y ∈ L j` is reached from `y` within `r` (`far_low`), closing a walk of length `≤ r + 1`. -/
theorem keep (H : WideA D V L q r k u a) :
    ∀ i, 1 ≤ i → i ≤ k - 2 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro i1 ik v vm y ym
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  obtain ⟨j, jle, yj⟩ := H.step i i1 (by omega) v vm y ym
  by_cases hj : j = i ∨ j = i + 1
  · rcases hj with e | e
    · rw [e] at yj; exact mem_union_left _ yj
    · rw [e] at yj; exact mem_union_right _ yj
  exfalso
  have j0 : j ≠ 0 := by
    intro e; rw [e] at yj; exact H.noRoot i1 (by omega) vm ym yj
  have ji : j < i := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (i+1-2)) (H.free.mono_set (H.sub _))
    (by rw [H.size (i+1-2) (by omega) (by omega)]; omega)
  have vm' : v ∈ L (i + 1 - 1) := by rwa [show i + 1 - 1 = i by omega]
  obtain ⟨w, wm, nw, lw⟩ := far_low (k := i+1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i' a b => H.size i' (by omega) (by omega))
    (fun i' a b => H.quota i' (by omega) (by omega))
    (fun i' a b => IH i' (by omega) (by omega) (by omega))
    h0 hr yj vm' (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free v (n+1) (by omega) (by omega) (.step (H.sub j yj) (mem_outN.mp ym).2 wk))
  have hY : ∀ x ∈ L (i+1-2), outN D V x ⊆ L (i+1-2) ∪ L i := by
    intro x xm
    have := IH (i+1-2) (by omega) (by omega) (by omega) x xm
    rwa [show i + 1 - 2 + 1 = i by omega] at this
  have z0 : (outN D V w ∩ L (i+1-2)).card = 0 := by
    have := Y_in_le hr (V := V) wm; omega
  exact nw (Y_fan0 hY (H.quota _ (by omega) (by omega)) (H.size i i1 (by omega)) wm z0 v vm)

/-- Core of `rw_reach`: a sink of `L (k-2)` reached within `r - 2` with all heads in `L (k-1) \ E`. -/
theorem sink_core (H : WideA D V L q r k u a) {y j : ℕ} (j1 : 1 ≤ j) (jk : j ≤ k - 2)
    (ym : y ∈ L j) (E : Finset ℕ) {v' p' : ℕ} (v'm : v' ∈ L (k-2)) (p'E : p' ∈ E)
    (p'W : p' ∈ L (k-1)) (arc : D v' p' = true)
    (nop : ∀ v ∈ L (k-2), ∀ n, n ≤ r - 1 → Walk D V y v n → ∀ e ∈ E, ¬ D v e = true) :
    ∃ s ∈ L (k-2), Near D V y (r-2) s ∧ outN D V s ⊆ L (k-1) \ E := by
  classical
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  have hP := H.size (k-2) (by omega) le_rfl
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set (H.sub _)) (by omega)
  have v'far : ∀ n, n ≤ r - 1 → ¬ Walk D V y v' n :=
    fun n hn wk => nop v' v'm n hn wk p' p'E arc
  obtain ⟨s, sm, ns, sk⟩ : ∃ s ∈ L (k-2), Near D V y (r-2) s ∧
      ∀ x ∈ L (k-2), ¬ D s x = true := by
    rcases eq_or_lt_of_le jk with e | lt
    · rw [e] at ym
      have v'R : v' ∉ Rch D (L (k-2)) y := by
        intro hv
        obtain ⟨n, hn, wk⟩ := Rch_short hr ym hv
        exact v'far n (by omega) (wk.mono (H.sub _))
      have Rc : (Rch D (L (k-2)) y).card + 1 ≤ r := by
        have : Rch D (L (k-2)) y ⊆ (L (k-2)).erase v' := fun x xm =>
          mem_erase.mpr ⟨fun ex => v'R (ex ▸ xm), Rch_sub xm⟩
        have := card_le_card this
        rw [card_erase_of_mem v'm, hP] at this
        have := card_pos.mpr ⟨y, Rch_self (D := D) ym⟩
        omega
      obtain ⟨s, sm, ns, sk⟩ := Rch_sink (H.sub (k-2)) hr ym
      exact ⟨s, Rch_sub sm, ns.mono (by omega), sk⟩
    · have e1 : k - 1 - 1 = k - 2 := by omega
      have rr := rigid_reach (k := k-1) (j := j) L H.free H.sub (by omega) (by omega) (by omega)
        (by omega) (fun i a b => H.size i (by omega) (by omega))
        (fun i a b => H.quota i (by omega) (by omega))
        (fun i a b => H.keep i (by omega) (by omega)) ym (by rw [e1]; exact v'm)
        (fun ⟨n, hn, wk⟩ => v'far n hn wk)
      rw [e1] at rr
      have Ene : ((L (k-2)).erase v').Nonempty := by
        rw [← card_pos, card_erase_of_mem v'm, hP]; omega
      obtain ⟨s, sm, sk⟩ := top_sink (D := D) (h := h)
        (fun x xm y ym arc => hr x (mem_of_mem_erase xm) y (mem_of_mem_erase ym) arc) Ene
      obtain ⟨n, hn, wk⟩ := rr s (mem_of_mem_erase sm) (ne_of_mem_erase sm)
      refine ⟨s, mem_of_mem_erase sm, ⟨n, by omega, wk⟩, fun x xm arc => ?_⟩
      by_cases ex : x = v'
      · rw [ex] at arc
        exact v'far (n+1) (by omega) (wk.snoc (H.sub _ v'm) arc)
      · exact sk x (mem_erase.mpr ⟨ex, xm⟩) arc
  obtain ⟨n0, hn0, wk0⟩ := ns
  have keepS : outN D V s ⊆ L (k-1) \ E := by
    intro x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact mem_sdiff.mpr ⟨h1, fun xE => nop s sm n0 (by omega) wk0 x xE (mem_outN.mp xm).2⟩
  exact ⟨s, sm, ⟨n0, hn0, wk0⟩, keepS⟩

/-- A tail of `L (k-1)` has a back head in `L 1 … L (k-2)`. -/
theorem tail_head (H : WideA D V L q r k u a) {c : ℕ} (cm : c ∈ L (k-1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j ≤ k - 2 ∧ w ∈ L j := by
  have k3 := H.k3
  obtain ⟨w, wo, wn⟩ := not_subset.mp ct
  obtain ⟨j, jle, wj⟩ := H.step (k-1) (by omega) (by omega) c cm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at wj; exact absurd wj (H.noRoot (i := k-1) (by omega) (by omega) cm wo)
    · exact e
  · by_contra hc
    rcases (show j = k - 1 ∨ j = k by omega) with e | e
    · rw [e] at wj; exact wn (mem_union_left _ wj)
    · rw [e] at wj; exact wn (mem_union_right _ wj)

/-- **Back heads one layer down (slack `≥ 2`)**: every back head of a vertex of `L (k-1)` lies in
`L (k-2)` (`far_low` with `N = r` reaches every vertex of `L (k-2)`, the predecessor included). -/
theorem tail_back (H : WideA D V L q r k u a) (q2 : r + 2 ≤ q) {c w j : ℕ} (cm : c ∈ L (k-1))
    (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jk : j ≤ k - 2) (wj : w ∈ L j) : j = k - 2 := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  by_contra hj
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  have e1 : k - 1 - 1 = k - 2 := by omega
  have e2 : k - 1 - 2 = k - 3 := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (k-1-2)) (H.free.mono_set (H.sub _))
    (by rw [e2, H.size (k-3) (by omega) (by omega)]; omega)
  obtain ⟨x, xm, nx, lx⟩ := far_low (k := k-1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i a b => H.size i (by omega) (by omega))
    (fun i a b => H.quota i (by omega) (by omega))
    (fun i a b => H.keep i (by omega) (by omega))
    h0 hr wj (by rw [e1]; exact v'm) (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free c (n+1+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) v'c)))
  have hY : ∀ y ∈ L (k-1-2), outN D V y ⊆ L (k-1-2) ∪ L (k-2) := by
    intro y ym
    rw [e2] at ym ⊢
    have := H.keep (k-3) (by omega) (by omega) y ym
    rwa [show k - 3 + 1 = k - 2 by omega] at this
  have z0 : (outN D V x ∩ L (k-1-2)).card = 0 := by
    have := Y_in_le hr (V := V) xm; omega
  exact nx (Y_fan0 hY (fun y ym => H.quota (k-1-2) (by omega) (by omega) y ym)
    (H.size (k-2) (by omega) le_rfl) xm z0 v' v'm)

/-- A tail's back head lies in `L (k-2)` (slack `≥ 2`). -/
theorem tail_headP (H : WideA D V L q r k u a) (q2 : r + 2 ≤ q) {c : ℕ} (cm : c ∈ L (k-1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) : ∃ w ∈ outN D V c, w ∈ L (k-2) := by
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have := H.tail_back q2 cm wo j1 jk wj
  rw [this] at wj
  exact ⟨w, wo, wj⟩


/-! ### Tails at excess two (claude, 30 Nov) -/

theorem rshort (H : WideA D V L q r k u a) {w v : ℕ} (wP : w ∈ L (k-2))
    (vR : v ∈ Rch D (L (k-2)) w) : ∃ n, n + 1 ≤ r ∧ Walk D V w v n := by
  have k3 := H.k3; have rq := H.rq
  have hP := H.size (k-2) (by omega) le_rfl
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set (H.sub _)) (by omega)
  obtain ⟨n, hn, wk⟩ := Rch_short hr wP vR
  exact ⟨n, by omega, wk.mono (H.sub _)⟩

/-- No vertex reached from a back head `w` of `c` inside `L (k-2)` points to `c`. -/
theorem rmiss (H : WideA D V L q r k u a) {c w v : ℕ} (cm : c ∈ L (k-1)) (wo : w ∈ outN D V c)
    (wP : w ∈ L (k-2)) (vR : v ∈ Rch D (L (k-2)) w) : ¬ D v c = true := by
  intro vc
  obtain ⟨n, hn, wk⟩ := H.rshort wP vR
  have := H.rq
  exact H.free c (n+1+1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) vc))

/-- The sink of the reach set of a back head `w` of `c`: all heads in `L (k-1) \ {c}`. -/
theorem rsink (H : WideA D V L q r k u a) {c w : ℕ} (cm : c ∈ L (k-1)) (wo : w ∈ outN D V c)
    (wP : w ∈ L (k-2)) : ∃ s ∈ Rch D (L (k-2)) w,
      Near D V w ((Rch D (L (k-2)) w).card - 1) s ∧ outN D V s ⊆ (L (k-1)).erase c := by
  have k3 := H.k3; have rq := H.rq
  have hP := H.size (k-2) (by omega) le_rfl
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set (H.sub _)) (by omega)
  obtain ⟨s, sm, ns, sk⟩ := Rch_sink (H.sub (k-2)) hr wP
  refine ⟨s, sm, ns, fun x xm => ?_⟩
  have := H.keep (k-2) (by omega) le_rfl s (Rch_sub sm) xm
  rw [show k - 2 + 1 = k - 1 by omega] at this
  rcases mem_union.mp this with h1 | h1
  · exact absurd (mem_outN.mp xm).2 (sk x h1)
  · refine mem_erase.mpr ⟨?_, h1⟩
    rintro rfl; exact H.rmiss cm wo wP sm (mem_outN.mp xm).2

/-- At excess `a ≤ 2` the sink misses at most one vertex of `L (k-1)` besides `c`. -/
theorem rsink_mu (H : WideA D V L q r k u a) (a2 : a ≤ 2) {c w : ℕ} (cm : c ∈ L (k-1))
    (wo : w ∈ outN D V c) (wP : w ∈ L (k-2)) : ∃ s ∈ Rch D (L (k-2)) w,
      Near D V w ((Rch D (L (k-2)) w).card - 1) s ∧
      ∃ μ, ∀ x ∈ L (k-1), x ≠ c → x ≠ μ → D s x = true := by
  classical
  have k3 := H.k3
  obtain ⟨s, sR, ns, hs⟩ := H.rsink cm wo wP
  refine ⟨s, sR, ns, ?_⟩
  have qs := H.quota (k-2) (by omega) (by omega) s (Rch_sub sR)
  have c1 : ((L (k-1)).erase c \ outN D V s).card ≤ 1 := by
    rw [card_sdiff_of_subset hs, card_erase_of_mem cm, H.wide]; omega
  rcases ((L (k-1)).erase c \ outN D V s).eq_empty_or_nonempty with e | ⟨m0, m0m⟩
  · refine ⟨c, fun x xm xc _ => ?_⟩
    by_contra hx
    have : x ∈ (L (k-1)).erase c \ outN D V s :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨xc, xm⟩, fun h => hx (mem_outN.mp h).2⟩
    rw [e] at this; simp at this
  · refine ⟨m0, fun x xm xc xμ => ?_⟩
    by_contra hx
    have : x ∈ (L (k-1)).erase c \ outN D V s :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨xc, xm⟩, fun h => hx (mem_outN.mp h).2⟩
    exact xμ (card_le_one.mp c1 x this m0 m0m)

/-- **No mutual hits (slack `≥ 2`).** If a vertex reached from the back head `w` of `c` points to
`c'` and the sink of the reach set of `w'` (back head of `c'`) points to `c`: a closed walk of
length `≤ r + 2` (the first leg avoids the reach set of `w'`). -/
theorem no_mutual (H : WideA D V L q r k u a) (q2 : r + 2 ≤ q) {c c' w w' s s' : ℕ}
    (cm : c ∈ L (k-1)) (c'm : c' ∈ L (k-1)) (wo : w ∈ outN D V c) (wP : w ∈ L (k-2))
    (w'o : w' ∈ outN D V c') (w'P : w' ∈ L (k-2)) (sR : s ∈ Rch D (L (k-2)) w)
    (ns' : Near D V w' ((Rch D (L (k-2)) w').card - 1) s')
    (a1 : D s c' = true) (a2 : D s' c = true) : False := by
  classical
  have k3 := H.k3
  have hP := H.size (k-2) (by omega) le_rfl
  have sR' : s ∉ Rch D (L (k-2)) w' := fun h => H.rmiss c'm w'o w'P h a1
  obtain ⟨-, n, wk⟩ := mem_Rch.mp sR
  have wR' : w ∉ Rch D (L (k-2)) w' := fun h => sR' (walk_in_Rch wk h)
  have wk2 := walk_avoid wk sR'
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set (H.sub _)) (by omega)
  have hrX : ∀ x ∈ L (k-2) \ Rch D (L (k-2)) w', ∀ y ∈ L (k-2) \ Rch D (L (k-2)) w',
      D x y = true → h x < h y :=
    fun x xm y ym arc => hr x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1 arc
  have wX : w ∈ L (k-2) \ Rch D (L (k-2)) w' := mem_sdiff.mpr ⟨wP, wR'⟩
  have c1 := walk_rank hrX wk2 wX
  have c2 := above_card_lt (h := h) wX
  rw [card_sdiff_of_subset Rch_sub, hP] at c2
  have c4 := card_pos.mpr ⟨w', Rch_self (D := D) w'P⟩
  obtain ⟨m, hm, wk'⟩ := ns'
  exact H.free c (n + 1 + 1 + (m + 1) + 1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
      ((((wk2.mono (sdiff_subset.trans (H.sub _))).snoc (H.sub _ c'm) a1).snoc
        (mem_outN.mp w'o).1 (mem_outN.mp w'o).2).append (wk'.snoc (H.sub _ cm) a2)))

/-- An in-neighbour of a tail inside `L (k-1)` is the vertex its sink misses. -/
theorem in_mu (H : WideA D V L q r k u a) (q2 : r + 2 ≤ q) {c w s μ t : ℕ}
    (cm : c ∈ L (k-1)) (wo : w ∈ outN D V c) (wP : w ∈ L (k-2)) (sR : s ∈ Rch D (L (k-2)) w)
    (hμ : ∀ x ∈ L (k-1), x ≠ c → x ≠ μ → D s x = true) (tm : t ∈ L (k-1))
    (tc : D t c = true) : t = μ := by
  by_contra ne
  have tc' : t ≠ c := by
    intro e; rw [e] at tc; exact H.free c 1 le_rfl (by omega) (.step (H.sub _ cm) tc (.refl c))
  have st := hμ t tm tc' ne
  obtain ⟨n, hn, wk⟩ := H.rshort wP sR
  exact H.free c (n+1+1+1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.snoc (H.sub _ tm) st).snoc (H.sub _ cm) tc))

/-- **Closure depth one.** An in-neighbour `t ∈ L (k-1)` of a tail has no in-neighbour in `L (k-1)`. -/
theorem in_depth (H : WideA D V L q r k u a) (q2 : r + 2 ≤ q) {c w s μ t t' : ℕ}
    (cm : c ∈ L (k-1)) (wo : w ∈ outN D V c) (wP : w ∈ L (k-2)) (sR : s ∈ Rch D (L (k-2)) w)
    (ns : Near D V w ((Rch D (L (k-2)) w).card - 1) s)
    (hμ : ∀ x ∈ L (k-1), x ≠ c → x ≠ μ → D s x = true) (tm : t ∈ L (k-1))
    (tc : D t c = true) (t'm : t' ∈ L (k-1)) (t't : D t' t = true) : False := by
  have k3 := H.k3
  have tμ := H.in_mu q2 cm wo wP sR hμ tm tc
  obtain ⟨v, vP, vt⟩ := H.predW t tm
  have vR : v ∉ Rch D (L (k-2)) w := by
    intro vR
    obtain ⟨n, hn, wk⟩ := H.rshort wP vR
    exact H.free c (n+1+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.snoc (H.sub _ tm) vt).snoc (H.sub _ cm) tc))
  have Rc : (Rch D (L (k-2)) w).card + 1 ≤ r := by
    have : Rch D (L (k-2)) w ⊆ (L (k-2)).erase v := fun x xm =>
      mem_erase.mpr ⟨fun e => vR (e ▸ xm), Rch_sub xm⟩
    have := card_le_card this
    rw [card_erase_of_mem vP, H.size (k-2) (by omega) le_rfl] at this
    have := card_pos.mpr ⟨w, Rch_self (D := D) wP⟩
    omega
  have t'c : t' ≠ c := by
    intro e; rw [e] at t't
    exact H.free c 2 (by omega) (by omega) (.step (H.sub _ tm) t't (.step (H.sub _ cm) tc (.refl c)))
  have t't' : t' ≠ t := by
    intro e; rw [e] at t't; exact H.free t 1 le_rfl (by omega) (.step (H.sub _ tm) t't (.refl t))
  have st' := hμ t' t'm t'c (by rw [← tμ]; exact t't')
  obtain ⟨m, hm, wk⟩ := ns
  have := card_pos.mpr ⟨w, Rch_self (D := D) wP⟩
  exact H.free c (m+1+1+1+1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
      (((wk.snoc (H.sub _ t'm) st').snoc (H.sub _ tm) t't).snoc (H.sub _ cm) tc))

/-- Every vertex of `L (k-1)` has a head in `L (k-1) ∪ L k` (slack `≥ 2`). -/
theorem live (H : WideA D V L q r k u a) (q2 : r + 2 ≤ q) {c : ℕ} (cm : c ∈ L (k-1)) :
    ∃ y ∈ outN D V c, y ∈ L (k-1) ∪ L k := by
  have k3 := H.k3
  by_contra hno
  push Not at hno
  obtain ⟨v, vP, vc⟩ := H.predW c cm
  have sub : outN D V c ⊆ L (k-2) := by
    intro y yo
    obtain ⟨j, jle, yj⟩ := H.step (k-1) (by omega) (by omega) c cm y yo
    have j0 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e] at yj; exact absurd yj (H.noRoot (i := k-1) (by omega) (by omega) cm yo)
      · exact e
    have jk : j ≤ k - 2 := by
      by_contra hc
      rcases (show j = k-1 ∨ j = k by omega) with e | e
      · rw [e] at yj; exact hno y yo (mem_union_left _ yj)
      · rw [e] at yj; exact hno y yo (mem_union_right _ yj)
    have := H.tail_back q2 cm yo j0 jk yj
    rw [this] at yj; exact yj
  have eq := eq_of_subset_of_card_le sub
    (by rw [H.size (k-2) (by omega) le_rfl]; exact H.quota (k-1) (by omega) (by omega) c cm)
  have : v ∈ outN D V c := by rw [eq]; exact vP
  exact H.free c 2 (by omega) (by omega)
    (.step (mem_outN.mp this).1 (mem_outN.mp this).2 (.step (H.sub _ cm) vc (.refl c)))

/-- The closure is closed under in-neighbours inside `L (k-1)`. -/
theorem clos_closed (H : WideA D V L q r k u a) (q2 : r + 2 ≤ q) (a2 : a ≤ 2) {x h : ℕ}
    (xm : x ∈ L (k-1)) (xT : x ∉ clos D V L k) (hm : h ∈ L (k-1)) (arc : D x h = true) :
    h ∉ clos D V L k := by
  intro hT
  rcases (mem_clos.mp hT).2 with ht | ⟨c, cm, ct, hc⟩
  · exact xT (mem_clos.mpr ⟨xm, Or.inr ⟨h, hm, ht, arc⟩⟩)
  · obtain ⟨w, wo, wP⟩ := H.tail_headP q2 cm ct
    obtain ⟨s, sR, ns, μ, hμ⟩ := H.rsink_mu a2 cm wo wP
    exact H.in_depth q2 cm wo wP sR ns hμ hm hc xm arc

/-- **The closure has at most three vertices** (`a ≤ 2`, slack `≥ 2`): no mutual hits among tails
and at most one miss per sink. -/
theorem clos_card (H : WideA D V L q r k u a) (q2 : r + 2 ≤ q) (a2 : a ≤ 2) :
    (clos D V L k).card ≤ 3 := by
  classical
  have k3 := H.k3
  have dat : ∀ c, ∃ w s μ : ℕ, c ∈ L (k-1) → ¬ outN D V c ⊆ L (k-1) ∪ L k →
      w ∈ outN D V c ∧ w ∈ L (k-2) ∧ s ∈ Rch D (L (k-2)) w ∧
      Near D V w ((Rch D (L (k-2)) w).card - 1) s ∧
      ∀ x ∈ L (k-1), x ≠ c → x ≠ μ → D s x = true := by
    intro c
    by_cases h : c ∈ L (k-1) ∧ ¬ outN D V c ⊆ L (k-1) ∪ L k
    · obtain ⟨w, wo, wP⟩ := H.tail_headP q2 h.1 h.2
      obtain ⟨s, sR, ns, μ, hμ⟩ := H.rsink_mu a2 h.1 wo wP
      exact ⟨w, s, μ, fun _ _ => ⟨wo, wP, sR, ns, hμ⟩⟩
    · exact ⟨0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose wf sf μ hd using dat
  set C := (L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k) with hC
  have memC : ∀ {c}, c ∈ C ↔ c ∈ L (k-1) ∧ ¬ outN D V c ⊆ L (k-1) ∪ L k := fun {c} => mem_filter
  have nm : ∀ c ∈ C, ∀ c' ∈ C, D (sf c) c' = true → D (sf c') c = true → False := by
    intro c cC c' c'C a1 a2'
    obtain ⟨cm, ct⟩ := memC.mp cC
    obtain ⟨c'm, c't⟩ := memC.mp c'C
    obtain ⟨wo, wP, sR, -, -⟩ := hd c cm ct
    obtain ⟨w'o, w'P, -, ns', -⟩ := hd c' c'm c't
    exact H.no_mutual q2 cm c'm wo wP w'o w'P sR ns' a1 a2'
  have hit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → c' ≠ μ c → D (sf c) c' = true := by
    intro c cC c' c'C ne nμ
    obtain ⟨cm, ct⟩ := memC.mp cC
    exact (hd c cm ct).2.2.2.2 c' (memC.mp c'C).1 (Ne.symm ne) nμ
  set C1 := C.filter (fun c => μ c ∈ C) with hC1
  set C2 := C.filter (fun c => μ c ∉ C) with hC2
  have split : C1.card + C2.card = C.card := card_filter_add_card_filter_not _
  have off : C.offDiag ⊆ C1.image (fun c => (c, μ c)) ∪ C1.image (fun c => (μ c, c)) := by
    intro p pm
    obtain ⟨c, c'⟩ := p
    obtain ⟨cC, c'C, ne⟩ := mem_offDiag.mp pm
    by_cases h1 : c' = μ c
    · refine mem_union_left _ (mem_image.mpr ⟨c, mem_filter.mpr ⟨cC, ?_⟩, by rw [h1]⟩)
      rw [← h1]; exact c'C
    · by_cases h2 : c = μ c'
      · refine mem_union_right _ (mem_image.mpr ⟨c', mem_filter.mpr ⟨c'C, ?_⟩, by rw [h2]⟩)
        rw [← h2]; exact cC
      · exact (nm c cC c' c'C (hit c cC c' c'C ne h1) (hit c' c'C c cC (Ne.symm ne) h2)).elim
  have c1 := card_le_card off
  rw [offDiag_card] at c1
  have c2 := card_union_le (C1.image (fun c => (c, μ c))) (C1.image (fun c => (μ c, c)))
  have c3 : (C1.image (fun c => (c, μ c))).card ≤ C1.card := card_image_le
  have c4 : (C1.image (fun c => (μ c, c))).card ≤ C1.card := card_image_le
  have Tsub : clos D V L k ⊆ C ∪ C2.image μ := by
    intro x xT
    obtain ⟨xm, hx⟩ := mem_clos.mp xT
    rcases hx with ht | ⟨c, cm, ct, xc⟩
    · exact mem_union_left _ (memC.mpr ⟨xm, ht⟩)
    · by_cases xC : x ∈ C
      · exact mem_union_left _ xC
      · obtain ⟨wo, wP, sR, -, hμ⟩ := hd c cm ct
        have e := H.in_mu q2 cm wo wP sR hμ xm xc
        refine mem_union_right _ (mem_image.mpr ⟨c, mem_filter.mpr ⟨memC.mpr ⟨cm, ct⟩, ?_⟩, e.symm⟩)
        rw [← e]; exact xC
  have c5 := (card_le_card Tsub).trans (card_union_le _ _)
  have c6 : (C2.image μ).card ≤ C2.card := card_image_le
  have key : C.card * C.card - C.card ≤ 2 * C1.card := by omega
  have m3 : C.card ≤ 3 := by
    by_contra h
    have : 4 * C.card ≤ C.card * C.card := Nat.mul_le_mul_right _ (by omega)
    omega
  interval_cases hc : C.card <;> omega


/-- **F2 at slack `≥ 3`, excess `a ≤ 2`**: no vertex of `L k` has a head in `L 1 … L (k-2)`.
The deep head `y` reaches, within `r - 1`, `r` vertices of `L (k-1)` outside the in-neighbours `E` of
`z`; the top vertex `t` of those reached within `r` and outside the closure has all heads in
`L k \ {z}`. -/
theorem noDeep3 (H : WideA D V L q r k u a) (q3 : r + 3 ≤ q) (a2 : a ≤ 2) (r4 : 4 ≤ r)
    {z y j : ℕ} (zm : z ∈ L k) (yo : y ∈ outN D V z) (j1 : 1 ≤ j) (jk : j ≤ k - 2)
    (yj : y ∈ L j) : False := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  have q2 : r + 2 ≤ q := by omega
  have zy := (mem_outN.mp yo).2
  have yV := (mem_outN.mp yo).1
  have zV := H.sub _ zm
  obtain ⟨p', p'W, p'z⟩ := H.predN z zm
  set E := (L (k-1)).filter (fun e => D e z = true) with hE
  have p'E : p' ∈ E := mem_filter.mpr ⟨p'W, p'z⟩
  obtain ⟨v', v'm, v'p⟩ := H.predW p' p'W
  have closeE : ∀ e ∈ E, ∀ n, Walk D V y e n → n + 2 ≤ q → False := by
    intro e eE n wk hn
    exact H.free z (n+1+1) (by omega) (by omega) (.step yV zy (wk.snoc zV (mem_filter.mp eE).2))
  obtain ⟨s, sP, ⟨n0, hn0, wk0⟩, hs⟩ := H.sink_core j1 jk yj E v'm p'E p'W v'p (by
    intro v vm n hn wk e eE ve
    exact closeE e eE (n+1) (wk.snoc (H.sub _ (mem_filter.mp eE).1) ve) (by omega))
  have Xr := H.quota (k-2) (by omega) (by omega) s sP
  have EW : E ⊆ L (k-1) := filter_subset _ _
  have WE : (L (k-1) \ E).card + 1 ≤ r + a := by
    rw [card_sdiff_of_subset EW, H.wide]
    have := card_pos.mpr ⟨p', p'E⟩
    have := card_le_card EW
    rw [H.wide] at this
    omega
  have one : ∀ x1 ∈ L (k-1) \ E, x1 ∉ outN D V s → ∀ x2 ∈ L (k-1) \ E, x2 ∉ outN D V s →
      x1 = x2 := by
    have c1 : ((L (k-1) \ E) \ outN D V s).card ≤ 1 := by
      rw [card_sdiff_of_subset hs]; omega
    intro x1 x1m x1s x2 x2m x2s
    exact card_le_one.mp c1 x1 (mem_sdiff.mpr ⟨x1m, x1s⟩) x2 (mem_sdiff.mpr ⟨x2m, x2s⟩)
  have Tc := H.clos_card q2 a2
  set T := clos D V L k with hT
  set Z := ((L (k-1) \ E) \ T).filter (fun x => Near D V y r x) with hZ
  have Zne : Z.Nonempty := by
    have : (outN D V s \ T).Nonempty := by
      rw [← card_pos]
      have := card_le_card_sdiff_add_card (s := outN D V s) (t := T)
      omega
    obtain ⟨x, xm⟩ := this
    obtain ⟨xo, xT⟩ := mem_sdiff.mp xm
    exact ⟨x, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs xo, xT⟩,
      ⟨n0+1, by omega, wk0.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2⟩⟩⟩
  have ZW : Z ⊆ L (k-1) := fun x xm => (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp xm).1).1).1
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-1)) (H.free.mono_set (H.sub _))
    (by rw [H.wide]; omega)
  obtain ⟨t, tZ, tk⟩ := top_sink (D := D) (h := h)
    (fun x xm y ym arc => hr x (ZW xm) y (ZW ym) arc) Zne
  obtain ⟨tWET, ⟨m, hm, wkt⟩⟩ := mem_filter.mp tZ
  obtain ⟨tWE, tT⟩ := mem_sdiff.mp tWET
  obtain ⟨tW, tE⟩ := mem_sdiff.mp tWE
  have tnt : outN D V t ⊆ L (k-1) ∪ L k := by
    by_contra hc; exact tT (mem_clos.mpr ⟨tW, Or.inl hc⟩)
  have heads : outN D V t ⊆ (L k).erase z := by
    intro x xo
    have tx := (mem_outN.mp xo).2
    rcases mem_union.mp (tnt xo) with xW | xN
    · exfalso
      by_cases xE : x ∈ E
      · exact closeE x xE (m+1) (wkt.snoc (H.sub _ xW) tx) (by omega)
      by_cases xT : x ∈ T
      · exact H.clos_closed q2 a2 tW tT xW tx xT
      have xZ : x ∉ Z := fun xZ => tk x xZ tx
      have xfar : ¬ Near D V y r x := fun nx =>
        xZ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xW, xE⟩, xT⟩, nx⟩)
      have xs : x ∉ outN D V s := fun xo' =>
        xfar ⟨n0+1, by omega, wk0.snoc (H.sub _ xW) (mem_outN.mp xo').2⟩
      have ts : t ∉ outN D V s := fun to' =>
        xfar ⟨n0+1+1, by omega, (wk0.snoc (H.sub _ tW) (mem_outN.mp to').2).snoc (H.sub _ xW) tx⟩
      have e := one t (mem_sdiff.mpr ⟨tW, tE⟩) ts x (mem_sdiff.mpr ⟨xW, xE⟩) xs
      rw [← e] at tx
      exact H.free t 1 le_rfl (by omega) (.step (H.sub _ tW) tx (.refl t))
    · refine mem_erase.mpr ⟨?_, xN⟩
      rintro rfl; exact tE (mem_filter.mpr ⟨tW, tx⟩)
  have := card_le_card heads
  rw [card_erase_of_mem zm] at this
  have := H.quota (k-1) (by omega) (by omega) t tW
  have := H.narrow
  omega

end WideA


/-- **Law S, excess `a ≤ 2` directly below the top, slack `q ≥ r + 3`.** Flat `L 1 … L (k-2)`
(width `r`), `|L (k-1)| = r + a` with `a ≤ 2`, `|L k| ≤ r`, `r + 3 ≤ q`, `4 ≤ r`, `3 ≤ k ≤ r`,
BFS hypotheses (`WideA`): some `z ∈ L k` has all heads in `L (k+1)`, so `r ≤ |L (k+1)|`.
Proof: `lc_short` on `A = non-tails of L (k-1)`, `B = L k ∪ tails` (`|tails| ≤ 3` by `clos_card`,
every vertex of `L (k-1)` has a head in `L (k-1) ∪ L k` by `live`); F2 by `noDeep3`. -/
theorem lawS_a2_slack3 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u a : ℕ}
    (H : WideA D V L q r k u a) (a2 : a ≤ 2) (q3 : r + 3 ≤ q) (r4 : 4 ≤ r)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ r ≤ (L (k+1)).card := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  have q2 : r + 2 ≤ q := by omega
  set C := (L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k) with hC
  have CW : C ⊆ L (k-1) := filter_subset _ _
  have CT : C ⊆ clos D V L k := fun c cm =>
    mem_clos.mpr ⟨(mem_filter.mp cm).1, Or.inl (mem_filter.mp cm).2⟩
  have Cc : C.card ≤ 3 := (card_le_card CT).trans (H.clos_card q2 a2)
  set A := L (k-1) \ C with hA
  set B := L k ∪ C with hB
  have AB : Disjoint A B := by
    rw [hB, disjoint_union_right]
    exact ⟨H.disj.mono_left sdiff_subset, sdiff_disjoint⟩
  have ABeq : A ∪ B = L (k-1) ∪ L k := by
    ext x
    simp only [hA, hB, mem_union, mem_sdiff]
    constructor
    · rintro (⟨h1, -⟩ | h1 | h1)
      · exact Or.inl h1
      · exact Or.inr h1
      · exact Or.inl (CW h1)
    · rintro (h1 | h1)
      · by_cases hc : x ∈ C
        · exact Or.inr (Or.inr hc)
        · exact Or.inl ⟨h1, hc⟩
      · exact Or.inr (Or.inl h1)
  have ex : ∃ z ∈ L k, ∀ y ∈ outN D V z, y ∉ L (k-1) ∪ L k := by
    by_contra hno
    push Not at hno
    have hBc : B.card ≤ (L k).card + C.card := card_union_le _ _
    have hWc : A.card + B.card = (L (k-1)).card + (L k).card := by
      rw [← card_union_of_disjoint AB, ABeq, card_union_of_disjoint H.disj]
    have nar := H.narrow
    have wid := H.wide
    refine lc_short (q := q) (r := r) AB
      (by rw [ABeq]; exact H.free.mono_set (union_subset (H.sub _) (H.sub _)))
      (by omega) (by omega) (by omega) (by omega)
      (by obtain ⟨z, zm⟩ := ne; exact ⟨z, by rw [ABeq]; exact mem_union_right _ zm⟩) ?_ ?_
    · intro x xA
      obtain ⟨xW, xC⟩ := mem_sdiff.mp xA
      have nt : outN D V x ⊆ L (k-1) ∪ L k := by
        by_contra hc; exact xC (mem_filter.mpr ⟨xW, hc⟩)
      refine (H.quota (k-1) (by omega) (by omega) x xW).trans (card_le_card ?_)
      intro y yo
      exact mem_outN.mpr ⟨by rw [ABeq]; exact nt yo, (mem_outN.mp yo).2⟩
    · intro b bB
      rcases mem_union.mp bB with bN | bC
      · obtain ⟨y, yo, yW⟩ := hno b bN
        exact ⟨y, mem_outN.mpr ⟨by rw [ABeq]; exact yW, (mem_outN.mp yo).2⟩⟩
      · obtain ⟨y, yo, yW⟩ := H.live q2 (CW bC)
        exact ⟨y, mem_outN.mpr ⟨by rw [ABeq]; exact yW, (mem_outN.mp yo).2⟩⟩
  obtain ⟨z, zm, hz⟩ := ex
  have sub : outN D V z ⊆ L (k+1) := by
    intro y yo
    obtain ⟨j, jle, yj⟩ := H.step k (by omega) le_rfl z zm y yo
    rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at yj; exact absurd yj (H.noRoot (by omega) le_rfl zm yo)
    by_cases jk : j ≤ k - 2
    · exact (H.noDeep3 q3 a2 r4 zm yo e jk yj).elim
    rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with e' | e' | e'
    · rw [e'] at yj; exact absurd (mem_union_left _ yj) (hz y yo)
    · rw [e'] at yj; exact absurd (mem_union_right _ yj) (hz y yo)
    · rw [e'] at yj; exact yj
  exact ⟨z, zm, sub, (H.quota k (by omega) le_rfl z zm).trans (card_le_card sub)⟩

#print axioms WideA.clos_card
#print axioms WideA.noDeep3
#print axioms lawS_a2_slack3

/-- `cv_inner_core` with the no-arc-into-`T` hypothesis only from `(P \ T) ∪ N`. -/
theorem cv_inner_core2 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} {P N T Top : Finset ℕ}
    (disj : Disjoint P N) (free : QFree D V q) (PV : P ⊆ V) (NV : N ⊆ V) (r3 : 3 ≤ r)
    (hPr : r ≤ P.card) (hPq : P.card ≤ q) (hN : N.card ≤ r) (TP : T ⊆ P)
    (quotaP : ∀ p ∈ P, p ∉ T → r ≤ (outN D V p).card)
    (keepP : ∀ p ∈ P, p ∉ T → outN D V p ⊆ P ∪ N)
    (noT : ∀ x ∈ P, x ∉ T → ∀ s ∈ T, ¬ D x s = true) (noTN : ∀ x ∈ N, ∀ s ∈ T, ¬ D x s = true)
    (keepN : ∀ z ∈ N, outN D V z ⊆ P ∪ N ∪ Top) (ne : N.Nonempty) :
    ∃ z ∈ N, outN D V z ⊆ Top := by
  classical
  by_contra hno
  push Not at hno
  have Nhead : ∀ z ∈ N, ∃ y ∈ outN D V z, y ∈ P ∪ N := by
    intro z zm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (hno z zm)
    rcases mem_union.mp (keepN z zm ym) with h | h
    · exact ⟨y, ym, h⟩
    · exact absurd h yn
  have WV : P ∪ N ⊆ V := union_subset PV NV
  by_cases hT : T = ∅
  · subst hT
    obtain ⟨A, AP, hA⟩ := exists_subset_card_eq hPr
    set B := (P \ A) ∪ N with hB
    have AB : Disjoint A B := by
      rw [hB, disjoint_union_right]
      exact ⟨disjoint_sdiff, disj.mono_left AP⟩
    have WE : A ∪ B = P ∪ N := by
      rw [hB, ← union_assoc, union_sdiff_of_subset AP]
    have nT : ∀ p, p ∉ (∅ : Finset ℕ) := fun p => by simp
    have degW : ∀ p ∈ P, r ≤ (outN D (A ∪ B) p).card := by
      intro p pP
      refine (quotaP p pP (nT p)).trans (card_le_card ?_)
      intro y ym
      exact mem_outN.mpr ⟨WE ▸ keepP p pP (nT p) ym, (mem_outN.mp ym).2⟩
    refine local_cv AB (WE ▸ free.mono_set WV) r3 (by omega) hA ?_
      (fun a am => degW a (AP am)) ?_
    · rw [hB]
      refine (card_union_le _ _).trans ?_
      rw [card_sdiff_of_subset AP, hA]
      omega
    · intro b bm
      rcases mem_union.mp bm with h | h
      · exact card_pos.mp (by have := degW b (mem_sdiff.mp h).1; omega)
      · obtain ⟨y, ym, yW⟩ := Nhead b h
        exact ⟨y, mem_outN.mpr ⟨WE ▸ yW, (mem_outN.mp ym).2⟩⟩
  · obtain ⟨s, sT⟩ := nonempty_iff_ne_empty.mpr hT
    set A := P \ T with hA
    have AN : Disjoint A N := disj.mono_left sdiff_subset
    have AW : A ∪ N ⊆ V := union_subset (sdiff_subset.trans PV) NV
    have inW : ∀ x, (x ∈ P ∧ x ∉ T) ∨ x ∈ N → ∀ y ∈ outN D V x, y ∈ P ∪ N → y ∈ A ∪ N := by
      intro x xm y ym yW
      rcases mem_union.mp yW with h | h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun yT => by
        rcases xm with ⟨xP, xT⟩ | xN
        · exact noT x xP xT y yT (mem_outN.mp ym).2
        · exact noTN x xN y yT (mem_outN.mp ym).2⟩)
      · exact mem_union_right _ h
    refine lc_short (q := q) (r := r) AN (free.mono_set AW) (by omega) (by omega) (hN.trans (hPr.trans hPq)) ?_
      (by obtain ⟨z, zm⟩ := ne; exact ⟨z, mem_union_right _ zm⟩) ?_ ?_
    · have : A.card + 1 ≤ P.card := by
        rw [hA, card_sdiff_of_subset TP]
        have := card_pos.mpr ⟨s, sT⟩
        have := card_le_card TP
        omega
      omega
    · intro a am
      obtain ⟨aP, aT⟩ := mem_sdiff.mp am
      refine (quotaP a aP aT).trans (card_le_card ?_)
      intro y ym
      exact mem_outN.mpr ⟨inW a (Or.inl ⟨aP, aT⟩) y ym (keepP a aP aT ym),
        (mem_outN.mp ym).2⟩
    · intro z zm
      obtain ⟨y, ym, yW⟩ := Nhead z zm
      exact ⟨y, mem_outN.mpr ⟨inW z (Or.inr zm) y ym yW, (mem_outN.mp ym).2⟩⟩




/-- **Law S, excess two directly below the top, any slack `q ≥ r + 2`.** `WideA` with
`|L (k-1)| = r + 2`, `r + 2 ≤ q`, `|L k| ≤ r`, and the far-bound ranges `3 k + 3 ≤ 2 r` (F2) and
`8 ≤ r` (no arc from `L k` into the closure): some `z ∈ L k` has all heads in `L (k+1)`.
`Y = L (k-1) \ clos` is closed with `|Y| ≥ r - 1` (`clos_card`); F2 is `far_contra` with `β = r`
from the deep head; an arc `x → t` from `L k` into the closure is `far_contra` from the tail's back
head in `L (k-2)` with `β = r` (`t` a tail) or `β = r - 1` (`t → c`, `c` a tail); `cv_inner_core2`
finishes. -/
theorem lawS_a2_tight {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : WideA D V L q r k u 2) (q2 : r + 2 ≤ q) (hk : 3 * k + 3 ≤ 2 * r) (r8 : 8 ≤ r)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ r ≤ (L (k+1)).card := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  set T := clos D V L k with hT
  have Tc : T.card ≤ 3 := H.clos_card q2 le_rfl
  have TW : T ⊆ L (k-1) := fun x xm => (mem_clos.mp xm).1
  set Y := L (k-1) \ T with hYdef
  have YW : Y ⊆ L (k-1) := sdiff_subset
  have Yc : Y.card + 3 ≥ r + 2 := by
    rw [hYdef, card_sdiff_of_subset TW, H.wide]; omega
  have Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ L k := by
    intro v vY z zm
    obtain ⟨vW, vT⟩ := mem_sdiff.mp vY
    have nt : outN D V v ⊆ L (k-1) ∪ L k := by
      by_contra hc; exact vT (mem_clos.mpr ⟨vW, Or.inl hc⟩)
    rcases mem_union.mp (nt zm) with h1 | h1
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, H.clos_closed q2 le_rfl vW vT h1 (mem_outN.mp zm).2⟩)
    · exact mem_union_right _ h1
  have qY : ∀ v ∈ Y, r ≤ (outN D V v).card :=
    fun v vY => H.quota (k-1) (by omega) (by omega) v (YW vY)
  obtain ⟨hY, hrY⟩ := exists_rank (D := D) Y (H.free.mono_set ((YW).trans (H.sub _)))
    (by have := card_le_card YW; rw [H.wide] at this; omega)
  have ranks : ∀ ℓ, ∃ g : ℕ → ℕ, 1 ≤ ℓ → ℓ ≤ k - 2 →
      ∀ a ∈ L ℓ, ∀ b ∈ L ℓ, D a b = true → g a < g b := by
    intro ℓ
    by_cases hl : 1 ≤ ℓ ∧ ℓ ≤ k - 2
    · obtain ⟨g, hg⟩ := exists_rank (D := D) (L ℓ) (H.free.mono_set (H.sub _))
        (by rw [H.size ℓ hl.1 hl.2]; omega)
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨id, fun a b => absurd ⟨a, b⟩ hl⟩
  choose h hh using ranks
  have size : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → (L ℓ).card = r := H.size
  have quota : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, r ≤ (outN D V v).card :=
    fun ℓ a b => H.quota ℓ a (by omega)
  have keep := H.keep
  have hN := H.narrow
  -- F2
  have F2 : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j ≤ k - 2 → y ∈ L j → False := by
    intro z zm y yo j j1 jk yj
    have far : ¬ Near D V y r z := by
      rintro ⟨m, hm, wk⟩
      exact H.free z (m+1) (by omega) (by omega)
        (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk)
    exact far_contra (a := 2) (β := r) h hh hrY size quota keep YW H.wide (by omega) Ycl qY hN
      zm far k3 le_rfl j1 jk yj (by omega)
  -- no arc from L k into the closure
  have F1N : ∀ x ∈ L k, ∀ t ∈ T, D x t = true → False := by
    intro x xm t tT arc
    obtain ⟨tW, ht⟩ := mem_clos.mp tT
    rcases ht with tt | ⟨c, cm, ct, tc⟩
    · obtain ⟨w, wo, wP⟩ := H.tail_headP q2 tW tt
      have far : ¬ Near D V w r x := by
        rintro ⟨m, hm, wk⟩
        exact H.free t (m+1+1) (by omega) (by omega)
          (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ tW) arc))
      exact far_contra (a := 2) (β := r) h hh hrY size quota keep YW H.wide (by omega) Ycl qY
        hN xm far k3 le_rfl (by omega) le_rfl wP (by omega)
    · obtain ⟨w, wo, wP⟩ := H.tail_headP q2 cm ct
      have far : ¬ Near D V w (r-1) x := by
        rintro ⟨m, hm, wk⟩
        exact H.free c (m+1+1+1) (by omega) (by omega)
          (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
            ((wk.snoc (H.sub _ tW) arc).snoc (H.sub _ cm) tc))
      exact far_contra (a := 2) (β := r - 1) h hh hrY size quota keep YW H.wide (by omega) Ycl qY
        hN xm far k3 (by omega) (by omega) le_rfl wP (by omega)
  obtain ⟨z, zm, hz⟩ := cv_inner_core2 (D := D) (V := V) (q := q) (r := r) (P := L (k-1))
    (N := L k) (T := T) (Top := L (k+1)) H.disj H.free (H.sub _) (H.sub _) H.r3
    (by rw [H.wide]; omega) (by rw [H.wide]; omega) H.narrow TW
    (fun p pm _ => H.quota (k-1) (by omega) (by omega) p pm)
    (fun p pm pT => by
      by_contra hc
      exact pT (mem_clos.mpr ⟨pm, Or.inl hc⟩))
    (fun x xP xT s sT arc => H.clos_closed q2 le_rfl xP xT (TW sT) arc sT)
    (fun x xN s sT arc => F1N x xN s sT arc)
    (by
      intro z zm y yo
      obtain ⟨j, jle, yj⟩ := H.step k (by omega) le_rfl z zm y yo
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e] at yj; exact absurd yj (H.noRoot (by omega) le_rfl zm yo)
      by_cases jk : j ≤ k - 2
      · exact (F2 z zm y yo j e jk yj).elim
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with e' | e' | e'
      · rw [e'] at yj; exact mem_union_left _ (mem_union_left _ yj)
      · rw [e'] at yj; exact mem_union_left _ (mem_union_right _ yj)
      · rw [e'] at yj; exact mem_union_right _ yj)
    ne
  exact ⟨z, zm, hz, (H.quota k (by omega) le_rfl z zm).trans (card_le_card hz)⟩

#print axioms cv_inner_core2
#print axioms lawS_a2_tight


/-! ## Law S, part 5 (claude, 30 Nov): two adjacent unit-wide layers below the top.
`WideU` is `WideH` without `narrow` (applied one level down, at `U = L (m-1)`); `WideC` adds `W = L m`
of width `r + 1` and the top `L (m+1)`. `lawS_C_slack3`: clean vertex at `q ≥ r + 3`, no range condition.
The slack-two version `lawS_C_slack2` is in claude_LawS4.lean (it uses `ExtUniformFar.uniform_cv_step`). -/

structure WideU (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  rq : r + 1 ≤ q
  k3 : 3 ≤ k
  kr : k ≤ r
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r
  wide : (L (k-1)).card = r + 1
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  predW : ∀ c ∈ L (k-1), ∃ v ∈ L (k-2), D v c = true
  predN : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true
  disj : Disjoint (L (k-1)) (L k)

namespace WideU
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem noRoot (H : WideU D V L q r k u) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  have := H.kr; have := H.rq
  exact H.free y (i+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)

/-- **The flat prefix is forward-closed** (slack `≥ 1`): a lowest tail `v ∈ L i` with back head
`y ∈ L j` is reached from `y` within `r` (`far_low`), closing a walk of length `≤ r + 1`. -/
theorem keep (H : WideU D V L q r k u) :
    ∀ i, 1 ≤ i → i ≤ k - 2 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro i1 ik v vm y ym
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  obtain ⟨j, jle, yj⟩ := H.step i i1 (by omega) v vm y ym
  by_cases hj : j = i ∨ j = i + 1
  · rcases hj with e | e
    · rw [e] at yj; exact mem_union_left _ yj
    · rw [e] at yj; exact mem_union_right _ yj
  exfalso
  have j0 : j ≠ 0 := by
    intro e; rw [e] at yj; exact H.noRoot i1 (by omega) vm ym yj
  have ji : j < i := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (i+1-2)) (H.free.mono_set (H.sub _))
    (by rw [H.size (i+1-2) (by omega) (by omega)]; omega)
  have vm' : v ∈ L (i + 1 - 1) := by rwa [show i + 1 - 1 = i by omega]
  obtain ⟨w, wm, nw, lw⟩ := far_low (k := i+1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i' a b => H.size i' (by omega) (by omega))
    (fun i' a b => H.quota i' (by omega) (by omega))
    (fun i' a b => IH i' (by omega) (by omega) (by omega))
    h0 hr yj vm' (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free v (n+1) (by omega) (by omega) (.step (H.sub j yj) (mem_outN.mp ym).2 wk))
  have hY : ∀ x ∈ L (i+1-2), outN D V x ⊆ L (i+1-2) ∪ L i := by
    intro x xm
    have := IH (i+1-2) (by omega) (by omega) (by omega) x xm
    rwa [show i + 1 - 2 + 1 = i by omega] at this
  have z0 : (outN D V w ∩ L (i+1-2)).card = 0 := by
    have := Y_in_le hr (V := V) wm; omega
  exact nw (Y_fan0 hY (H.quota _ (by omega) (by omega)) (H.size i i1 (by omega)) wm z0 v vm)

/-- **Reach into the wide layer.** `y ∈ L j` (`j ≤ k - 2`), `E` containing a vertex `p'` of
`L (k-1)` with a predecessor in `L (k-2)`, and no vertex of `L (k-2)` reached from `y` within
`r - 1` points into `E`. Then `|L (k-1) \ E| ≥ r` and `y` reaches all of `L (k-1) \ E` within
`r - 1`. -/
theorem rw_reach (H : WideU D V L q r k u) {y j : ℕ} (j1 : 1 ≤ j) (jk : j ≤ k - 2)
    (ym : y ∈ L j) (E : Finset ℕ) {v' p' : ℕ} (v'm : v' ∈ L (k-2)) (p'E : p' ∈ E)
    (p'W : p' ∈ L (k-1)) (arc : D v' p' = true)
    (nop : ∀ v ∈ L (k-2), ∀ n, n ≤ r - 1 → Walk D V y v n → ∀ e ∈ E, ¬ D v e = true) :
    r ≤ (L (k-1) \ E).card ∧ ∀ x ∈ L (k-1), x ∉ E → Near D V y (r-1) x := by
  classical
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  have hP := H.size (k-2) (by omega) le_rfl
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set (H.sub _)) (by omega)
  have v'far : ∀ n, n ≤ r - 1 → ¬ Walk D V y v' n :=
    fun n hn wk => nop v' v'm n hn wk p' p'E arc
  obtain ⟨s, sm, ns, sk⟩ : ∃ s ∈ L (k-2), Near D V y (r-2) s ∧
      ∀ x ∈ L (k-2), ¬ D s x = true := by
    rcases eq_or_lt_of_le jk with e | lt
    · rw [e] at ym
      have v'R : v' ∉ Rch D (L (k-2)) y := by
        intro hv
        obtain ⟨n, hn, wk⟩ := Rch_short hr ym hv
        exact v'far n (by omega) (wk.mono (H.sub _))
      have Rc : (Rch D (L (k-2)) y).card + 1 ≤ r := by
        have : Rch D (L (k-2)) y ⊆ (L (k-2)).erase v' := fun x xm =>
          mem_erase.mpr ⟨fun ex => v'R (ex ▸ xm), Rch_sub xm⟩
        have := card_le_card this
        rw [card_erase_of_mem v'm, hP] at this
        have := card_pos.mpr ⟨y, Rch_self (D := D) ym⟩
        omega
      obtain ⟨s, sm, ns, sk⟩ := Rch_sink (H.sub (k-2)) hr ym
      exact ⟨s, Rch_sub sm, ns.mono (by omega), sk⟩
    · have e1 : k - 1 - 1 = k - 2 := by omega
      have rr := rigid_reach (k := k-1) (j := j) L H.free H.sub (by omega) (by omega) (by omega)
        (by omega) (fun i a b => H.size i (by omega) (by omega))
        (fun i a b => H.quota i (by omega) (by omega))
        (fun i a b => H.keep i (by omega) (by omega)) ym (by rw [e1]; exact v'm)
        (fun ⟨n, hn, wk⟩ => v'far n hn wk)
      rw [e1] at rr
      have Ene : ((L (k-2)).erase v').Nonempty := by
        rw [← card_pos, card_erase_of_mem v'm, hP]; omega
      obtain ⟨s, sm, sk⟩ := top_sink (D := D) (h := h)
        (fun x xm y ym arc => hr x (mem_of_mem_erase xm) y (mem_of_mem_erase ym) arc) Ene
      obtain ⟨n, hn, wk⟩ := rr s (mem_of_mem_erase sm) (ne_of_mem_erase sm)
      refine ⟨s, mem_of_mem_erase sm, ⟨n, by omega, wk⟩, fun x xm arc => ?_⟩
      by_cases ex : x = v'
      · rw [ex] at arc
        exact v'far (n+1) (by omega) (wk.snoc (H.sub _ v'm) arc)
      · exact sk x (mem_erase.mpr ⟨ex, xm⟩) arc
  obtain ⟨n0, hn0, wk0⟩ := ns
  have keepS : outN D V s ⊆ L (k-1) \ E := by
    intro x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact mem_sdiff.mpr ⟨h1, fun xE => nop s sm n0 (by omega) wk0 x xE (mem_outN.mp xm).2⟩
  have qs := H.quota (k-2) (by omega) (by omega) s sm
  have small : (L (k-1) \ E).card ≤ r := by
    have : L (k-1) \ E ⊆ (L (k-1)).erase p' := fun x xm =>
      mem_erase.mpr ⟨fun ex => (mem_sdiff.mp xm).2 (ex ▸ p'E), (mem_sdiff.mp xm).1⟩
    have := card_le_card this
    rw [card_erase_of_mem p'W, H.wide] at this
    omega
  have eq := eq_of_subset_of_card_le keepS (small.trans qs)
  refine ⟨qs.trans (card_le_card keepS), fun x xm xE => ?_⟩
  have : x ∈ outN D V s := by rw [eq]; exact mem_sdiff.mpr ⟨xm, xE⟩
  exact ⟨n0 + 1, by omega, wk0.snoc (mem_outN.mp this).1 (mem_outN.mp this).2⟩

/-- A tail of `L (k-1)` has a back head in `L 1 … L (k-2)`. -/
theorem tail_head (H : WideU D V L q r k u) {c : ℕ} (cm : c ∈ L (k-1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j ≤ k - 2 ∧ w ∈ L j := by
  have k3 := H.k3
  obtain ⟨w, wo, wn⟩ := not_subset.mp ct
  obtain ⟨j, jle, wj⟩ := H.step (k-1) (by omega) (by omega) c cm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at wj; exact absurd wj (H.noRoot (i := k-1) (by omega) (by omega) cm wo)
    · exact e
  · by_contra hc
    rcases (show j = k - 1 ∨ j = k by omega) with e | e
    · rw [e] at wj; exact wn (mem_union_left _ wj)
    · rw [e] at wj; exact wn (mem_union_right _ wj)

/-- **F1 (slack `≥ 2`)**: no arc from `L (k-1) ∪ L k` into a tail of `L (k-1)`. -/
theorem noIntoTail (H : WideU D V L q r k u) (q2 : r + 2 ≤ q) {c x : ℕ} (cm : c ∈ L (k-1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) (xm : x ∈ L (k-1) ∪ L k) (arc : D x c = true) :
    False := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have cV := H.sub _ cm
  have cw := (mem_outN.mp wo).2
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  obtain ⟨-, reach⟩ := H.rw_reach j1 jk wj {c} v'm (mem_singleton_self c) cm v'c (by
    intro v vm n hn wk e eE ve
    rw [mem_singleton.mp eE] at ve
    exact H.free c (n+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV ve)))
  rcases mem_union.mp xm with xW | xN
  · have xc : x ≠ c := by
      rintro rfl; exact H.free x 1 le_rfl (by omega) (.step cV arc (.refl x))
    obtain ⟨m, hm, wk⟩ := reach x xW (by simpa using xc)
    exact H.free c (m+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV arc))
  · obtain ⟨x', x'W, x'x⟩ := H.predN x xN
    have xV := H.sub _ xN
    have x'c : x' ≠ c := by
      rintro rfl
      exact H.free x' 2 (by omega) (by omega) (.step xV x'x (.step cV arc (.refl x')))
    obtain ⟨m, hm, wk⟩ := reach x' x'W (by simpa using x'c)
    exact H.free c (m+1+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 cw ((wk.snoc xV x'x).snoc cV arc))

/-- **Back heads one layer down (slack `≥ 2`)**: every back head of a vertex of `L (k-1)` lies in
`L (k-2)` (`far_low` with `N = r` reaches every vertex of `L (k-2)`, the predecessor included). -/
theorem tail_back (H : WideU D V L q r k u) (q2 : r + 2 ≤ q) {c w j : ℕ} (cm : c ∈ L (k-1))
    (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jk : j ≤ k - 2) (wj : w ∈ L j) : j = k - 2 := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  by_contra hj
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  have e1 : k - 1 - 1 = k - 2 := by omega
  have e2 : k - 1 - 2 = k - 3 := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (k-1-2)) (H.free.mono_set (H.sub _))
    (by rw [e2, H.size (k-3) (by omega) (by omega)]; omega)
  obtain ⟨x, xm, nx, lx⟩ := far_low (k := k-1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i a b => H.size i (by omega) (by omega))
    (fun i a b => H.quota i (by omega) (by omega))
    (fun i a b => H.keep i (by omega) (by omega))
    h0 hr wj (by rw [e1]; exact v'm) (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free c (n+1+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) v'c)))
  have hY : ∀ y ∈ L (k-1-2), outN D V y ⊆ L (k-1-2) ∪ L (k-2) := by
    intro y ym
    rw [e2] at ym ⊢
    have := H.keep (k-3) (by omega) (by omega) y ym
    rwa [show k - 3 + 1 = k - 2 by omega] at this
  have z0 : (outN D V x ∩ L (k-1-2)).card = 0 := by
    have := Y_in_le hr (V := V) xm; omega
  exact nx (Y_fan0 hY (fun y ym => H.quota (k-1-2) (by omega) (by omega) y ym)
    (H.size (k-2) (by omega) le_rfl) xm z0 v' v'm)

/-- A tail's back head lies in `L (k-2)` (slack `≥ 2`). -/
theorem tail_headP (H : WideU D V L q r k u) (q2 : r + 2 ≤ q) {c : ℕ} (cm : c ∈ L (k-1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) : ∃ w ∈ outN D V c, w ∈ L (k-2) := by
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have := H.tail_back q2 cm wo j1 jk wj
  rw [this] at wj
  exact ⟨w, wo, wj⟩

/-- **At most one tail (slack `≥ 2`).** The in-layer reach sets of the two back heads are
disjoint (a common sink would miss both tails), so the two sinks are reached within `r - 2`
together, and each points to the other tail: a closed walk of length `≤ r + 2`. -/
theorem tail_unique (H : WideU D V L q r k u) (q2 : r + 2 ≤ q) {c1 c2 : ℕ}
    (c1m : c1 ∈ L (k-1)) (c2m : c2 ∈ L (k-1))
    (t1 : ¬ outN D V c1 ⊆ L (k-1) ∪ L k) (t2 : ¬ outN D V c2 ⊆ L (k-1) ∪ L k) : c1 = c2 := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  by_contra ne
  obtain ⟨w1, w1o, w1P⟩ := H.tail_headP q2 c1m t1
  obtain ⟨w2, w2o, w2P⟩ := H.tail_headP q2 c2m t2
  have hP := H.size (k-2) (by omega) le_rfl
  have PV := H.sub (k-2)
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set PV) (by omega)
  have miss : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∀ v ∈ Rch D (L (k-2)) w, ¬ D v c = true := by
    intro c w cm wo wP v vm vc
    obtain ⟨n, hn, wk⟩ := Rch_short hr wP vm
    exact H.free c (n+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.mono PV).snoc (H.sub _ cm) vc))
  have headW : ∀ s ∈ L (k-2), (∀ x ∈ L (k-2), ¬ D s x = true) → outN D V s ⊆ L (k-1) := by
    intro s sm sk x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact h1
  have disjR : Disjoint (Rch D (L (k-2)) w1) (Rch D (L (k-2)) w2) := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have Xne := nonempty_iff_ne_empty.mpr hne
    obtain ⟨σ, σm, σk⟩ := top_sink (D := D) (h := h)
      (fun x xm y ym arc => hr x (Rch_sub (mem_inter.mp xm).1) y
        (Rch_sub (mem_inter.mp ym).1) arc) Xne
    obtain ⟨σ1, σ2⟩ := mem_inter.mp σm
    have σP := Rch_sub σ1
    have sub2 : outN D V σ ⊆ ((L (k-1)).erase c1).erase c2 := by
      intro x xm
      have xW := headW σ σP (fun x xP arc => σk x (mem_inter.mpr
        ⟨Rch_closed σ1 xP arc, Rch_closed σ2 xP arc⟩) arc) xm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, xW⟩⟩
      · rintro rfl; exact miss c2m w2o w2P σ σ2 (mem_outN.mp xm).2
      · rintro rfl; exact miss c1m w1o w1P σ σ1 (mem_outN.mp xm).2
    have := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, c2m⟩), card_erase_of_mem c1m,
      H.wide] at this
    have := H.quota (k-2) (by omega) (by omega) σ σP
    omega
  have sumR : (Rch D (L (k-2)) w1).card + (Rch D (L (k-2)) w2).card ≤ r := by
    rw [← card_union_of_disjoint disjR, ← hP]
    exact card_le_card (union_subset Rch_sub Rch_sub)
  have pos1 := card_pos.mpr ⟨w1, Rch_self (D := D) w1P⟩
  have pos2 := card_pos.mpr ⟨w2, Rch_self (D := D) w2P⟩
  have fanS : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∃ s ∈ L (k-2), Near D V w ((Rch D (L (k-2)) w).card - 1) s ∧
        ∀ x ∈ L (k-1), x ≠ c → D s x = true := by
    intro c w cm wo wP
    obtain ⟨s, sm, ns, sk⟩ := Rch_sink PV hr wP
    refine ⟨s, Rch_sub sm, ns, ?_⟩
    have s1 : outN D V s ⊆ (L (k-1)).erase c := by
      intro x xm
      refine mem_erase.mpr ⟨?_, headW s (Rch_sub sm) sk xm⟩
      rintro rfl; exact miss cm wo wP s sm (mem_outN.mp xm).2
    have qs := H.quota (k-2) (by omega) (by omega) s (Rch_sub sm)
    have eq := eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem cm, H.wide]; omega)
    intro x xm xc
    have : x ∈ outN D V s := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
    exact (mem_outN.mp this).2
  obtain ⟨s1, -, ⟨m1, hm1, wk1⟩, f1⟩ := fanS c1m w1o w1P
  obtain ⟨s2, -, ⟨m2, hm2, wk2⟩, f2⟩ := fanS c2m w2o w2P
  have a12 := f1 c2 c2m (Ne.symm ne)
  have a21 := f2 c1 c1m ne
  have W12 : Walk D V w1 w2 (m1 + 1 + 1) :=
    (wk1.snoc (H.sub _ c2m) a12).snoc (mem_outN.mp w2o).1 (mem_outN.mp w2o).2
  have W21 : Walk D V w2 c1 (m2 + 1) := wk2.snoc (H.sub _ c1m) a21
  exact H.free c1 (m1 + 1 + 1 + (m2 + 1) + 1) (by omega) (by omega)
    (.step (mem_outN.mp w1o).1 (mem_outN.mp w1o).2 (W12.append W21))

end WideU

/-- **Two adjacent unit-wide layers below the top.** `U = L (m-1)` and `W = L m` of width `r + 1`,
flat forward-closed `L 1 … L (m-2)` (from `WideU`), top `N = L (m+1)` of width `≤ r`, slack `q ≥ r + 3`. -/
structure WideC (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r m u : ℕ) : Prop
    extends WideU D V L q r m u where
  q2 : r + 2 ≤ q
  wideW : (L m).card = r + 1
  narrowN : (L (m+1)).card ≤ r
  depthN : ∀ x ∈ L (m+1), Walk D V u x (m+1)
  quotaN : ∀ v ∈ L (m+1), r ≤ (outN D V v).card
  stepN : ∀ v ∈ L (m+1), ∀ x ∈ outN D V v, ∃ j, j ≤ m + 2 ∧ x ∈ L j
  predT : ∀ z ∈ L (m+1), ∃ p ∈ L m, D p z = true
  disjT : Disjoint (L m) (L (m+1))

namespace WideC
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m u : ℕ}

/-- A tail of `W` has a back head in `L 1 … L (m-1)`. -/
theorem tW_head (H : WideC D V L q r m u) {c : ℕ} (cm : c ∈ L m)
    (ct : ¬ outN D V c ⊆ L m ∪ L (m+1)) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j ≤ m - 1 ∧ w ∈ L j := by
  have k3 := H.k3
  obtain ⟨w, wo, wn⟩ := not_subset.mp ct
  obtain ⟨j, jle, wj⟩ := H.step m (by omega) le_rfl c cm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at wj; exact absurd wj (H.toWideU.noRoot (i := m) (by omega) le_rfl cm wo)
    · exact e
  · by_contra hc
    rcases (show j = m ∨ j = m + 1 by omega) with e | e
    · rw [e] at wj; exact wn (mem_union_left _ wj)
    · rw [e] at wj; exact wn (mem_union_right _ wj)

/-- Walks inside `U` from a non-tail of `U` end at non-tails (nothing in `U` points to a tail). -/
theorem ntU_walk (H : WideC D V L q r m u) (q2 : r + 2 ≤ q) :
    ∀ {a b n : ℕ}, Walk D (L (m-1)) a b n → a ∈ L (m-1) →
      outN D V a ⊆ L (m-1) ∪ L m → outN D V b ⊆ L (m-1) ∪ L m := by
  intro a b n wk
  induction wk with
  | refl a => exact fun _ h => h
  | @step a b c k hb hab _ ih =>
    intro ha _
    refine ih hb ?_
    by_contra hc
    exact H.toWideU.noIntoTail q2 hb hc (mem_union_left _ ha) hab

/-- **Sink in `U`.** A start `y ∈ L j` (`1 ≤ j ≤ m-1`, not a tail of `U`) with no walk of length
`≤ r + 1` into a nonempty `F ⊆ W` reaches, within `r - 1`, a vertex of `U` with all heads in `W \ F`. -/
theorem usink (H : WideC D V L q r m u) {y j : ℕ} {F : Finset ℕ} (j1 : 1 ≤ j) (jm : j ≤ m - 1)
    (yj : y ∈ L j) (ynt : j = m - 1 → outN D V y ⊆ L (m-1) ∪ L m)
    (FW : F ⊆ L m) (Fne : F.Nonempty)
    (hfar : ∀ f ∈ F, ∀ n, n ≤ r + 1 → ¬ Walk D V y f n) :
    ∃ s ∈ L (m-1), Near D V y (r-1) s ∧ outN D V s ⊆ L m \ F := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3; have q2c := H.q2
  have q2 : r + 2 ≤ q := by omega
  have hU := H.wide
  obtain ⟨f0, f0F⟩ := Fne
  obtain ⟨e0, e0m, e0f⟩ := H.predN f0 (FW f0F)
  have headsU : ∀ s ∈ L (m-1), outN D V s ⊆ L (m-1) ∪ L m → ∀ n, n ≤ r - 1 →
      Walk D V y s n → (∀ x ∈ L (m-1), ¬ D s x = true) → outN D V s ⊆ L m \ F := by
    intro s sm snt n hn wk sk x xo
    rcases mem_union.mp (snt xo) with h1 | h1
    · exact absurd (mem_outN.mp xo).2 (sk x h1)
    · exact mem_sdiff.mpr ⟨h1, fun xF => hfar x xF (n+1) (by omega)
        (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)⟩
  rcases eq_or_lt_of_le jm with e | lt
  · rw [e] at yj
    have ynt' := ynt e
    obtain ⟨h, hr⟩ := exists_rank (D := D) (L (m-1)) (H.free.mono_set (H.sub _)) (by omega)
    have e0R : e0 ∉ Rch D (L (m-1)) y := by
      intro hv
      obtain ⟨n, hn, wk⟩ := Rch_short hr yj hv
      exact hfar f0 f0F (n+1) (by omega) ((wk.mono (H.sub _)).snoc (H.sub _ (FW f0F)) e0f)
    have Rc : (Rch D (L (m-1)) y).card ≤ r := by
      have : Rch D (L (m-1)) y ⊆ (L (m-1)).erase e0 := fun x xm =>
        mem_erase.mpr ⟨fun ex => e0R (ex ▸ xm), Rch_sub xm⟩
      have := card_le_card this
      rw [card_erase_of_mem e0m, hU] at this
      omega
    obtain ⟨s, sR, ⟨n, hn, wk⟩, sk⟩ := Rch_sink (H.sub (m-1)) hr yj
    obtain ⟨-, n', wk'⟩ := mem_Rch.mp sR
    have snt := H.ntU_walk q2 wk' yj ynt'
    exact ⟨s, Rch_sub sR, ⟨n, by omega, wk⟩, headsU s (Rch_sub sR) snt n (by omega) wk sk⟩
  · set E := (L (m-1)).filter (fun e => ∃ f ∈ F, D e f = true) with hE
    have e0E : e0 ∈ E := mem_filter.mpr ⟨e0m, f0, f0F, e0f⟩
    obtain ⟨v', v'm, v'e⟩ := H.predW e0 e0m
    obtain ⟨big, reach⟩ := H.toWideU.rw_reach j1 (by omega) yj E v'm e0E e0m v'e (by
      intro v vm n hn wk e eE ve
      obtain ⟨-, f, fF, ef⟩ := mem_filter.mp eE
      exact hfar f fF (n+1+1) (by omega)
        ((wk.snoc (H.sub _ (mem_filter.mp eE).1) ve).snoc (H.sub _ (FW fF)) ef))
    obtain ⟨h, hr⟩ := exists_rank (D := D) (L (m-1)) (H.free.mono_set (H.sub _)) (by omega)
    set X := (L (m-1) \ E).filter (fun x => outN D V x ⊆ L (m-1) ∪ L m) with hX
    have Xne : X.Nonempty := by
      obtain ⟨a, am, b, bm, ab⟩ := one_lt_card.mp (show 1 < (L (m-1) \ E).card by omega)
      by_cases ha : outN D V a ⊆ L (m-1) ∪ L m
      · exact ⟨a, mem_filter.mpr ⟨am, ha⟩⟩
      by_cases hb : outN D V b ⊆ L (m-1) ∪ L m
      · exact ⟨b, mem_filter.mpr ⟨bm, hb⟩⟩
      exact absurd (H.toWideU.tail_unique q2 (mem_sdiff.mp am).1 (mem_sdiff.mp bm).1 ha hb) ab
    have XU : X ⊆ L (m-1) := fun x xm => (mem_sdiff.mp (mem_filter.mp xm).1).1
    obtain ⟨s, sX, sk⟩ := top_sink (D := D) (h := h)
      (fun x xm w wm arc => hr x (XU xm) w (XU wm) arc) Xne
    obtain ⟨sUE, snt⟩ := mem_filter.mp sX
    obtain ⟨sU, sE⟩ := mem_sdiff.mp sUE
    obtain ⟨n, hn, wk⟩ := reach s sU sE
    refine ⟨s, sU, ⟨n, hn, wk⟩, headsU s sU snt n hn wk ?_⟩
    intro x xU arc
    by_cases xE : x ∈ E
    · obtain ⟨-, f, fF, xf⟩ := mem_filter.mp xE
      exact hfar f fF (n+1+1) (by omega) ((wk.snoc (H.sub _ xU) arc).snoc (H.sub _ (FW fF)) xf)
    by_cases xt : outN D V x ⊆ L (m-1) ∪ L m
    · exact sk x (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xU, xE⟩, xt⟩) arc
    · exact H.toWideU.noIntoTail q2 xU xt (mem_union_left _ sU) arc

/-- **Fan vertex of a tail of `W`.** A tail `c ∈ W` has a back head `w` and a vertex `s ∈ U`
reached from `w` within `r - 1` that points to every vertex of `W \ {c}`. -/
theorem fan (H : WideC D V L q r m u) {c : ℕ} (cm : c ∈ L m)
    (ct : ¬ outN D V c ⊆ L m ∪ L (m+1)) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j ≤ m - 1 ∧ w ∈ L j ∧ ∃ s ∈ L (m-1), Near D V w (r-1) s ∧
      ∀ x ∈ L m, x ≠ c → D s x = true := by
  classical
  have r3 := H.r3; have q2c := H.q2; have k3 := H.k3
  obtain ⟨w, wo, j, j1, jm, wj⟩ := H.tW_head cm ct
  obtain ⟨s, sU, ns, hs⟩ := H.usink (F := {c}) j1 jm wj (by
      intro e
      by_contra hc
      rw [e] at wj
      exact H.toWideU.noIntoTail (by omega) wj hc (mem_union_right _ cm) (mem_outN.mp wo).2)
    (singleton_subset_iff.mpr cm) (singleton_nonempty c) (by
      intro f fF n hn wk
      rw [mem_singleton.mp fF] at wk
      exact H.free c (n+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 wk))
  refine ⟨w, wo, j, j1, jm, wj, s, sU, ns, ?_⟩
  have qs := H.quota (m-1) (by omega) (by omega) s sU
  have eq := eq_of_subset_of_card_le hs (by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr cm), card_singleton, H.wideW]; omega)
  intro x xm xc
  have : x ∈ outN D V s := by rw [eq]; exact mem_sdiff.mpr ⟨xm, by simpa using xc⟩
  exact (mem_outN.mp this).2

/-- A tail of `W` has no in-neighbour in `W`. -/
theorem noInW (H : WideC D V L q r m u) {c t : ℕ} (cm : c ∈ L m)
    (ct : ¬ outN D V c ⊆ L m ∪ L (m+1)) (tm : t ∈ L m) (arc : D t c = true) : False := by
  have q2c := H.q2; have r3 := H.r3
  obtain ⟨w, wo, j, -, -, -, s, -, ⟨n, hn, wk⟩, hs⟩ := H.fan cm ct
  have tc : t ≠ c := by
    rintro rfl; exact H.free t 1 le_rfl (by omega) (.step (H.sub _ tm) arc (.refl t))
  exact H.free c (n+1+1+1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
      ((wk.snoc (H.sub _ tm) (hs t tm tc)).snoc (H.sub _ cm) arc))

/-- No arc from the top `N` into a tail of `W` (slack `≥ 3`). -/
theorem noNT (H : WideC D V L q r m u) (q3 : r + 3 ≤ q) {c z : ℕ} (cm : c ∈ L m)
    (ct : ¬ outN D V c ⊆ L m ∪ L (m+1)) (zm : z ∈ L (m+1)) (arc : D z c = true) : False := by
  have q2c := H.q2; have r3 := H.r3
  obtain ⟨p, pm, pz⟩ := H.predT z zm
  by_cases pc : p = c
  · rw [pc] at pz
    exact H.free c 2 (by omega) (by omega)
      (.step (H.sub _ zm) pz (.step (H.sub _ cm) arc (.refl c)))
  obtain ⟨w, wo, j, -, -, -, s, -, ⟨n, hn, wk⟩, hs⟩ := H.fan cm ct
  exact H.free c (n+1+1+1+1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
      (((wk.snoc (H.sub _ pm) (hs p pm pc)).snoc (H.sub _ zm) pz).snoc (H.sub _ cm) arc))

/-- Three distinct tails of `W` with back heads in `U` are impossible (slack `≥ 2`): their reach
sets in `U` are pairwise disjoint, so two of them have total size `≤ r`, and the two fan vertices
close a walk of length `≤ r + 2`. -/
theorem mutual3 (H : WideC D V L q r m u) {c1 c2 c3 w1 w2 w3 : ℕ} (c1m : c1 ∈ L m)
    (c2m : c2 ∈ L m) (c3m : c3 ∈ L m) (ne : c1 ≠ c2) (n13 : c1 ≠ c3) (n23 : c2 ≠ c3)
    (w1o : w1 ∈ outN D V c1) (w2o : w2 ∈ outN D V c2) (w3o : w3 ∈ outN D V c3)
    (w1U : w1 ∈ L (m-1)) (w2U : w2 ∈ L (m-1)) (w3U : w3 ∈ L (m-1)) : False := by
  classical
  have r3 := H.r3; have q2c := H.q2; have k3 := H.k3
  have q2 : r + 2 ≤ q := by omega
  have hP := H.wide
  have PV := H.sub (m-1)
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (m-1)) (H.free.mono_set PV) (by omega)
  have ntw : ∀ {c w : ℕ}, c ∈ L m → w ∈ outN D V c → w ∈ L (m-1) →
      outN D V w ⊆ L (m-1) ∪ L m := by
    intro c w cm wo wU; by_contra hc
    exact H.toWideU.noIntoTail q2 wU hc (mem_union_right _ cm) (mem_outN.mp wo).2
  have miss : ∀ {c w : ℕ}, c ∈ L m → w ∈ outN D V c → w ∈ L (m-1) →
      ∀ v ∈ Rch D (L (m-1)) w, ¬ D v c = true := by
    intro c w cm wo wP v vm vc
    obtain ⟨n, hn, wk⟩ := Rch_short hr wP vm
    exact H.free c (n+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.mono PV).snoc (H.sub _ cm) vc))
  have ntR : ∀ {c w : ℕ}, c ∈ L m → w ∈ outN D V c → w ∈ L (m-1) →
      ∀ v ∈ Rch D (L (m-1)) w, outN D V v ⊆ L (m-1) ∪ L m := by
    intro c w cm wo wP v vm
    obtain ⟨-, n, wk⟩ := mem_Rch.mp vm
    exact H.ntU_walk q2 wk wP (ntw cm wo wP)
  have headW : ∀ s ∈ L (m-1), outN D V s ⊆ L (m-1) ∪ L m →
      (∀ x ∈ L (m-1), ¬ D s x = true) → outN D V s ⊆ L m := by
    intro s sm snt sk x xm
    rcases mem_union.mp (snt xm) with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact h1
  have disjR : ∀ {c1 c2 w1 w2 : ℕ}, c1 ∈ L m → c2 ∈ L m → c1 ≠ c2 → w1 ∈ outN D V c1 →
      w2 ∈ outN D V c2 → w1 ∈ L (m-1) → w2 ∈ L (m-1) →
      Disjoint (Rch D (L (m-1)) w1) (Rch D (L (m-1)) w2) := by
    intro c1 c2 w1 w2 c1m c2m ne w1o w2o w1U w2U
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have Xne := nonempty_iff_ne_empty.mpr hne
    obtain ⟨σ, σm, σk⟩ := top_sink (D := D) (h := h)
      (fun x xm y ym arc => hr x (Rch_sub (mem_inter.mp xm).1) y
        (Rch_sub (mem_inter.mp ym).1) arc) Xne
    obtain ⟨σ1, σ2⟩ := mem_inter.mp σm
    have σP := Rch_sub σ1
    have sub2 : outN D V σ ⊆ ((L m).erase c1).erase c2 := by
      intro x xm
      have xW := headW σ σP (ntR c1m w1o w1U σ σ1) (fun x xP arc => σk x (mem_inter.mpr
        ⟨Rch_closed σ1 xP arc, Rch_closed σ2 xP arc⟩) arc) xm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, xW⟩⟩
      · rintro rfl; exact miss c2m w2o w2U σ σ2 (mem_outN.mp xm).2
      · rintro rfl; exact miss c1m w1o w1U σ σ1 (mem_outN.mp xm).2
    have := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, c2m⟩), card_erase_of_mem c1m,
      H.wideW] at this
    have := H.quota (m-1) (by omega) (by omega) σ σP
    omega
  have d12 := disjR c1m c2m ne w1o w2o w1U w2U
  have d13 := disjR c1m c3m n13 w1o w3o w1U w3U
  have d23 := disjR c2m c3m n23 w2o w3o w2U w3U
  have sumR : (Rch D (L (m-1)) w1).card + (Rch D (L (m-1)) w2).card +
      (Rch D (L (m-1)) w3).card ≤ r + 1 := by
    rw [← card_union_of_disjoint d12, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨d13, d23⟩),
      ← hP]
    exact card_le_card (union_subset (union_subset Rch_sub Rch_sub) Rch_sub)
  have pos3 := card_pos.mpr ⟨w3, Rch_self (D := D) w3U⟩
  have pos1 := card_pos.mpr ⟨w1, Rch_self (D := D) w1U⟩
  have pos2 := card_pos.mpr ⟨w2, Rch_self (D := D) w2U⟩
  have fanS : ∀ {c w : ℕ}, c ∈ L m → w ∈ outN D V c → w ∈ L (m-1) →
      ∃ s ∈ L (m-1), Near D V w ((Rch D (L (m-1)) w).card - 1) s ∧
        ∀ x ∈ L m, x ≠ c → D s x = true := by
    intro c w cm wo wP
    obtain ⟨s, sm, ns, sk⟩ := Rch_sink PV hr wP
    refine ⟨s, Rch_sub sm, ns, ?_⟩
    have s1 : outN D V s ⊆ (L m).erase c := by
      intro x xm
      refine mem_erase.mpr ⟨?_, headW s (Rch_sub sm) (ntR cm wo wP s sm) sk xm⟩
      rintro rfl; exact miss cm wo wP s sm (mem_outN.mp xm).2
    have qs := H.quota (m-1) (by omega) (by omega) s (Rch_sub sm)
    have eq := eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem cm, H.wideW]; omega)
    intro x xm xc
    have : x ∈ outN D V s := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
    exact (mem_outN.mp this).2
  obtain ⟨s1, -, ⟨m1, hm1, wk1⟩, f1⟩ := fanS c1m w1o w1U
  obtain ⟨s2, -, ⟨m2, hm2, wk2⟩, f2⟩ := fanS c2m w2o w2U
  have a12 := f1 c2 c2m (Ne.symm ne)
  have a21 := f2 c1 c1m ne
  have W12 : Walk D V w1 w2 (m1 + 1 + 1) :=
    (wk1.snoc (H.sub _ c2m) a12).snoc (mem_outN.mp w2o).1 (mem_outN.mp w2o).2
  have W21 : Walk D V w2 c1 (m2 + 1) := wk2.snoc (H.sub _ c1m) a21
  exact H.free c1 (m1 + 1 + 1 + (m2 + 1) + 1) (by omega) (by omega)
    (.step (mem_outN.mp w1o).1 (mem_outN.mp w1o).2 (W12.append W21))

/-- A tail of `W` with a deep back head excludes two further tails: their fan vertices are two
distinct `U`-in-neighbours of it, but `rw_reach` leaves it only one. -/
theorem deep_kill (H : WideC D V L q r m u) {c c' c'' w j : ℕ} (cm : c ∈ L m)
    (c'm : c' ∈ L m) (c''m : c'' ∈ L m)
    (ct' : ¬ outN D V c' ⊆ L m ∪ L (m+1)) (ct'' : ¬ outN D V c'' ⊆ L m ∪ L (m+1))
    (n1 : c' ≠ c) (n2 : c'' ≠ c) (n3 : c' ≠ c'')
    (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jm : j ≤ m - 2) (wj : w ∈ L j) : False := by
  classical
  have r3 := H.r3; have q2c := H.q2; have k3 := H.k3
  set E := (L (m-1)).filter (fun e => D e c = true) with hE
  obtain ⟨e0, e0m, e0c⟩ := H.predN c cm
  have e0E : e0 ∈ E := mem_filter.mpr ⟨e0m, e0c⟩
  obtain ⟨v', v'm, v'e⟩ := H.predW e0 e0m
  obtain ⟨big, -⟩ := H.toWideU.rw_reach j1 jm wj E v'm e0E e0m v'e (by
    intro v vm n hn wk e eE ve
    exact H.free c (n+1+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
        ((wk.snoc (H.sub _ (mem_filter.mp eE).1) ve).snoc (H.sub _ cm) (mem_filter.mp eE).2)))
  have Ec : E.card ≤ 1 := by
    rw [hE]
    have := card_le_card (filter_subset (fun e => D e c = true) (L (m-1)))
    rw [card_sdiff_of_subset (filter_subset _ _), H.wide] at big; omega
  obtain ⟨w', w'o, -, -, -, -, s', s'U, ⟨n', hn', wk'⟩, hs'⟩ := H.fan c'm ct'
  obtain ⟨-, -, -, -, -, -, s'', s''U, -, hs''⟩ := H.fan c''m ct''
  have s'E : s' ∈ E := mem_filter.mpr ⟨s'U, hs' c cm (Ne.symm n1)⟩
  have s''E : s'' ∈ E := mem_filter.mpr ⟨s''U, hs'' c cm (Ne.symm n2)⟩
  have eqs := card_le_one.mp Ec s' s'E s'' s''E
  rw [← eqs] at hs''
  exact H.free c' (n'+1+1) (by omega) (by omega)
    (.step (mem_outN.mp w'o).1 (mem_outN.mp w'o).2 (wk'.snoc (H.sub _ c'm) (hs'' c' c'm n3)))

/-- **At most two tails in `W`** (slack `≥ 2`). -/
theorem tails_le_two (H : WideC D V L q r m u) :
    ((L m).filter (fun c => ¬ outN D V c ⊆ L m ∪ L (m+1))).card ≤ 2 := by
  classical
  by_contra hc
  obtain ⟨c1, c1m, c2, c2m, c3, c3m, n12, n13, n23⟩ := two_lt_card.mp (show 2 < ((L m).filter (fun c => ¬ outN D V c ⊆ L m ∪ L (m+1))).card by omega)
  obtain ⟨c1W, t1⟩ := mem_filter.mp c1m
  obtain ⟨c2W, t2⟩ := mem_filter.mp c2m
  obtain ⟨c3W, t3⟩ := mem_filter.mp c3m
  obtain ⟨w1, w1o, j1, j11, j1m, w1j, -⟩ := H.fan c1W t1
  obtain ⟨w2, w2o, j2, j21, j2m, w2j, -⟩ := H.fan c2W t2
  obtain ⟨w3, w3o, j3, j31, j3m, w3j, -⟩ := H.fan c3W t3
  rcases (show j1 ≤ m - 2 ∨ j1 = m - 1 by omega) with d1 | e1
  · exact H.deep_kill c1W c2W c3W t2 t3 (Ne.symm n12) (Ne.symm n13) n23 w1o j11 d1 w1j
  rcases (show j2 ≤ m - 2 ∨ j2 = m - 1 by omega) with d2 | e2
  · exact H.deep_kill c2W c1W c3W t1 t3 n12 (Ne.symm n23) n13 w2o j21 d2 w2j
  rcases (show j3 ≤ m - 2 ∨ j3 = m - 1 by omega) with d3 | e3
  · exact H.deep_kill c3W c1W c2W t1 t2 n13 n23 n12 w3o j31 d3 w3j
  rw [e1] at w1j; rw [e2] at w2j; rw [e3] at w3j
  exact H.mutual3 c1W c2W c3W n12 n13 n23 w1o w2o w3o w1j w2j w3j

/-- **F2 (slack `≥ 3`)**: no vertex of the top `N` has a head in `L 1 … L (m-1)`. -/
theorem noDeep (H : WideC D V L q r m u) (q3 : r + 3 ≤ q) {z y j : ℕ} (zm : z ∈ L (m+1)) (yo : y ∈ outN D V z)
    (j1 : 1 ≤ j) (jm : j ≤ m - 1) (yj : y ∈ L j) : False := by
  classical
  have r3 := H.r3; have q2c := H.q2; have k3 := H.k3; have kr := H.kr
  have zy := (mem_outN.mp yo).2
  have yV := (mem_outN.mp yo).1
  have zV := H.sub _ zm
  by_cases yt : j = m - 1 ∧ ¬ outN D V y ⊆ L (m-1) ∪ L m
  · obtain ⟨e, yt⟩ := yt
    rw [e] at yj
    obtain ⟨p, pm, pz⟩ := H.predT z zm
    obtain ⟨p', p'm, p'p⟩ := H.predN p pm
    by_cases hp : p' = y
    · rw [hp] at p'p
      exact H.free y 3 (by omega) (by omega)
        (.step (H.sub _ pm) p'p (.step zV pz (.step yV zy (.refl y))))
    obtain ⟨w, wo, j', j'1, j'm, wj'⟩ := H.toWideU.tail_head yj yt
    obtain ⟨v', v'm, v'y⟩ := H.predW y yj
    obtain ⟨-, reach⟩ := H.toWideU.rw_reach j'1 j'm wj' {y} v'm (mem_singleton_self y) yj v'y (by
      intro v vm n hn wk e eE ve
      rw [mem_singleton.mp eE] at ve
      exact H.free y (n+1+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc yV ve)))
    obtain ⟨n, hn, wk⟩ := reach p' p'm (by simpa using hp)
    exact H.free y (n+1+1+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
        (((wk.snoc (H.sub _ pm) p'p).snoc zV pz).snoc yV zy))
  have yt' : j = m - 1 → outN D V y ⊆ L (m-1) ∪ L m := by
    intro e; by_contra hc; exact yt ⟨e, hc⟩
  set F := (L m).filter (fun e => D e z = true) with hF
  have FW : F ⊆ L m := filter_subset _ _
  obtain ⟨p, pm, pz⟩ := H.predT z zm
  have pF : p ∈ F := mem_filter.mpr ⟨pm, pz⟩
  obtain ⟨s, sU, ⟨n0, hn0, wk0⟩, hs⟩ := H.usink j1 jm yj yt' FW ⟨p, pF⟩ (by
    intro f fF n hn wk
    exact H.free z (n+1+1) (by omega) (by omega) (.step yV zy (wk.snoc zV (mem_filter.mp fF).2)))
  have qs := H.quota (m-1) (by omega) (by omega) s sU
  have Fc := card_pos.mpr ⟨p, pF⟩
  have cWF : (L m \ F).card + F.card = r + 1 := by
    have := card_le_card FW
    rw [H.wideW] at this
    rw [card_sdiff_of_subset FW, H.wideW]; omega
  have eq := eq_of_subset_of_card_le hs (by omega)
  have big : r ≤ (L m \ F).card := qs.trans (card_le_card hs)
  set C := (L m).filter (fun c => ¬ outN D V c ⊆ L m ∪ L (m+1)) with hC
  have Cc : C.card ≤ 2 := H.tails_le_two
  set X := (L m \ F) \ C with hX
  have Xne : X.Nonempty := by
    rw [← card_pos, hX]
    have := card_le_card_sdiff_add_card (s := L m \ F) (t := C)
    omega
  have XW : X ⊆ L m := fun x xm => (mem_sdiff.mp (mem_sdiff.mp xm).1).1
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L m) (H.free.mono_set (H.sub _))
    (by rw [H.wideW]; omega)
  obtain ⟨t, tX, tk⟩ := top_sink (D := D) (h := h)
    (fun x xm w wm arc => hr x (XW xm) w (XW wm) arc) Xne
  obtain ⟨tWF, tC⟩ := mem_sdiff.mp tX
  obtain ⟨tW, tF⟩ := mem_sdiff.mp tWF
  have ts : D s t = true := by
    have : t ∈ outN D V s := by rw [eq]; exact tWF
    exact (mem_outN.mp this).2
  have nt : outN D V t ⊆ L m ∪ L (m+1) := by
    by_contra hc; exact tC (mem_filter.mpr ⟨tW, hc⟩)
  have heads : outN D V t ⊆ (L (m+1)).erase z := by
    intro x xo
    have tx := (mem_outN.mp xo).2
    rcases mem_union.mp (nt xo) with xW | xN
    · exfalso
      by_cases xF : x ∈ F
      · exact H.free z (n0+1+1+1+1) (by omega) (by omega)
          (.step yV zy (((wk0.snoc (H.sub _ tW) ts).snoc (H.sub _ xW) tx).snoc zV
            (mem_filter.mp xF).2))
      by_cases xC : x ∈ C
      · exact H.noInW xW (mem_filter.mp xC).2 tW tx
      · exact tk x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xW, xF⟩, xC⟩) tx
    · refine mem_erase.mpr ⟨?_, xN⟩
      rintro rfl; exact tF (mem_filter.mpr ⟨tW, tx⟩)
  have := card_le_card heads
  rw [card_erase_of_mem zm] at this
  have := H.quota m (by omega) le_rfl t tW
  have := H.narrowN
  omega

end WideC

/-- **Law S, two adjacent unit-wide layers below the top, slack `q ≥ r + 3`.** Profile
`(r^{m-2}, r+1, r+1, ≤ r)`: `WideC` (flat forward-closed `L 1 … L (m-2)`, `|L (m-1)| = |L m| = r + 1`,
`|L (m+1)| ≤ r`, `3 ≤ m ≤ r`, `r + 3 ≤ q`, BFS hypotheses). Some `z ∈ L (m+1)` has all heads in
`L (m+2)`, so `r ≤ |L (m+2)|`. No range condition on `m` beyond `m ≤ r`, and `r ≥ 3`.
Proof: `cv_inner_core2` with `T` = tails of `L m` (no in-arcs from `L m` by `noInW`, none from the top
by `noNT`), F2 by `noDeep`. -/
theorem lawS_C_slack3 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m u : ℕ}
    (H : WideC D V L q r m u) (q3 : r + 3 ≤ q) (ne : (L (m+1)).Nonempty) :
    ∃ z ∈ L (m+1), outN D V z ⊆ L (m+2) ∧ r ≤ (L (m+2)).card := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3; have q2c := H.q2
  set T := (L m).filter (fun c => ¬ outN D V c ⊆ L m ∪ L (m+1)) with hT
  have TW : T ⊆ L m := filter_subset _ _
  obtain ⟨z, zm, hz⟩ := cv_inner_core2 (D := D) (V := V) (q := q) (r := r) (P := L m)
    (N := L (m+1)) (T := T) (Top := L (m+2)) H.disjT H.free (H.sub _) (H.sub _) H.r3
    (by rw [H.wideW]; omega) (by rw [H.wideW]; omega) H.narrowN TW
    (fun p pm _ => H.quota m (by omega) le_rfl p pm)
    (fun p pm pT => by by_contra hc; exact pT (mem_filter.mpr ⟨pm, hc⟩))
    (fun x xP _ s sT arc => H.noInW (TW sT) (mem_filter.mp sT).2 xP arc)
    (fun x xN s sT arc => H.noNT q3 (TW sT) (mem_filter.mp sT).2 xN arc)
    (by
      intro z zm y yo
      obtain ⟨j, jle, yj⟩ := H.stepN z zm y yo
      rcases Nat.eq_zero_or_pos j with e | e
      · exfalso; rw [e] at yj
        have e0 := walk_zero (H.depth 0 (by omega) y yj)
        have wk := H.depthN z zm
        rw [e0] at wk
        exact H.free y (m+1+1) (by omega) (by omega)
          (wk.snoc (mem_outN.mp yo).1 (mem_outN.mp yo).2)
      by_cases jk : j ≤ m - 1
      · exact (H.noDeep q3 zm yo e jk yj).elim
      rcases (show j = m ∨ j = m + 1 ∨ j = m + 2 by omega) with e' | e' | e'
      · rw [e'] at yj; exact mem_union_left _ (mem_union_left _ yj)
      · rw [e'] at yj; exact mem_union_left _ (mem_union_right _ yj)
      · rw [e'] at yj; exact mem_union_right _ yj)
    ne
  exact ⟨z, zm, hz, (H.quotaN z zm).trans (card_le_card hz)⟩

#print axioms WideC.tails_le_two
#print axioms WideC.noDeep
#print axioms lawS_C_slack3


end LeanCH.BR.ClaudeLawS2
