import checkpoints.shen_extension.EqualLayerTransit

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


namespace LeanCH.BR.ClaudeDiag2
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
    (near : Near D V y (i + 1) x) (hc : (outN D V x ∩ L i).card + b x ≤ c) :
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
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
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
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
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
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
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
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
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
    (keep : ∀ l, j ≤ l → l < i → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l + 1))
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
    (keep : ∀ l, j ≤ l → l < i → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l + 1))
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    {x : ℕ} (xm : x ∈ L (k - 1)) (M : Finset ℕ) (Mk : M ⊆ L k)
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
    {x : ℕ} (xm : x ∈ L (k - 1)) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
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
    {x : ℕ} (xm : x ∈ L (k - 1)) :
    ((L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V x z n)).card ≤ 1 := by
  classical
  have hmax : max (1+1) r = r := max_eq_right (by omega)
  exact top_far_le L free sub (by omega) k2 kq depth size wide quota (fun i a b => step i a b.le)
    xm _ (filter_subset _ _) (fun z zm ⟨n, hn, w⟩ => (mem_filter.mp zm).2 ⟨n, hmax ▸ hn, w⟩)

open Classical in
/-- A tail in `L k` of an arc into `x ∈ L (k-1)` is far from `x`. -/
theorem top_back_far {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r + 2 ≤ q)
    {x z : ℕ} (xm : x ∈ L (k - 1)) (zm : z ∈ L k) (arc : D z x = true) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    {x : ℕ} (xm : x ∈ L (k - 1)) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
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
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true)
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
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true)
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
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true) :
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
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true) :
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
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true) :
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
    (step : ∀ l, a ≤ l → l < t → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l + 1))
    (start : ∃ z ∈ L a, Near D V y (o + 1) z ∧ (above (h a) (L a) z).card = 0)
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
    (step : ∀ l, a ≤ l → l < t → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l + 1))
    (all : ∀ z ∈ L a, Near D V y (o + 1) z)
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
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true)
    {i : ℕ} (mi : m < i) (ik : i ≤ k)
    (clean : ∀ l, m < l → l < i → ∀ w ∈ L l, outN D V w ⊆ L l ∪ L (l + 1))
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
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
    {x : ℕ} (xm : x ∈ L (k - 1)) (M : Finset ℕ) (Mk : M ⊆ L k)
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
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
    {x : ℕ} (xm : x ∈ L (k - 1)) :
    ((L k).filter (fun z => ¬ ∃ n, n ≤ r ∧ Walk D V x z n)).card ≤ 1 := by
  have hmax : max (1+1) r = r := max_eq_right (by omega)
  exact loc_far_le L free sub r2 rq k2 prev wide qprev keep xm _ (filter_subset _ _)
    (fun z zm ⟨n, hn, w⟩ => (mem_filter.mp zm).2 ⟨n, hmax ▸ hn, w⟩)

theorem loc_load {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k2 : 2 ≤ k)
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
    {x : ℕ} (xm : x ∈ L (k - 1)) :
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
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k) :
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
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k) :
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
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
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
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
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
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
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
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
    (low : ∀ s ∈ L k, ∀ j, j + 2 ≤ k → ∀ x ∈ L j, ¬ D s x = true)
    (stepk : ∀ v ∈ L k, ∀ x ∈ outN D V v, ∃ j, j ≤ k + 1 ∧ x ∈ L j)
    {x : ℕ} (xm : x ∈ L (k - 1)) :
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
    (prev : (L (k - 1)).card = r) (wide : (L k).card = r + 1)
    (qprev : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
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
    (prev : (L (m - 1)).card = r) (wide : (L m).card = r + 1)
    (qprev : ∀ v ∈ L (m - 1), r ≤ (outN D V v).card)
    (keep : ∀ v ∈ L (m - 1), outN D V v ⊆ L (m - 1) ∪ L m)
    (low : ∀ s ∈ L m, ∀ j, j + 2 ≤ m → ∀ x ∈ L j, ¬ D s x = true)
    (stepm : ∀ v ∈ L m, ∀ x ∈ outN D V v, ∃ j, j ≤ m + 1 ∧ x ∈ L j)
    (qm : ∀ v ∈ L m, r ≤ (outN D V v).card) (next : (L (m + 1)).card = r)
    (predm : ∀ z ∈ L m, ∃ p ∈ L (m - 1), D p z = true)
    (predn : ∀ z ∈ L (m + 1), ∃ p ∈ L m, D p z = true)
    {j x : ℕ} (j1 : 1 ≤ j) (jm : j ≤ m)
    (blockS : ∀ l, j ≤ l → l < m → (L l).card = r)
    (blockQ : ∀ l, j ≤ l → l < m → ∀ v ∈ L l, r ≤ (outN D V v).card)
    (blockK : ∀ l, j ≤ l → l < m → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l + 1))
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
    (sep : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → 2 ≤ i ∧ e (i - 1) = 0)
    (slackW : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → r + (k - i) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r + e i)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true) :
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
    (sep : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → 2 ≤ i ∧ e (i - 1) = 0)
    (slackW : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → r + (k - i) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r + e i)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true) :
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
    {x s : ℕ} (xm : x ∈ L (k - 1)) (arc : D s x = true) :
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
    {x s : ℕ} (xm : x ∈ L (k - 1)) (arc : D s x = true) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (close : ∃ σ ∈ L (k - 1), ∀ y ∈ L (k - 1), (∃ s ∈ L k, D s y = true) →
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (one : ∃ y₀ ∈ L (k - 1), ∀ s ∈ L k, ∀ y ∈ L (k - 1), D s y = true → y = y₀) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (cyc : ∀ v ∈ L k, (outN D (L k) v).card = 1) :
    r ≤ (L (k+1)).card + e := by
  have := degree_payment (d := 1) L free sub r2 rq k2 kq e1 depth size wide quota step pred
    (fun v vm => (cyc v vm).le)
  omega



/-! ## PayExcess7: the clean-vertex lemma via a shortest cycle -/

section Cycle
variable {D : CH.Digraph} {W : Finset ℕ} {F : ℕ → ℕ} {g : ℕ}

/-- Along a periodic arc sequence `F`, a walk of length `d` from `F n` to `F (n + d)`. -/
theorem F_walk (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true) :
    ∀ n d, Walk D W (F n) (F (n + d)) d := by
  intro n d
  induction d with
  | zero => simpa using (Walk.refl (D := D) (W := W) (F n))
  | succ d ih =>
    have := ih.snoc (arcF (n + d)).1 (arcF (n + d)).2
    simpa [Nat.add_assoc] using this

/-- `F` is injective on windows shorter than the minimal closed-walk length `g`. -/
theorem F_inj (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) {x y : ℕ} (xy : x < y) (yx : y < x + g) :
    F x ≠ F y := by
  intro e
  have w := F_walk arcF x (y - x)
  rw [show x + (y - x) = y by omega, ← e] at w
  exact minw _ _ (by omega) (by omega) w

/-- Equal values of `F` at indices `≤ g + 1` differ by `0` or `g`. -/
theorem F_eq (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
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
theorem F_reach (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (wideP : (L (k - 1)).card = r + a) (hAq : (L (k - 1)).card ≤ q) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k - 1)) (L k))
    (quotaP : ∀ v ∈ L (k - 1), r ≤ (outN D V v).card)
    (keepP : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
    (quotaK : ∀ v ∈ L k, r ≤ (outN D V v).card)
    (headsK : ∀ v ∈ L k, outN D V v ⊆ (L (k - 1) ∪ L k) ∪ L (k + 1)) :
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
    · subst h1; refine ⟨by omega, ?_⟩; rw [ite_eq_right (by omega)]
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
      simp only [he, ite_eq_right ine] at this
      omega
  have sz : ∀ i, 1 ≤ i → i ≤ k → i ≠ k - 1 → (L i).card = r := by
    intro i a b c; rw [size i a b, ite_eq_right c]; rfl
  refine ch_lawU (a := 1) L free sub ch k3 (by omega) disj u0
    (sz (k-2) (by omega) (by omega) (by omega))
    (by rw [size (k-1) (by omega) (by omega), ite_eq_left rfl])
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
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true) :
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
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true) (l : ℕ) :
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
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (nodeep : ∀ b ∈ L k, ¬ outN D V b ⊆ L (k+1) → ∃ y ∈ outN D V b, y ∈ L (k - 1) ∪ L k) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (T : Finset ℕ) (hT : T = (L k).filter (fun z => ∀ y ∈ outN D V z, y ∉ L (k - 1) ∪ L k))
    (hdef : ∑ a ∈ L (k - 1), (outN D V a ∩ T).card + 1 ≤ r)
    (hin : ∀ z ∈ L k \ T, ¬ outN D V z ⊆ L (k+1) →
      ∃ y ∈ outN D V z, y ∈ L (k - 1) ∪ (L k \ T)) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (H1 : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) →
      ∑ a ∈ L (k - 1), (outN D V a ∩ T).card + 1 ≤ r) :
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
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (Tsmall : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) → T.card ≤ 1) :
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) : T = ∅ := by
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
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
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
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k - 1))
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
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) : T.card ≤ 1 := by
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k - 1))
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
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) : T.card ≤ 1 := by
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (H1 : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) →
      ∑ a ∈ L (k - 1), (outN D V a ∩ T).card + 1 ≤ r) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (Tsmall : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) → T.card ≤ 1) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (h0 : ℕ → ℕ) (hr : ∀ x ∈ L (k - 2), ∀ w ∈ L (k - 2), D x w = true → h0 x < h0 w)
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
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (h0 : ℕ → ℕ) (hr : ∀ x ∈ L (k - 2), ∀ w ∈ L (k - 2), D x w = true → h0 x < h0 w)
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k - 1)) {N : ℕ} (hN : k - j ≤ N)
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
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (h0 : ℕ → ℕ) (hr : ∀ x ∈ L (k - 2), ∀ w ∈ L (k - 2), D x w = true → h0 x < h0 w)
    (inj : ∀ x ∈ L (k - 2), ∀ w ∈ L (k - 2), h0 x = h0 w → x = w)
    {x s : ℕ} (xm : x ∈ L j) (sA : s ∈ L (k - 1)) (kj : k - j + 1 ≤ r)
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i + 2 ≤ k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
      (∀ v ∈ M l, r ≤ (outN D V v).card ∧ outN D V v ⊆ M l ∪ M (l + 1)) ∨
      (∀ v ∈ M l, ∀ z ∈ M (l + 1), D v z = true))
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
    (hnext : (L (m + 1)).card ≤ r) :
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
    (keep : ∀ i, m0 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (noLow : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j < m0 → y ∉ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) : T.card ≤ 1 := by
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keepTop : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L (k - 1 + 1))
    (H1 : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) →
      ∑ a ∈ L (k - 1), (outN D V a ∩ T).card + 1 ≤ r) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    {m0 : ℕ} (m01 : 1 ≤ m0) (m0k : m0 + 1 ≤ k)
    (keep : ∀ i, m0 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (noLow : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j < m0 → y ∉ L j)
    (Tsmall : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) → T.card ≤ 1) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    {m0 : ℕ} (m01 : 1 ≤ m0) (m0k : m0 + 1 ≤ k)
    (keep : ∀ i, m0 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (noLow : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j < m0 → y ∉ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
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

#print axioms reach_up
#print axioms DiagH.reach_next
#print axioms DiagH.tail_core
#print axioms DiagH.tail_facts
#print axioms tsmall_from
#print axioms cv_s1_from
#print axioms cv_diag_from
#print axioms cv_diag_full

end LeanCH.BR.ClaudeDiag2
