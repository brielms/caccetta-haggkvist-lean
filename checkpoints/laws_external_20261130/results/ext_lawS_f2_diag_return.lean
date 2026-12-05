import checkpoints.shen_extension.EqualLayerTransit

/-!
# Brief 4 §F2: Tight-Return-Then-Flat Law `(r^{k-2}, q + 1, ≤ r - 1, r | next ≥ r)`
## Directly Kills Diagonal Shape 1 Survivor #5 (`[r, r+1, r-1, r | < r]`) at ALL `5 ≤ r = q`!

Generic in `q`, `r`, `k`, `D`, `V`, `L`. Self-contained (imports only
`checkpoints.shen_extension.EqualLayerTransit`), zero `sorry`, zero `native_decide`.

## Main results

1. **`walk_to_sink_acyclic`:**
   In any `q`-free digraph on `S` with `|S| ≤ q`, every `y ∈ S` reaches a sink `s ∈ S` inside `S`
   by a walk of length `≤ |S| - 1`.
2. **`f2_tight_return_flat_of_keep`:**
   For ALL `5 ≤ r ≤ q`, ALL `3 ≤ k` with `k + 2 ≤ q`: over `(r^{k-2}, q + 1, ≤ r - 1, r)` with
   `keepPrefix` and `noDeepP` on the prefix before the wide layer, `L (k + 1)` is forward-closed
   of size `r ≤ q` and hence contains a clean vertex:
   **`∃ z ∈ L (k + 1), outN D V z ⊆ L (k + 2) ∧ r ≤ (L (k + 2)).card`**.
3. **`f2_diag_return_flat_k4` & climb-ready `f2_diag_return_flat_no_dip` (NO `keep`, NO `nodeep`, NO range!):**
   Unconditional BFS theorem for ALL `5 ≤ r ≤ q` (including the diagonal `q = r`!):
   kills **`[r, q + 1, ≤ r - 1, r | ≤ r - 1]`**, directly eliminating Brief 4 §F Diagonal Shape 1
   survivor #5 **`[r, r + 1, r - 1, r | < r]`** on `(9, 9), (10, 10), (11, 11), (12, 12)` and ALL
   larger diagonal cells `r = q ≥ 5`!
4. **`f2_s2_return_flat_no_dip` (NO `keep`, NO `nodeep`, NO range!):**
   Unconditional arbitrary-depth `k ≥ 3` theorem at slack `s ≥ 2` (`5 ≤ r`, `r + 2 ≤ q`, `k + 2 ≤ q`),
   killing `(r^{k-2}, q + 1, ≤ r - 1, r | ≤ r - 1)`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ExtLawSF2Diag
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
    (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n)
    (g2 : 2 ≤ g) : ((range g).image F).card = g := by
  rw [card_image_of_injOn, card_range]
  intro x hx y hy e
  have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
  rcases F_eq arcF minw per g2 e (by omega) (by omega) with h | h | h <;> omega


section Win
variable {D : CH.Digraph} {W B : Finset ℕ} {F : ℕ → ℕ} {g q σ : ℕ}

/-- `F` is injective on `[0, g)`. -/
theorem Finj2 (arcF : ∀ n, F (n + 1) ∈ B ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D B c c ℓ) {x y : ℕ} (e : F x = F y)
    (hx : x < g) (hy : y < g) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (F_inj arcF minw h (by omega))
  · exact h
  · exact absurd e.symm (F_inj arcF minw h (by omega))

/-- **Reach with slack.** The cycle `F` (arcs in `B ⊆ W`, period `g ≤ q + 1 + σ`) and `W` with no
closed walk of length `1..q`: a walk of length `ℓ ≥ 1` in `W` from `F i` to `F j` lands
`d ∈ [1, ℓ + σ]` steps further along the cycle. -/
theorem reach_slack (BW : B ⊆ W) (arcF : ∀ n, F (n + 1) ∈ B ∧ D (F n) (F (n + 1)) = true)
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
theorem in_win (BW : B ⊆ W) (arcF : ∀ n, F (n + 1) ∈ B ∧ D (F n) (F (n + 1)) = true)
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
theorem in_card (BW : B ⊆ W) (arcF : ∀ n, F (n + 1) ∈ B ∧ D (F n) (F (n + 1)) = true)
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
theorem out_card (BW : B ⊆ W) (arcF : ∀ n, F (n + 1) ∈ B ∧ D (F n) (F (n + 1)) = true)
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
theorem cyc_out (BW : B ⊆ W) (arcF : ∀ n, F (n + 1) ∈ B ∧ D (F n) (F (n + 1)) = true)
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



/-- **Narrow after wide, local.** `P ∪ N` (disjoint) q-free, `|P| = q + 1`, `|N| + 1 ≤ r`, every
`p ∈ P` with `≥ r` heads in `P ∪ N`. Then `G[P]` is a Hamiltonian cycle, every `p ∈ P` points to
all of `N`, and no vertex of `N` points into `P`. -/
theorem nw_local {D : CH.Digraph} {q r : ℕ} {P N : Finset ℕ} (_disj : Disjoint P N)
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
    (hP : (L (k - 1)).card = q + 1) (hN : (L k).card + 1 ≤ r) (rq : r ≤ q + 1)
    (d01 : Disjoint (L (k - 1)) (L k))
    (quota : ∀ v ∈ L (k - 1) ∪ L k, r ≤ (outN D V v).card)
    (keepP : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k)
    (keepN : ∀ v ∈ L k, outN D V v ⊆ L (k - 1) ∪ L k ∪ L (k + 1))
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
theorem walk_out_card (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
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
theorem two_rel (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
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
theorem hit_head (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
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
theorem ham_noback {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (_disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r5 : 5 ≤ r) (rq : r ≤ q) (hA : A.card = r)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    {F : ℕ → ℕ} (arcF : ∀ n, F (n + 1) ∈ A ∪ B ∧ D (F n) (F (n + 1)) = true)
    (per : ∀ n, F (n + (q + 1)) = F n) (CB : (range (q + 1)).image F = B)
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
    {F : ℕ → ℕ} (arcF : ∀ n, F (n + 1) ∈ A ∪ B ∧ D (F n) (F (n + 1)) = true)
    (per : ∀ n, F (n + (q + 1)) = F n) {i0 : ℕ} (i0g : i0 < q + 1) (meet : F i0 ∈ A) : False := by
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



/-! ## Deliverable B: General-Depth Narrow-After-Wide Returns (`k ≥ 3`) -/

/-- Forward chain through a flat forward-closed block `L j … L (k - 2)` of width `r`:
every `y ∈ L j` (`1 ≤ j ≤ k - 2`) reaches some `b ∈ L (k - 1)` in exactly `k - 1 - j` steps. -/
theorem forward_chain_to_wide {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (q1 : 1 ≤ q)
    (size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i ≤ k - 2 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i ≤ k - 2 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1)) :
    ∀ d j, 1 ≤ j → j + d = k - 1 → ∀ y ∈ L j, ∃ b ∈ L (k - 1), Walk D V y b d := by
  classical
  intro d
  induction d with
  | zero =>
    intro j _ hj y yj
    have e : j = k - 1 := by omega
    subst e
    exact ⟨y, yj, .refl y⟩
  | succ d ih =>
    intro j j1 hj y yj
    have hjk2 : j ≤ k - 2 := by omega
    -- `y ∈ L j` cannot send all `≥ r` heads into `L j` (which has size `r` and is loopless!)
    have hnotSub : ¬ outN D V y ⊆ L j := by
      intro hsub
      have hsub' : outN D V y ⊆ (L j).erase y := by
        intro w wo
        refine mem_erase.mpr ⟨?_, hsub wo⟩
        rintro rfl
        exact free w 1 le_rfl q1 (.step (sub j yj) (mem_outN.mp wo).2 (.refl w))
      have c1 := card_le_card hsub'
      rw [card_erase_of_mem yj, size j j1 hjk2] at c1
      have c2 := quota j j1 hjk2 y yj
      have hpos : 1 ≤ r := by
        rw [← size j j1 hjk2]; exact card_pos.mpr ⟨y, yj⟩
      omega
    have hne : (outN D V y \ L j).Nonempty := sdiff_nonempty.mpr hnotSub
    obtain ⟨w, hw⟩ := hne
    obtain ⟨wo, wnot⟩ := mem_sdiff.mp hw
    have wj1 : w ∈ L (j + 1) := by
      rcases mem_union.mp (keep j j1 hjk2 y yj wo) with h1 | h1
      · exact (wnot h1).elim
      · exact h1
    obtain ⟨b, bW, wk⟩ := ih (j + 1) (by omega) (by omega) w wj1
    exact ⟨b, bW, .step (mem_outN.mp wo).1 (mem_outN.mp wo).2 wk⟩

/-- **General-depth narrow-after-wide floor (`nw_floor_general_of_keep`, Deliverable B):**
For ANY `k ≥ 3`, `5 ≤ r ≤ q`, `k + 1 ≤ q` (including the diagonal `q = r`), flat forward-closed
prefix `L 1 … L (k - 2)` of width `r`, wide `L (k - 1)` of width `q + 1` with no deep heads into
`L 1 … L (k - 3)`, and narrow nonempty `L k` (`|L k| + 1 ≤ r`):
some `z ∈ L k` has `outN D V z ⊆ L (k + 1)` and **`r ≤ (L (k + 1)).card`**. -/
theorem nw_floor_general_of_keep {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ}
    (L : ℕ → Finset ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r5 : 5 ≤ r) (rq : r ≤ q) (k3 : 3 ≤ k) (kq : k + 1 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r)
    (hP : (L (k - 1)).card = q + 1)
    (hN : (L k).card + 1 ≤ r)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (dPrev : Disjoint (L (k - 2)) (L (k - 1)))
    (dTop : Disjoint (L (k - 1)) (L k))
    (keepPrefix : ∀ i, 1 ≤ i → i ≤ k - 2 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (noDeepP : ∀ v ∈ L (k - 1), ∀ y ∈ outN D V v, ∀ j, 1 ≤ j → j ≤ k - 3 → y ∉ L j)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  have noRoot : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ y ∈ outN D V v, y ∉ L 0 := by
    intro i i1 ik v vm y ym y0
    have e := walk_zero (depth 0 (by omega) y y0)
    have wk := depth i ik v vm
    rw [e] at wk
    exact free y (i + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)
  have WAB : L (k - 2) ∪ L (k - 1) ⊆ V := union_subset (sub _) (sub _)
  have WPN : L (k - 1) ∪ L k ⊆ V := union_subset (sub _) (sub _)
  have hdegA : ∀ a ∈ L (k - 2), r ≤ (outN D (L (k - 2) ∪ L (k - 1)) a).card := by
    intro a am
    refine (quota (k - 2) (by omega) (by omega) a am).trans (card_le_card ?_)
    intro y ym
    have hcl := keepPrefix (k - 2) (by omega) le_rfl a am ym
    rw [show k - 2 + 1 = k - 1 by omega] at hcl
    exact mem_outN.mpr ⟨hcl, (mem_outN.mp ym).2⟩
  have hdegB : ∀ b ∈ L (k - 1), (outN D (L (k - 2) ∪ L (k - 1)) b).Nonempty := by
    intro b bm
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsubN : outN D V b ⊆ L k := by
      intro y ym
      obtain ⟨j, jle, yj⟩ := step (k - 1) (by omega) (by omega) b bm y ym
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · exact (noRoot (k - 1) (by omega) (by omega) b bm y ym yj).elim
      by_cases hdeep : j ≤ k - 3
      · exact (noDeepP b bm y ym j jpos hdeep yj).elim
      rcases (show j = k - 2 ∨ j = k - 1 ∨ j = k by omega) with e | e | e
      · rw [e] at yj
        have : y ∈ outN D (L (k - 2) ∪ L (k - 1)) b :=
          mem_outN.mpr ⟨mem_union_left _ yj, (mem_outN.mp ym).2⟩
        rw [hne] at this; simp at this
      · rw [e] at yj
        have : y ∈ outN D (L (k - 2) ∪ L (k - 1)) b :=
          mem_outN.mpr ⟨mem_union_right _ yj, (mem_outN.mp ym).2⟩
        rw [hne] at this; simp at this
      · rwa [← e]
    have := (quota (k - 1) (by omega) (by omega) b bm).trans (card_le_card hsubN)
    omega
  have S1 := stab_local dPrev (free.mono_set WAB) r5 rq (size (k - 2) (by omega) le_rfl) hP hdegA hdegB
  have keepP : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k := by
    intro v vm y ym
    obtain ⟨j, jle, yj⟩ := step (k - 1) (by omega) (by omega) v vm y ym
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exact (noRoot (k - 1) (by omega) (by omega) v vm y ym yj).elim
    by_cases hdeep : j ≤ k - 3
    · exact (noDeepP v vm y ym j jpos hdeep yj).elim
    rcases (show j = k - 2 ∨ j = k - 1 ∨ j = k by omega) with e | e | e
    · rw [e] at yj; exact absurd (mem_outN.mp ym).2 (S1 v vm y yj)
    · rw [e] at yj; exact mem_union_left _ yj
    · rw [e] at yj; exact mem_union_right _ yj
  obtain ⟨fan, -⟩ := nw_local (r := r) dTop (free.mono_set WPN) (by omega) hP hN (by
    intro p pP
    refine (quota (k - 1) (by omega) (by omega) p pP).trans (card_le_card ?_)
    intro y ym
    exact mem_outN.mpr ⟨keepP p pP ym, (mem_outN.mp ym).2⟩)
  have keepN : ∀ v ∈ L k, outN D V v ⊆ L (k - 1) ∪ L k ∪ L (k + 1) := by
    intro z zm y ym
    obtain ⟨j, jle, yj⟩ := step k (by omega) le_rfl z zm y ym
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exact (noRoot k (by omega) le_rfl z zm y ym yj).elim
    by_cases hdeep : j ≤ k - 2
    · exfalso
      obtain ⟨b, bW, wk⟩ := forward_chain_to_wide free sub (by omega) size
        (fun i a b => quota i a (by omega)) keepPrefix (k - 1 - j) j jpos (by omega) y yj
      have bz := (mem_outN.mp (fan b bW zm)).2
      exact free z (k - 1 - j + 1 + 1) (by omega) (by omega)
        (.step (mem_outN.mp ym).1 (mem_outN.mp ym).2 (wk.snoc (sub k zm) bz))
    rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with e | e | e
    · rw [e] at yj; exact mem_union_left _ (mem_union_left _ yj)
    · rw [e] at yj; exact mem_union_left _ (mem_union_right _ yj)
    · rw [e] at yj; exact mem_union_right _ yj
  exact nw_floor (k := k) L free sub (by omega) hP hN (by omega) dTop (by
    intro v vm
    rcases mem_union.mp vm with h | h
    · exact quota (k - 1) (by omega) (by omega) v h
    · exact quota k (by omega) le_rfl v h) keepP keepN ne

/-- **Slack `≥ 2` Narrow-After-Wide Floor (`nw_floor_general_s2`, Deliverable B — MOVES THE CLIMB!):**
NO `keep`, NO `nodeep`, NO range condition! For ALL `5 ≤ r`, `r + 2 ≤ q`, `3 ≤ k`, `k + 1 ≤ q`,
over `(r^{k-2}, q + 1, ≤ r - 1)` (`(L k).Nonempty`), some `z ∈ L k` is clean and `r ≤ |L (k + 1)|`. -/
theorem nw_floor_general_s2 {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ}
    (L : ℕ → Finset ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r5 : 5 ≤ r) (rq2 : r + 2 ≤ q) (k3 : 3 ≤ k) (kq : k + 1 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r)
    (hP : (L (k - 1)).card = q + 1)
    (hN : (L k).card + 1 ≤ r)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (predP : ∀ z ∈ L (k - 1), ∃ p ∈ L (k - 2), D p z = true)
    (dPrev : Disjoint (L (k - 2)) (L (k - 1)))
    (dTop : Disjoint (L (k - 1)) (L k))
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  have hkeep := noBack_lt (k := k - 1) L free sub (by omega) (by omega)
    (fun i hi => depth i (by omega))
    (fun i a b => size i a (by omega))
    (fun i a b => quota i a (by omega))
    (fun i a b => step i a (by omega))
  have hnoDeep := top_back_low (k := k - 1) L free sub rq2 (by omega)
    (fun i hi => depth i (by omega))
    (fun i a b => size i a (by omega))
    (fun i a b => quota i a (by omega))
    (fun i a b => step i a (by omega))
    (by simpa [show k - 1 - 1 = k - 2 by omega] using predP)
  exact nw_floor_general_of_keep L free sub r5 (by omega) k3 kq depth size hP hN quota step
    dPrev dTop (fun i a b => hkeep i a (by omega))
    (fun v vm y yo j j1 jk yj => hnoDeep v vm j (by omega) y yj (mem_outN.mp yo).2) ne

/-- **Climb-ready form (`nw_floor_s2_no_dip`, Deliverable B):**
Kills `(r^{k-2}, q + 1, ≤ r - 1 | ≤ r - 1)` at `5 ≤ r`, `r + 2 ≤ q`, `3 ≤ k`, `k + 1 ≤ q`,
directly killing `[12, 12, 12, 15, 11 | ≤ 10]` (and even `≤ 11`) at `(14, 12)`! -/
theorem nw_floor_s2_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ}
    (L : ℕ → Finset ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r5 : 5 ≤ r) (rq2 : r + 2 ≤ q) (k3 : 3 ≤ k) (kq : k + 1 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r)
    (hP : (L (k - 1)).card = q + 1)
    (hN : (L k).card + 1 ≤ r)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (predP : ∀ z ∈ L (k - 1), ∃ p ∈ L (k - 2), D p z = true)
    (dPrev : Disjoint (L (k - 2)) (L (k - 1)))
    (dTop : Disjoint (L (k - 1)) (L k))
    (ne : (L k).Nonempty)
    (hdip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, hge⟩ := nw_floor_general_s2 L free sub r5 rq2 k3 kq depth size hP hN quota step
    predP dPrev dTop ne
  omega

/-- **Non-trivial diagonal `q = r` no-`keep` instance (`nw_floor_diag_k3`):**
Instantiates `nw_floor_general_of_keep` at `k = 3` for all `5 ≤ r ≤ q` (including `q = r`)
with ZERO `keep` and ZERO `nodeep` hypotheses, reproducing `nw_floor3`. -/
theorem nw_floor_diag_k3 {D : CH.Digraph} {V : Finset ℕ} {q r u : ℕ}
    (L : ℕ → Finset ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r5 : 5 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 3 → ∀ x ∈ L i, Walk D V u x i)
    (h1 : (L 1).card = r) (h2 : (L 2).card = q + 1) (h3 : (L 3).card + 1 ≤ r)
    (quota : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (d12 : Disjoint (L 1) (L 2)) (d23 : Disjoint (L 2) (L 3)) (ne : (L 3).Nonempty) :
    ∃ z ∈ L 3, outN D V z ⊆ L 4 ∧ r ≤ (L 4).card := by
  refine nw_floor_general_of_keep (k := 3) L free sub r5 rq le_rfl (by omega) depth
    (fun i a b => by rw [show i = 1 by omega]; exact h1) h2 h3 quota step d12 d23 ?_ ?_ ne
  · intro i a b v vm y yo
    have hi : i = 1 := by omega
    subst hi
    obtain ⟨j, jle, yj⟩ := step 1 le_rfl (by omega) v vm y yo
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · have e := walk_zero (depth 0 (by omega) y yj)
      have wk := depth 1 (by omega) v vm
      rw [e] at wk
      exact (free y 2 (by omega) (by omega) (wk.snoc (mem_outN.mp yo).1 (mem_outN.mp yo).2)).elim
    · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · exact mem_union_left _ yj
      · exact mem_union_right _ yj
  · intro _ _ _ _ j j1 jk _
    omega


/-! ## Brief 4 §F2: Tight-Return-Then-Flat Laws -/

/-- Monotonicity of `Walk` along subset inclusion. -/
theorem walk_mono_set {D : CH.Digraph} {S T : Finset ℕ} {a b m : ℕ}
    (hsub : S ⊆ T) (w : Walk D S a b m) : Walk D T a b m := by
  induction w with
  | refl x => exact .refl x
  | step hy arc _ ih => exact .step (hsub hy) arc ih

/-- **Acyclic Sink-Reachability (`walk_to_sink_acyclic`):**
In any `q`-free digraph on `S` with `S.card ≤ q` (`1 ≤ q`), every `y ∈ S` has a walk inside `S`
of length `m ≤ S.card - 1` to a sink `s ∈ S` (`∀ x ∈ S, D s x ≠ true`). -/
theorem walk_to_sink_acyclic {D : CH.Digraph} {q : ℕ} (q1 : 1 ≤ q) :
    ∀ (n : ℕ) (S : Finset ℕ), S.card ≤ n → S.card ≤ q → QFree D S q →
      ∀ y ∈ S, ∃ s ∈ S, (∀ x ∈ S, D s x ≠ true) ∧ ∃ m, m + 1 ≤ S.card ∧ Walk D S y s m := by
  intro n
  induction n with
  | zero =>
    intro S hSn _ _ y hy
    have := card_pos.mpr ⟨y, hy⟩
    omega
  | succ n ih =>
    intro S hSn hSq hfree y hy
    by_cases hsink : ∀ x ∈ S, D y x ≠ true
    · exact ⟨y, hy, hsink, 0, card_pos.mpr ⟨y, hy⟩, .refl y⟩
    · push Not at hsink
      obtain ⟨y', hy', hyy'⟩ := hsink
      have hne : y' ≠ y := by
        rintro rfl
        exact hfree y' 1 le_rfl q1 (.step hy' hyy' (.refl y'))
      set S' := S.erase y with hS'def
      have hS'sub : S' ⊆ S := erase_subset y S
      have hS'card : S'.card + 1 = S.card := by
        rw [hS'def, card_erase_of_mem hy]
        have := card_pos.mpr ⟨y, hy⟩
        omega
      have hy'S' : y' ∈ S' := mem_erase.mpr ⟨hne, hy'⟩
      obtain ⟨s, hsS', hssink, m, hm, w⟩ := ih S' (by omega) (by omega) (hfree.mono_set hS'sub) y' hy'S'
      have wS : Walk D S y s (m + 1) := .step hy' hyy' (walk_mono_set hS'sub w)
      refine ⟨s, hS'sub hsS', ?_, m + 1, by omega, wS⟩
      intro x hx hsx
      by_cases hxy : x = y
      · subst hxy
        exact hfree x (m + 2) (by omega) (by omega) (wS.snoc hx hsx)
      · exact hssink x (mem_erase.mpr ⟨hxy, hx⟩) hsx

/-- **General Tight-Return-Then-Flat Law (`f2_tight_return_flat_of_keep`, Brief 4 §F2):**
Over `(r^{k-2}, q + 1, ≤ r - 1, r)` (`5 ≤ r ≤ q`, `3 ≤ k`, `k + 2 ≤ q`) with `keepPrefix` and
`noDeepP`, `L (k + 1)` is forward-closed of size `r ≤ q` and contains a clean vertex into `L (k + 2)`
with `r ≤ (L (k + 2)).card`! -/
theorem f2_tight_return_flat_of_keep {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ}
    (L : ℕ → Finset ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r5 : 5 ≤ r) (rq : r ≤ q) (k3 : 3 ≤ k) (kq2 : k + 2 ≤ q)
    (depth : ∀ i, i ≤ k + 1 → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r)
    (hP : (L (k - 1)).card = q + 1)
    (hN : (L k).card + 1 ≤ r)
    (hFlat : (L (k + 1)).card = r)
    (quota : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (dPrev : Disjoint (L (k - 2)) (L (k - 1)))
    (dTop : Disjoint (L (k - 1)) (L k))
    (keepPrefix : ∀ i, 1 ≤ i → i ≤ k - 2 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (noDeepP : ∀ v ∈ L (k - 1), ∀ y ∈ outN D V v, ∀ j, 1 ≤ j → j ≤ k - 3 → y ∉ L j)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L (k + 1), outN D V z ⊆ L (k + 2) ∧ r ≤ (L (k + 2)).card := by
  have noRoot : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, ∀ y ∈ outN D V v, y ∉ L 0 := by
    intro i i1 ik v vm y ym y0
    have e := walk_zero (depth 0 (by omega) y y0)
    have wk := depth i ik v vm
    rw [e] at wk
    exact free y (i + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)
  have WAB : L (k - 2) ∪ L (k - 1) ⊆ V := union_subset (sub _) (sub _)
  have WPN : L (k - 1) ∪ L k ⊆ V := union_subset (sub _) (sub _)
  have hdegA : ∀ a ∈ L (k - 2), r ≤ (outN D (L (k - 2) ∪ L (k - 1)) a).card := by
    intro a am
    refine (quota (k - 2) (by omega) (by omega) a am).trans (card_le_card ?_)
    intro y ym
    have hk := keepPrefix (k - 2) (by omega) le_rfl a am ym
    rw [show k - 2 + 1 = k - 1 by omega] at hk
    exact mem_outN.mpr ⟨hk, (mem_outN.mp ym).2⟩
  have hdegB : ∀ b ∈ L (k - 1), (outN D (L (k - 2) ∪ L (k - 1)) b).Nonempty := by
    intro b bm
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsubN : outN D V b ⊆ L k := by
      intro y ym
      obtain ⟨j, jle, yj⟩ := step (k - 1) (by omega) (by omega) b bm y ym
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · exact (noRoot (k - 1) (by omega) (by omega) b bm y ym yj).elim
      by_cases hdeep : j ≤ k - 3
      · exact (noDeepP b bm y ym j jpos hdeep yj).elim
      rcases (show j = k - 2 ∨ j = k - 1 ∨ j = k by omega) with e | e | e
      · rw [e] at yj
        have : y ∈ outN D (L (k - 2) ∪ L (k - 1)) b :=
          mem_outN.mpr ⟨mem_union_left _ yj, (mem_outN.mp ym).2⟩
        rw [hne] at this; simp at this
      · rw [e] at yj
        have : y ∈ outN D (L (k - 2) ∪ L (k - 1)) b :=
          mem_outN.mpr ⟨mem_union_right _ yj, (mem_outN.mp ym).2⟩
        rw [hne] at this; simp at this
      · rwa [← e]
    have := (quota (k - 1) (by omega) (by omega) b bm).trans (card_le_card hsubN)
    omega
  have S1 := stab_local dPrev (free.mono_set WAB) r5 rq (size (k - 2) (by omega) le_rfl) hP hdegA hdegB
  have keepP : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L k := by
    intro v vm y ym
    obtain ⟨j, jle, yj⟩ := step (k - 1) (by omega) (by omega) v vm y ym
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exact (noRoot (k - 1) (by omega) (by omega) v vm y ym yj).elim
    by_cases hdeep : j ≤ k - 3
    · exact (noDeepP v vm y ym j jpos hdeep yj).elim
    rcases (show j = k - 2 ∨ j = k - 1 ∨ j = k by omega) with e | e | e
    · rw [e] at yj; exact absurd (mem_outN.mp ym).2 (S1 v vm y yj)
    · rw [e] at yj; exact mem_union_left _ yj
    · rw [e] at yj; exact mem_union_right _ yj
  -- Complete fan `L (k - 1) → L k`: every `b ∈ L (k - 1)` points to every `y ∈ L k`!
  obtain ⟨fan, -⟩ := nw_local (r := r) dTop (free.mono_set WPN) (by omega) hP hN (by
    intro p pP
    refine (quota (k - 1) (by omega) (by omega) p pP).trans (card_le_card ?_)
    intro y ym
    exact mem_outN.mpr ⟨keepP p pP ym, (mem_outN.mp ym).2⟩)
  -- `L k` is forward-closed (`outN D V y ⊆ L k ∪ L (k + 1)`):
  -- no arc to `L (k - 1)` (2-cycle via `fan`), no arc to `L j` (`1 ≤ j ≤ k - 2`) via forward chain + `fan`,
  -- no arc to `L 0`.
  have keepN : ∀ y ∈ L k, outN D V y ⊆ L k ∪ L (k + 1) := by
    intro y ym x xo
    obtain ⟨j, jle, xj⟩ := step k (by omega) (by omega) y ym x xo
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exact (noRoot k (by omega) (by omega) y ym x xo xj).elim
    by_cases hdeep : j ≤ k - 2
    · exfalso
      obtain ⟨b, bW, wk⟩ := forward_chain_to_wide free sub (by omega) size
        (fun i a b => quota i a (by omega)) keepPrefix (k - 1 - j) j jpos (by omega) x xj
      have by_arc := (mem_outN.mp (fan b bW ym)).2
      exact free y (k - 1 - j + 1 + 1) (by omega) (by omega)
        (.step (mem_outN.mp xo).1 (mem_outN.mp xo).2 (wk.snoc (sub k ym) by_arc))
    by_cases hjk1 : j = k - 1
    · exfalso
      rw [hjk1] at xj
      have by_arc := (mem_outN.mp (fan x xj ym)).2
      exact free y 2 (by omega) (by omega)
        (.step (sub (k - 1) xj) (mem_outN.mp xo).2 (.step (sub k ym) by_arc (.refl y)))
    rcases (show j = k ∨ j = k + 1 by omega) with e | e
    · rw [e] at xj; exact mem_union_left _ xj
    · rw [e] at xj; exact mem_union_right _ xj
  -- Any sink `s ∈ L k` has `outN D V s = L (k + 1)`, so `s` fans onto ALL of `L (k + 1)`!
  have sink_fan : ∀ s ∈ L k, (∀ x ∈ L k, D s x ≠ true) → ∀ w ∈ L (k + 1), D s w = true := by
    intro s hs hsink w hw
    have hsubF : outN D V s ⊆ L (k + 1) := fun x xo => by
      rcases mem_union.mp (keepN s hs xo) with h | h
      · exact absurd (mem_outN.mp xo).2 (hsink x h)
      · exact h
    have heq : outN D V s = L (k + 1) :=
      Finset.eq_of_subset_of_card_le hsubF (by
        have := quota k (by omega) (by omega) s hs
        omega)
    exact (mem_outN.mp (heq ▸ hw)).2
  -- Fix one sink `s0 ∈ L k` (exists since `L k` nonempty and `|L k| ≤ r - 1 ≤ q`).
  obtain ⟨y0, hy0⟩ := ne
  obtain ⟨s0, hs0, hs0_sink, -, -⟩ := walk_to_sink_acyclic (by omega) (L k).card (L k) le_rfl
    (by omega) (free.mono_set (sub k)) y0 hy0
  -- Now `L (k + 1)` is 100% forward-closed (`outN D V w ⊆ L (k + 1) ∪ L (k + 2)`):
  have keepFlat : ∀ w ∈ L (k + 1), outN D V w ⊆ L (k + 1) ∪ L (k + 2) := by
    intro w hw x xo
    obtain ⟨j, jle, xj⟩ := step (k + 1) (by omega) le_rfl w hw x xo
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exact (noRoot (k + 1) (by omega) le_rfl w hw x xo xj).elim
    by_cases hdeep : j ≤ k - 2
    · -- `w → x ∈ L j ⇝ b ∈ L (k - 1) → s0 ∈ L k → w`: length `(k - 1 - j) + 3 = k + 2 - j ≤ k + 1 < q`!
      exfalso
      obtain ⟨b, bW, wk⟩ := forward_chain_to_wide free sub (by omega) size
        (fun i a b => quota i a (by omega)) keepPrefix (k - 1 - j) j jpos (by omega) x xj
      have bs0 := (mem_outN.mp (fan b bW hs0)).2
      have s0w := sink_fan s0 hs0 hs0_sink w hw
      have wk1 := wk.snoc (sub k hs0) bs0
      have wk2 := wk1.snoc (sub (k + 1) hw) s0w
      exact free w (k - 1 - j + 1 + 1 + 1) (by omega) (by omega)
        (.step (sub j xj) (mem_outN.mp xo).2 wk2)
    by_cases hjP : j = k - 1
    · -- `w → x ∈ L (k - 1) → s0 ∈ L k → w`: 3-cycle!
      exfalso
      rw [hjP] at xj
      have xs0 := (mem_outN.mp (fan x xj hs0)).2
      have s0w := sink_fan s0 hs0 hs0_sink w hw
      exact free w 3 (by omega) (by omega)
        (.step (sub (k - 1) xj) (mem_outN.mp xo).2
          (.step (sub k hs0) xs0 (.step (sub (k + 1) hw) s0w (.refl w))))
    by_cases hjN : j = k
    · -- `x ∈ L k` reaches a sink `s ∈ L k` in `m ≤ |L k| - 1 ≤ r - 2` steps, then `s → w`:
      -- cycle `w → x ⇝ s → w` of length `m + 2 ≤ r ≤ q`!
      exfalso
      rw [hjN] at xj
      obtain ⟨s, hs, hssink, m, hm, wxs⟩ := walk_to_sink_acyclic (by omega) (L k).card (L k) le_rfl
        (by omega) (free.mono_set (sub k)) x xj
      have sw := sink_fan s hs hssink w hw
      have wV : Walk D V x w (m + 1) := (walk_mono_set (sub k) wxs).snoc (sub (k + 1) hw) sw
      exact free w (m + 2) (by omega) (by omega) (.step (sub k xj) (mem_outN.mp xo).2 wV)
    rcases (show j = k + 1 ∨ j = k + 2 by omega) with e | e
    · rw [e] at xj; exact mem_union_left _ xj
    · rw [e] at xj; exact mem_union_right _ xj
  -- Finally `L (k + 1)` has size `r ≤ q`, so it is acyclic and has a sink `z ∈ L (k + 1)`!
  obtain ⟨z, hz, hzsink⟩ := exists_sink (free.mono_set (sub (k + 1))) (card_pos.mp (by omega)) (by omega)
  have hzclean : outN D V z ⊆ L (k + 2) := fun x xo => by
    rcases mem_union.mp (keepFlat z hz xo) with h | h
    · exact absurd (mem_outN.mp xo).2 (hzsink x h)
    · exact h
  exact ⟨z, hz, hzclean, (quota (k + 1) (by omega) le_rfl z hz).trans (card_le_card hzclean)⟩

/-- **Unconditional Diagonal Shape 1 #5 Theorem (`f2_diag_return_flat_k4`, Brief 4 §F2):**
NO `keep`, NO `nodeep`, NO range condition! For ALL `5 ≤ r ≤ q` (including the diagonal `q = r`!),
over `[r, q + 1, ≤ r - 1, r]`, `L 4` contains a clean vertex and `r ≤ (L 5).card`! -/
theorem f2_diag_return_flat_k4 {D : CH.Digraph} {V : Finset ℕ} {q r u : ℕ}
    (L : ℕ → Finset ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r5 : 5 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 4 → ∀ x ∈ L i, Walk D V u x i)
    (h1 : (L 1).card = r) (h2 : (L 2).card = q + 1) (h3 : (L 3).card + 1 ≤ r) (h4 : (L 4).card = r)
    (quota : ∀ i, 1 ≤ i → i ≤ 4 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 4 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (d12 : Disjoint (L 1) (L 2)) (d23 : Disjoint (L 2) (L 3)) (ne3 : (L 3).Nonempty) :
    ∃ z ∈ L 4, outN D V z ⊆ L 5 ∧ r ≤ (L 5).card := by
  refine f2_tight_return_flat_of_keep (k := 3) L free sub r5 rq le_rfl (by omega) depth
    (fun i a b => by rw [show i = 1 by omega]; exact h1) h2 h3 h4 quota step d12 d23 ?_ ?_ ne3
  · intro i a b v vm y yo
    have hi : i = 1 := by omega
    subst hi
    obtain ⟨j, jle, yj⟩ := step 1 le_rfl (by omega) v vm y yo
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · have e := walk_zero (depth 0 (by omega) y yj)
      have wk := depth 1 (by omega) v vm
      rw [e] at wk
      exact (free y 2 (by omega) (by omega) (wk.snoc (mem_outN.mp yo).1 (mem_outN.mp yo).2)).elim
    · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · exact mem_union_left _ yj
      · exact mem_union_right _ yj
  · intro _ _ _ _ j j1 jk _
    omega

/-- **Climb-ready Diagonal Shape 1 #5 Killer (`f2_diag_return_flat_no_dip`):**
Directly eliminates `[r, r + 1, r - 1, r | < r]` on ALL diagonal cells `5 ≤ r = q` (including
`(9, 9), (10, 10), (11, 11), (12, 12)` from Brief 4 §F)! -/
theorem f2_diag_return_flat_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r u : ℕ}
    (L : ℕ → Finset ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r5 : 5 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 4 → ∀ x ∈ L i, Walk D V u x i)
    (h1 : (L 1).card = r) (h2 : (L 2).card = q + 1) (h3 : (L 3).card + 1 ≤ r) (h4 : (L 4).card = r)
    (quota : ∀ i, 1 ≤ i → i ≤ 4 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 4 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (d12 : Disjoint (L 1) (L 2)) (d23 : Disjoint (L 2) (L 3)) (ne3 : (L 3).Nonempty)
    (hdip : (L 5).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, hge⟩ := f2_diag_return_flat_k4 L free sub r5 rq depth h1 h2 h3 h4 quota step d12 d23 ne3
  omega

/-- **Unconditional Slack `≥ 2` Arbitrary-Depth Tight-Return-Then-Flat Killer (`f2_s2_return_flat_no_dip`):**
NO `keep`, NO `nodeep`, NO range condition! Kills `(r^{k-2}, q + 1, ≤ r - 1, r | ≤ r - 1)` for
ALL `5 ≤ r`, `r + 2 ≤ q`, `3 ≤ k`, `k + 2 ≤ q`! -/
theorem f2_s2_return_flat_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ}
    (L : ℕ → Finset ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r5 : 5 ≤ r) (rq2 : r + 2 ≤ q) (k3 : 3 ≤ k) (kq2 : k + 2 ≤ q)
    (depth : ∀ i, i ≤ k + 1 → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r)
    (hP : (L (k - 1)).card = q + 1)
    (hN : (L k).card + 1 ≤ r)
    (hFlat : (L (k + 1)).card = r)
    (quota : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (predP : ∀ z ∈ L (k - 1), ∃ p ∈ L (k - 2), D p z = true)
    (dPrev : Disjoint (L (k - 2)) (L (k - 1)))
    (dTop : Disjoint (L (k - 1)) (L k))
    (ne : (L k).Nonempty)
    (hdip : (L (k + 2)).card + 1 ≤ r) : False := by
  have hkeep := noBack_lt (k := k - 1) L free sub (by omega) (by omega)
    (fun i hi => depth i (by omega))
    (fun i a b => size i a (by omega))
    (fun i a b => quota i a (by omega))
    (fun i a b => step i a (by omega))
  have hnoDeep := top_back_low (k := k - 1) L free sub rq2 (by omega)
    (fun i hi => depth i (by omega))
    (fun i a b => size i a (by omega))
    (fun i a b => quota i a (by omega))
    (fun i a b => step i a (by omega))
    (by simpa [show k - 1 - 1 = k - 2 by omega] using predP)
  obtain ⟨_, _, _, hge⟩ := f2_tight_return_flat_of_keep L free sub r5 (by omega) k3 kq2 depth
    size hP hN hFlat quota step dPrev dTop (fun i a b => hkeep i a (by omega))
    (fun v vm y yo j j1 jk yj => hnoDeep v vm j (by omega) y yj (mem_outN.mp yo).2) ne
  omega

#print axioms walk_to_sink_acyclic
#print axioms f2_tight_return_flat_of_keep
#print axioms f2_diag_return_flat_k4
#print axioms f2_diag_return_flat_no_dip
#print axioms f2_s2_return_flat_no_dip

end LeanCH.BR.ExtLawSF2Diag
