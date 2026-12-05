import checkpoints.shen_extension.EqualLayerTransit

/-! The reach and covering lemmas used by the R10 unit-wide payment argument,
extracted from the local ClaudeWideLow development. The tight_pair strengthening
records the equality case in its two-source argument. -/
namespace LeanCH.BR.R10WideTail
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

/-- Vertices of `X` reached from `x` by a walk inside `X`. -/
noncomputable def reachIn (D : CH.Digraph) (X : Finset ℕ) (x : ℕ) : Finset ℕ :=
  open Classical in X.filter (fun y => ∃ m, Walk D X x y m)

/-- The heads in `A` of the vertices reached from `x` inside `P`. -/
noncomputable def coverIn (D : CH.Digraph) (P A : Finset ℕ) (x : ℕ) : Finset ℕ :=
  open Classical in A.filter (fun z => ∃ y ∈ reachIn D P x, D y z = true)

theorem mem_reachIn {D : CH.Digraph} {X : Finset ℕ} {x y : ℕ} :
    y ∈ reachIn D X x ↔ y ∈ X ∧ ∃ m, Walk D X x y m := by
  classical
  unfold reachIn; exact mem_filter

theorem mem_coverIn {D : CH.Digraph} {P A : Finset ℕ} {x z : ℕ} :
    z ∈ coverIn D P A x ↔ z ∈ A ∧ ∃ y ∈ reachIn D P x, D y z = true := by
  classical
  unfold coverIn; exact mem_filter

theorem reachIn_sub {D : CH.Digraph} {X : Finset ℕ} {x : ℕ} : reachIn D X x ⊆ X :=
  fun _ h => (mem_reachIn.mp h).1

theorem coverIn_sub {D : CH.Digraph} {P A : Finset ℕ} {x : ℕ} : coverIn D P A x ⊆ A :=
  fun _ h => (mem_coverIn.mp h).1

theorem walk_rank_le {D : CH.Digraph} {X : Finset ℕ} (h : ℕ → ℕ)
    (hh : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) {a z m : ℕ} (w : Walk D X a z m) :
    a ∈ X → h a ≤ h z := by
  induction w with
  | refl a => intro _; exact le_rfl
  | step hb hab _ ih => intro am; exact (hh _ am _ hb hab).le.trans (ih hb)

/-- A walk of length `m` inside a ranked set starts at a vertex reaching `≥ m + 1` vertices. -/
theorem reach_card {D : CH.Digraph} {X : Finset ℕ} (h : ℕ → ℕ)
    (hh : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) {a z m : ℕ} (w : Walk D X a z m) :
    a ∈ X → m + 1 ≤ (reachIn D X a).card := by
  classical
  induction w with
  | refl a =>
    intro am
    exact card_pos.mpr ⟨a, mem_reachIn.mpr ⟨am, 0, .refl a⟩⟩
  | @step a b c k hb hab w ih =>
    intro am
    have IH := ih hb
    have sub : insert a (reachIn D X b) ⊆ reachIn D X a := by
      intro y ym
      rcases mem_insert.mp ym with e | ym
      · subst e; exact mem_reachIn.mpr ⟨am, 0, .refl _⟩
      · obtain ⟨yX, m', wy⟩ := mem_reachIn.mp ym
        exact mem_reachIn.mpr ⟨yX, m' + 1, .step hb hab wy⟩
    have notin : a ∉ reachIn D X b := by
      intro am'
      obtain ⟨_, m', wy⟩ := mem_reachIn.mp am'
      have := walk_rank_le h hh wy hb
      have := hh a am b hb hab
      omega
    have := card_le_card sub
    rw [card_insert_of_notMem notin] at this
    omega

theorem reach_sub {D : CH.Digraph} {X : Finset ℕ} {x y : ℕ} (hy : y ∈ reachIn D X x) :
    reachIn D X y ⊆ reachIn D X x := by
  intro z zm
  obtain ⟨_, m, w⟩ := mem_reachIn.mp hy
  obtain ⟨zX, m', w'⟩ := mem_reachIn.mp zm
  exact mem_reachIn.mpr ⟨zX, m + m', w.append w'⟩

/-- **Cover.** `P` with `|P| ≤ q`, out-degree `≥ r`, heads in `P ∪ A`: the vertices reached from
`x ∈ P` inside `P` have at least `r` heads in `A` together (those of a sink). -/
theorem cover_card {D : CH.Digraph} {V P A : Finset ℕ} {q r : ℕ} (free : QFree D V q)
    (PV : P ⊆ V) (hP : P.card ≤ q)
    (quotaP : ∀ y ∈ P, r ≤ (outN D V y).card) (keepP : ∀ y ∈ P, outN D V y ⊆ P ∪ A)
    {x : ℕ} (xP : x ∈ P) : r ≤ (coverIn D P A x).card := by
  classical
  have Rsub : reachIn D P x ⊆ P := reachIn_sub
  obtain ⟨s, sm, ss⟩ := exists_sink (free.mono_set (Rsub.trans PV))
    ⟨x, mem_reachIn.mpr ⟨xP, 0, .refl x⟩⟩ ((card_le_card Rsub).trans hP)
  have sP := Rsub sm
  refine (quotaP s sP).trans (card_le_card ?_)
  intro z zm
  have sz := (mem_outN.mp zm).2
  rcases mem_union.mp (keepP s sP zm) with zP | zA
  · exfalso
    obtain ⟨_, m, w⟩ := mem_reachIn.mp sm
    exact ss z (mem_reachIn.mpr ⟨zP, m + 1, w.snoc zP sz⟩) sz
  · exact mem_coverIn.mpr ⟨zA, s, sm, sz⟩

/-- A covered vertex is reached from `x` within `|reach x|` steps. -/
theorem cover_walk {D : CH.Digraph} {V P A : Finset ℕ} {q : ℕ} (free : QFree D V q)
    (PV : P ⊆ V) (AV : A ⊆ V) (hP : P.card ≤ q) {x z : ℕ} (xP : x ∈ P)
    (zm : z ∈ coverIn D P A x) :
    ∃ n, n + 1 ≤ (reachIn D P x).card ∧ Walk D V x z (n + 1) := by
  obtain ⟨h, hh⟩ := exists_rank P (free.mono_set PV) hP
  obtain ⟨zA, y, ym, yz⟩ := mem_coverIn.mp zm
  obtain ⟨_, n, w⟩ := mem_reachIn.mp ym
  exact ⟨n, reach_card h hh w xP, (w.mono PV).snoc (AV zA) yz⟩

/-- A covered vertex returns to `x` by no walk of length `ℓ` with `|reach x| + ℓ ≤ q`. -/
theorem cover_far {D : CH.Digraph} {V P A : Finset ℕ} {q : ℕ} (free : QFree D V q)
    (PV : P ⊆ V) (AV : A ⊆ V) (hP : P.card ≤ q) {x v ℓ : ℕ} (xP : x ∈ P)
    (vc : v ∈ coverIn D P A x) (w : Walk D V v x ℓ) (hl : (reachIn D P x).card + ℓ ≤ q) :
    False := by
  obtain ⟨n, hn, wx⟩ := cover_walk free PV AV hP xP vc
  exact free x (n + 1 + ℓ) (by omega) (by omega) (wx.append w)

/-- With `|A| ≤ r + 1`, a vertex `t ∈ A` outside the cover of `x` leaves all of `A \ {t}`
covered. -/
theorem cover_all_but {D : CH.Digraph} {V P A : Finset ℕ} {q r : ℕ} (free : QFree D V q)
    (PV : P ⊆ V) (hP : P.card ≤ q) (hA : A.card ≤ r + 1)
    (quotaP : ∀ y ∈ P, r ≤ (outN D V y).card) (keepP : ∀ y ∈ P, outN D V y ⊆ P ∪ A)
    {x t : ℕ} (xP : x ∈ P) (tA : t ∈ A) (nc : t ∉ coverIn D P A x) :
    ∀ z ∈ A, z ≠ t → z ∈ coverIn D P A x := by
  classical
  intro z zA zt
  by_contra zc
  have sub : coverIn D P A x ⊆ (A.erase t).erase z := by
    intro y ym
    refine mem_erase.mpr ⟨fun e => zc (e ▸ ym), mem_erase.mpr ⟨fun e => nc (e ▸ ym),
      (mem_coverIn.mp ym).1⟩⟩
  have two : 1 < A.card := one_lt_card.mpr ⟨z, zA, t, tA, zt⟩
  have c1 := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨zt, zA⟩), card_erase_of_mem tA] at c1
  have := cover_card free PV hP quotaP keepP xP (A := A)
  omega

theorem tight_pair {D : CH.Digraph} {V P A : Finset ℕ} {q r : ℕ} (free : QFree D V q)
    (PV : P ⊆ V) (AV : A ⊆ V) (hP : P.card ≤ r) (hA : A.card ≤ r + 1) (rq : r + 1 ≤ q)
    (quotaP : ∀ y ∈ P, r ≤ (outN D V y).card) (keepP : ∀ y ∈ P, outN D V y ⊆ P ∪ A)
    {t1 t2 x1 x2 : ℕ} (t1A : t1 ∈ A) (t2A : t2 ∈ A) (x1P : x1 ∈ P) (x2P : x2 ∈ P)
    (a1 : D t1 x1 = true) (a2 : D t2 x2 = true) (ne : t1 ≠ t2) :
    q = r+1 ∧ P.card = r ∧ Disjoint (reachIn D P x1) (reachIn D P x2) ∧
    reachIn D P x1 ∪ reachIn D P x2 = P := by
  classical
  have hPq : P.card ≤ q := by omega
  have Rle : ∀ x, (reachIn D P x).card ≤ P.card := fun x => card_le_card reachIn_sub
  have nc : ∀ t x, x ∈ P → D t x = true → t ∉ coverIn D P A x := by
    intro t x xP tx tc
    exact cover_far free PV AV hPq xP tc (.step (PV xP) tx (.refl x)) (by have := Rle x; omega)
  have n1 := nc t1 x1 x1P a1
  have n2 := nc t2 x2 x2P a2
  -- the reach sets of `x1`, `x2` inside `P` are disjoint
  have disjR : Disjoint (reachIn D P x1) (reachIn D P x2) := by
    rw [disjoint_left]
    intro y y1 y2
    have yP : y ∈ P := (mem_reachIn.mp y1).1
    have sub : coverIn D P A y ⊆ (A.erase t1).erase t2 := by
      intro z zm
      obtain ⟨zA, y', y'm, y'z⟩ := mem_coverIn.mp zm
      refine mem_erase.mpr ⟨fun e => n2 (mem_coverIn.mpr ⟨t2A, y', reach_sub y2 y'm, e ▸ y'z⟩),
        mem_erase.mpr ⟨fun e => n1 (mem_coverIn.mpr ⟨t1A, y', reach_sub y1 y'm, e ▸ y'z⟩), zA⟩⟩
    have two : 1 < A.card := one_lt_card.mpr ⟨t1, t1A, t2, t2A, ne⟩
    have c1 := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, t2A⟩), card_erase_of_mem t1A] at c1
    have := cover_card free PV hPq quotaP keepP yP (A := A)
    omega
  have c12 := cover_all_but free PV hPq hA quotaP keepP x1P t1A n1 t2 t2A (Ne.symm ne)
  have c21 := cover_all_but free PV hPq hA quotaP keepP x2P t2A n2 t1 t1A ne
  obtain ⟨_, y1, y1m, y1z⟩ := mem_coverIn.mp c12
  obtain ⟨_, y2, y2m, y2z⟩ := mem_coverIn.mp c21
  obtain ⟨h, hh⟩ := exists_rank P (free.mono_set PV) hPq
  obtain ⟨_, n1', w1⟩ := mem_reachIn.mp y1m
  obtain ⟨_, n2', w2⟩ := mem_reachIn.mp y2m
  have b1 := reach_card h hh w1 x1P
  have b2 := reach_card h hh w2 x2P
  have cu := card_union_of_disjoint disjR
  have cu' := card_le_card (union_subset reachIn_sub reachIn_sub :
    reachIn D P x1 ∪ reachIn D P x2 ⊆ P)
  have W := (((((w1.mono PV).snoc (AV t2A) y1z).snoc (PV x2P) a2).append
    (w2.mono PV)).snoc (AV t1A) y2z).snoc (PV x1P) a1
  have high : q < (n1'+1+1+n2'+1+1) := by
    by_contra! low
    exact free x1 _ (by omega) low W
  exact ⟨by omega,by omega,disjR,eq_of_subset_of_card_le (union_subset reachIn_sub reachIn_sub) (by omega)⟩

theorem one_tail {D : CH.Digraph} {V P A : Finset ℕ} {q r : ℕ} (free : QFree D V q)
    (PV : P ⊆ V) (AV : A ⊆ V) (hP : P.card ≤ r) (hA : A.card ≤ r + 1) (rq : r + 2 ≤ q)
    (quotaP : ∀ y ∈ P, r ≤ (outN D V y).card) (keepP : ∀ y ∈ P, outN D V y ⊆ P ∪ A)
    {t1 t2 x1 x2 : ℕ} (t1A : t1 ∈ A) (t2A : t2 ∈ A) (x1P : x1 ∈ P) (x2P : x2 ∈ P)
    (a1 : D t1 x1 = true) (a2 : D t2 x2 = true) : t1 = t2 := by
  by_contra ne
  have eq := (tight_pair free PV AV hP hA (by omega) quotaP keepP t1A t2A x1P x2P a1 a2 ne).1
  omega

/-- **The tail is a source.** Same setting (`|A| ≤ r + 1`, `r + 2 ≤ q`): a vertex of `A` with an
arc into `P` has no in-neighbour in `A`. -/
theorem tail_source {D : CH.Digraph} {V P A : Finset ℕ} {q r : ℕ} (free : QFree D V q)
    (PV : P ⊆ V) (AV : A ⊆ V) (hP : P.card ≤ r) (hA : A.card ≤ r + 1) (rq : r + 2 ≤ q)
    (quotaP : ∀ y ∈ P, r ≤ (outN D V y).card) (keepP : ∀ y ∈ P, outN D V y ⊆ P ∪ A)
    {t x v : ℕ} (tA : t ∈ A) (xP : x ∈ P) (tx : D t x = true) (vA : v ∈ A)
    (vt : D v t = true) : False := by
  have hPq : P.card ≤ q := by omega
  have Rle : (reachIn D P x).card ≤ P.card := card_le_card reachIn_sub
  have nc : t ∉ coverIn D P A x := fun tc =>
    cover_far free PV AV hPq xP tc (.step (PV xP) tx (.refl x)) (by omega)
  have vt' : v ≠ t := by
    rintro rfl; exact free v 1 le_rfl (by omega) (.step (AV vA) vt (.refl v))
  have vc := cover_all_but free PV hPq hA quotaP keepP xP tA nc v vA vt'
  exact cover_far free PV AV hPq xP vc (.step (AV tA) vt (.step (PV xP) tx (.refl x)))
    (by omega)

/-- **The tail is a source, slack 1.** `|P| ≤ r`, `|A| ≤ r + 1`, `r + 1 ≤ q`, every vertex of `P`
with `≥ r` heads, all in `P ∪ A`. If `t ∈ A` has an arc into `x ∈ P` and an in-neighbour in `P`
(a BFS predecessor), then `t` has no in-neighbour in `A`. -/
theorem tail_source1 {D : CH.Digraph} {V P A : Finset ℕ} {q r : ℕ} (free : QFree D V q)
    (PV : P ⊆ V) (AV : A ⊆ V) (hP : P.card ≤ r) (hA : A.card ≤ r + 1) (rq : r + 1 ≤ q)
    (quotaP : ∀ y ∈ P, r ≤ (outN D V y).card) (keepP : ∀ y ∈ P, outN D V y ⊆ P ∪ A)
    {t x v p : ℕ} (tA : t ∈ A) (xP : x ∈ P) (tx : D t x = true) (pP : p ∈ P)
    (pt : D p t = true) (vA : v ∈ A) (vt : D v t = true) : False := by
  have hPq : P.card ≤ q := by omega
  have Rle : (reachIn D P x).card ≤ P.card := card_le_card reachIn_sub
  obtain ⟨h, hh⟩ := exists_rank P (free.mono_set PV) hPq
  have nc : t ∉ coverIn D P A x := fun tc =>
    cover_far free PV AV hPq xP tc (.step (PV xP) tx (.refl x)) (by omega)
  have vt' : v ≠ t := by
    rintro rfl; exact free v 1 le_rfl (by omega) (.step (AV vA) vt (.refl v))
  have vc := cover_all_but free PV hPq hA quotaP keepP xP tA nc v vA vt'
  obtain ⟨_, y, ym, yv⟩ := mem_coverIn.mp vc
  obtain ⟨_, n, w⟩ := mem_reachIn.mp ym
  have bn := reach_card h hh w xP
  by_cases short : n + 3 ≤ q
  · exact free x (n + 1 + 1 + 1) (by omega) (by omega)
      ((((w.mono PV).snoc (AV vA) yv).snoc (AV tA) vt).snoc (PV xP) tx)
  · -- the reach of `x` is all of `P`, so it contains the predecessor `p` of `t`
    have full : reachIn D P x = P :=
      eq_of_subset_of_card_le reachIn_sub (by omega)
    have pm : p ∈ reachIn D P x := by rw [full]; exact pP
    obtain ⟨_, n', w'⟩ := mem_reachIn.mp pm
    have bn' := reach_card h hh w' xP
    exact free x (n' + 1 + 1) (by omega) (by omega)
      (((w'.mono PV).snoc (AV tA) pt).snoc (PV xP) tx)

/-- **FL_e from any flat layer to a wide top.** Flat `L 1 … L (m-1)`, `|L m| = r + e`, `m < q`,
`r < q`. From `x ∈ L j` (`1 ≤ j < m`), at most `e` vertices of `L m` are not reached within
`max (m - j + 1) r` steps. -/
theorem far_wide_le {D : CH.Digraph} {V : Finset ℕ} {q r m u e j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) (mq : m < q)
    (depth : ∀ i, i ≤ m → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < m → (L i).card = r) (wide : (L m).card = r + e)
    (quota : ∀ i, 1 ≤ i → i < m → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < m → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (j1 : 1 ≤ j) (jm : j < m)
    {x : ℕ} (xm : x ∈ L j) (M : Finset ℕ) (Mm : M ⊆ L m)
    (far : ∀ z ∈ M, ¬ ∃ n, n ≤ max (m - j + 1) r ∧ Walk D V x z n) : M.card ≤ e := by
  have keep := noBack_lt L free sub rq mq depth size quota step
  set t := m - j with ht
  have := flat_excess_free (q := q) (r := r) (t := t) (y := x) (fun l => L (j + l))
    (fun l => if l = t then e else 0) (fun _ => 0) free (fun l => sub _) (by omega)
    (fun i hi => by
      show (L (j + i)).card ≤ q
      rw [size (j+i) (by omega) (by omega)]; omega)
    (fun i hi => by
      show (L (j + i)).card = r + (if i = t then e else 0)
      by_cases h : i = t
      · rw [ite_eq_left h, show j + i = m by omega, wide]
      · rw [ite_eq_right h, size (j+i) (by omega) (by omega)]; rfl)
    (fun i hi v vm => by
      have := quota (j+i) (by omega) (by omega) v vm
      omega)
    (fun i hi v vm => by
      have := keep (j+i) (by omega) (by omega) v vm
      simpa [Nat.add_assoc] using this)
    (by simpa using xm) M (by show M ⊆ L (j + t); rw [show j + t = m by omega]; exact Mm)
    (fun z zm ⟨n, hn, w⟩ => far z zm ⟨n, by rw [ht] at hn; exact hn, w⟩)
  have s1 : ∑ l ∈ range (t + 1), (if l = t then e else 0) = e := by
    rw [sum_range_succ, ite_eq_left rfl, sum_eq_zero (fun l hl => ite_eq_right (by
      have := mem_range.mp hl; omega))]; simp
  simp only [sum_const_zero, add_zero] at this
  omega

/-- **Deep head, unique predecessor.** Flat `L 1 … L (k-2)`, `|L (k-1)| = r + 1`, `r + 2 ≤ q`,
`3 ≤ k < q`. If `z` has an arc into `L j`, `j + 2 ≤ k`, then `z` has at most one
in-neighbour in `L (k-1)`. -/
theorem deep_pred_unique {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r + 2 ≤ q) (k3 : 3 ≤ k) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i + 1 < k → (L i).card = r) (sizeW : (L (k - 1)).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i + 1 < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i + 1 < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    {z x j : ℕ} (zV : z ∈ V) (jk : j + 2 ≤ k) (xj : x ∈ L j) (zx : D z x = true)
    {v1 v2 : ℕ} (v1m : v1 ∈ L (k - 1)) (v2m : v2 ∈ L (k - 1)) (a1 : D v1 z = true)
    (a2 : D v2 z = true) : v1 = v2 := by
  classical
  have xV := sub j xj
  rcases Nat.eq_zero_or_pos j with rfl | jpos
  · exfalso
    have e := walk_zero (depth 0 (by omega) x xj)
    subst e
    exact free u (k - 1 + 1 + 1) (by omega) (by omega)
      (((depth (k-1) (by omega) v1 v1m).snoc zV a1).snoc xV zx)
  by_contra ne
  have hM := far_wide_le (m := k - 1) (e := 1) (j := j) L free sub (by omega) (by omega)
    (fun i hi => depth i (by omega)) (fun i a b => size i a (by omega)) sizeW
    (fun i a b => quota i a (by omega)) (fun i a b => step i a (by omega)) jpos (by omega)
    xj {v1, v2} (by
      intro c cm
      rcases mem_insert.mp cm with rfl | cm
      · exact v1m
      · rw [mem_singleton.mp cm]; exact v2m)
    (by
      intro c cm ⟨n, hn, w⟩
      have : max (k - 1 - j + 1) r + 2 ≤ q := by
        rcases max_cases (k - 1 - j + 1) r with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
      rcases mem_insert.mp cm with rfl | cm
      · exact free x (n + 1 + 1) (by omega) (by omega) ((w.snoc zV a1).snoc xV zx)
      · rw [mem_singleton.mp cm] at w
        exact free x (n + 1 + 1) (by omega) (by omega) ((w.snoc zV a2).snoc xV zx))
  rw [card_pair ne] at hM
  omega


end LeanCH.BR.R10WideTail

#print axioms LeanCH.BR.R10WideTail.tight_pair
#print axioms LeanCH.BR.R10WideTail.tail_source1
#print axioms LeanCH.BR.R10WideTail.one_tail
#print axioms LeanCH.BR.R10WideTail.tail_source
