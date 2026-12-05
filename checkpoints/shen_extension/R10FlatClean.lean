import checkpoints.shen_extension.EqualLayerTransit

/-! Flat-prefix lemmas extracted from the R10 worker source claude_Tsmall.lean.
Original SHA-256 643b30a4eb0d0d79035fc3d30a968a44b65af5795221400ac3651d02c22838da. -/

namespace LeanCH.BR.ClaudeTsmall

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

variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {h : ℕ → ℕ → ℕ} {r t : ℕ} {e b : ℕ → ℕ}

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
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp, by simp⟩⟩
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
      omega
    | succ c ih =>
      intro w wm n nw hn
      have h1 := hin1 w wm n nw (by omega)
      obtain ⟨w', wm', nw', le⟩ := F.descend i0t wm nw (card_pos.mp (by omega))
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

end LeanCH.BR.ClaudeTsmall

#print axioms LeanCH.BR.ClaudeTsmall.clean_vertex
#print axioms LeanCH.BR.ClaudeTsmall.cv_slack1
