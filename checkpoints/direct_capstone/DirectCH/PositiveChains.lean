import checkpoints.direct_capstone.DirectCH.ExteriorBeyond
import checkpoints.direct_capstone.DirectCH.TwoCycleCosts

/-! # Two shortest cycles from a positive tight chain

The successors of the last singleton chain vertex form a wide layer.
A source inside that layer forces a long internal path. The vertices of
the path can be split between two disjoint shortest cycles.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace CycleExterior

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} {q : ℕ}

/-- A source of a wide layer must also have a successor inside that
layer. Otherwise all the other rows miss its sole target, and one of
them is itself a singleton row dominated by another. -/
theorem source_internal_of_erase (_hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (H Q : Finset V) (size : 3 ≤ H.card) (small : H.card ≤ q + 1) (two : Q.card = 2)
    (hit : ∀ u ∈ H, ∃ z ∈ Q, D u z)
    (targets : ∀ u ∈ H, ∀ z, D u z → z ∈ H ∨ z ∈ Q)
    {h : V} (mem : h ∈ H) (source : ∀ u ∈ H, ¬ D u h) : ∃ u ∈ H, D h u := by
  classical
  by_contra! no
  have hn := card_erase_add_one mem
  obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp (by omega : 1 < (H.erase h).card)
  have sink : ∃ a ∈ H.erase h, ∀ b ∈ H, ¬ D a b := by
    by_cases start : ∃ z ∈ H.erase h, D u z
    · obtain ⟨a, ha, _, closed⟩ := reachable_sink hf u (H.erase h) (by omega) start
      refine ⟨a, ha, fun b hb => ?_⟩
      by_cases eq : b = h
      · subst b
        exact source a (mem_erase.mp ha).2
      exact closed b (mem_erase.mpr ⟨eq, hb⟩)
    exact ⟨u, hu, fun b hb e => start ⟨b, mem_erase.mpr
      ⟨fun eq => source u (mem_erase.mp hu).2 (eq ▸ e), hb⟩, e⟩⟩
  obtain ⟨a, ha, stop⟩ := sink
  obtain ⟨b, hb, diff⟩ : ∃ b ∈ H.erase h, b ≠ a := by
    by_cases eq : u = a
    · exact ⟨v, hv, eq ▸ ne.symm⟩
    exact ⟨u, hu, eq⟩
  obtain ⟨nah, ah⟩ := mem_erase.mp ha
  obtain ⟨nbh, bh⟩ := mem_erase.mp hb
  obtain ⟨z, ez, nz⟩ := sep h a nah.symm
  obtain ⟨w, ew, nw⟩ := sep a h nah
  have mz := (targets h mem z ez).resolve_left (fun h => no z h ez)
  have mw := (targets a ah w ew).resolve_left (fun h => stop w h ew)
  have zw : z ≠ w := fun e => nz (e.symm ▸ ew)
  have eqQ : Q = {z, w} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset mz (singleton_subset_iff.mpr mw)) (by simp [two, zw]))
  obtain ⟨t, ht, et⟩ := hit b bh
  rw [eqQ, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl
  · obtain ⟨y, hy, ny⟩ := sep h b nbh.symm
    have my := (targets h mem y hy).resolve_left (fun h => no y h hy)
    rw [eqQ, mem_insert, mem_singleton] at my
    rcases my with rfl | rfl
    · exact ny et
    exact nw hy
  obtain ⟨y, hy, ny⟩ := sep a b diff.symm
  have my := (targets a ah y hy).resolve_left (fun h => stop y h hy)
  rw [eqQ, mem_insert, mem_singleton] at my
  rcases my with rfl | rfl
  · exact nz hy
  exact ny et

theorem source_internal (hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (H Q : Finset V) (size : 3 ≤ H.card) (small : H.card ≤ q) (two : Q.card = 2)
    (hit : ∀ u ∈ H, ∃ z ∈ Q, D u z)
    (targets : ∀ u ∈ H, ∀ z, D u z → z ∈ H ∨ z ∈ Q)
    {h : V} (mem : h ∈ H) (source : ∀ u ∈ H, ¬ D u h) : ∃ u ∈ H, D h u :=
  source_internal_of_erase hq hf sep H Q size (by omega) two hit targets mem source

omit [DecidableEq V] in
private lemma split_walk {u v : V} {n i : ℕ} (hi : i ≤ n) (w : hasWalk D n u v) :
    ∃ z, hasWalk D i u z ∧ hasWalk D (n - i) z v := by
  induction i generalizing u n with
  | zero => exact ⟨u, rfl, by simpa⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨r, e, path⟩ := w
      obtain ⟨z, fw, bw⟩ := ih (by omega : i ≤ n) path
      exact ⟨z, ⟨_, e, fw⟩, by simpa⟩

variable [Fintype V]

/-- The wide layer H of a tight chain, its next layer Q, and the
locations from which every vertex of H has an extra predecessor. -/
structure WideData (D : V → V → Prop) (q k : ℕ) (s x : V) (H Q : Finset V) : Prop where
  free : IsQFree D q
  pos : 0 < k
  small : k + 2 ≤ q
  sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z
  sat : ShortReturnComplete D q
  sx : hasWalk D k s x
  heads : ∀ u, u ∈ H ↔ D x u
  size : H.card = k + 3
  two : Q.card = 2
  first : H = cycleLayer D q s (k + 1)
  second : Q = cycleLayer D q s (k + 2)
  hit : ∀ u ∈ H, ∃ z ∈ Q, D u z
  targets : ∀ u ∈ H, ∀ z, D u z → z ∈ H ∨ z ∈ Q
  extra : ∀ u ∈ H, ∃ v, D v u ∧
    (v ∈ H ∨ ∃ i, k + 2 ≤ i ∧ i ≤ q ∧ i ≠ q - 1 ∧ v ∈ cycleLayer D q s i)

structure Wide (D : V → V → Prop) (q k : ℕ) (s x : V) (H Q : Finset V) : Prop
    extends WideData D q k s x H Q where
  origin : ∃ h ∈ H, ∀ u ∈ H, ¬ D u h

def internal (D : V → V → Prop) (H : Finset V) (u v : V) : Prop :=
  D u v ∧ v ∈ H

namespace Wide

variable {k : ℕ} {s x : V} {H Q : Finset V}

omit [DecidableEq V] in
lemma via_second (W : Wide D q k s x H Q) {u : V} {i : ℕ} (lo : k + 2 ≤ i) (hi : i ≤ q)
    (lay : u ∈ cycleLayer D q s i) : ∃ z ∈ Q, hasWalk D (i - (k + 2)) z u := by
  obtain ⟨fw, bw⟩ := mem_cycleLayer.mp lay
  obtain ⟨z, wz, zu⟩ := split_walk lo fw
  refine ⟨z, ?_, zu⟩
  rw [W.second]
  refine mem_cycleLayer.mpr ⟨wz, ?_⟩
  rw [show q + 1 - (k + 2) = (i - (k + 2)) + (q + 1 - i) by omega]
  exact hasWalk_append zu bw

/-- Choose a source h inside H and an external predecessor b. The
two second-layer vertices then have different roles. Only B can begin
a shortest route to b. Reaching a vertex pointing to B from h takes
at least k + 1 internal steps. The near-final singleton rows exclude
the penultimate layer as the location of b. -/
theorem source_path (W : Wide D q k s x H Q) :
    ∃ h A B b d, h ∈ H ∧ D h A ∧ A ≠ B ∧ Q = {A, B} ∧
      b ∈ cycleLayer D q s q ∧ D b h ∧ hasWalk D (q - (k + 2)) B b ∧
      k + 1 ≤ d ∧ d ≤ k + 2 ∧
      (∃ z, hasWalk (internal D H) d h z ∧ D z B) ∧
      ∀ n z, hasWalk (internal D H) n h z → D z B → d ≤ n := by
  classical
  have size := W.size
  have small := W.small
  have pos := W.pos
  obtain ⟨h, hh, source⟩ := W.origin
  obtain ⟨b, bh, hb⟩ := W.extra h hh
  obtain ⟨i, lo, hi, pen, lay⟩ := hb.resolve_left (fun hm => source _ hm bh)
  obtain ⟨B, hB, wb⟩ := W.via_second lo hi lay
  obtain ⟨A, hA, ha⟩ := W.hit h hh
  have dist (n : ℕ) (z : V) (w : hasWalk (internal D H) n h z) (e : D z B) :
      q < n + 1 + (i - (k + 2)) + 1 := by
    have path : hasWalk D n h z := hasWalk_mono (fun _ _ e => e.1) w
    by_contra! le
    exact W.free _ (by omega) le b ⟨_, bh, hasWalk_append
      (hasWalk_append path (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩)) wb⟩
  have neq : A ≠ B := by
    intro eq
    have := dist 0 h rfl (eq ▸ ha)
    omega
  have pair : Q = {A, B} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset hA (singleton_subset_iff.mpr hB)) (by simp [W.two, neq]))
  obtain ⟨r, hr, er⟩ := source_internal_of_erase (by omega) W.free W.sep H Q (by omega)
    (by omega) W.two W.hit W.targets hh source
  have rne : r ≠ h := by intro e; subst r; exact source h hh er
  have count := card_erase_add_one hh
  have free : IsQFree (internal D H) q := isQFree_mono (fun _ _ e => e.1) W.free
  obtain ⟨y, hy, ⟨l, hl, wy⟩, sink⟩ := reachable_sink free h (H.erase h) (by omega)
    ⟨r, mem_erase.mpr ⟨rne, hr⟩, er, hr⟩
  obtain ⟨yn, ym⟩ := mem_erase.mp hy
  obtain ⟨z, yz, nz⟩ := W.sep y h yn
  have inQ := (W.targets y ym z yz).resolve_left (fun hz => sink z (mem_erase.mpr
    ⟨fun e => source y ym (e ▸ yz), hz⟩) ⟨yz, hz⟩)
  rw [pair, mem_insert, mem_singleton] at inQ
  have eq := inQ.resolve_left (fun e => nz (e.symm ▸ ha))
  subst z
  have bound := dist l y wy yz
  have iq : i = q := by omega
  subst i
  have any : ∃ n, ∃ z, hasWalk (internal D H) n h z ∧ D z B := ⟨l, y, wy, yz⟩
  let d := Nat.find any
  obtain ⟨t, wt, et⟩ := Nat.find_spec any
  have md : d ≤ l := Nat.find_min' any ⟨y, wy, yz⟩
  have lower := dist d t wt et
  exact ⟨h, A, B, b, d, hh, ha, neq, pair, lay, bh, wb, by omega, by omega,
    ⟨t, wt, et⟩, fun _ z w e => Nat.find_min' any ⟨z, w, e⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma piece {n : ℕ} {p : ℕ → V} (step : ∀ i < n, D (p i) (p (i + 1)))
    {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : hasWalk D (j - i) (p i) (p j) := by
  cases n with
  | zero =>
    have h : i = j := by omega
    subst i
    rw [Nat.sub_self]
    rfl
  | succ n => exact segment step ij jn

omit [DecidableEq V] in
private lemma leave (W : Wide D q k s x H Q) {u v : V} (hu : u ∈ H) (hv : v ∉ H)
    {n : ℕ} (path : hasWalk D n u v) :
    ∃ i j a b, n = i + j + 1 ∧ hasWalk (internal D H) i u a ∧ D a b ∧ b ∈ Q ∧
      hasWalk D j b v := by
  induction n generalizing u with
  | zero => exact (hv ((show u = v from path) ▸ hu)).elim
  | succ n ih =>
    obtain ⟨b, e, p⟩ := path
    by_cases hm : b ∈ H
    · obtain ⟨i, j, a, c, len, fw, edge, mem, bw⟩ := ih hm p
      exact ⟨i + 1, j, a, c, by omega, ⟨_, ⟨e, hm⟩, fw⟩, edge, mem, bw⟩
    exact ⟨0, n, u, b, by omega, rfl, e, (W.targets u hu b e).resolve_left hm, p⟩

/-- When the path takes all k + 3 vertices, maximality permits
starting it one step later. Any short return from its second vertex
would either shorten the path or close a short walk through A. -/
private lemma second_entry (W : Wide D q k s x H Q)
    {h A B b u : V} (ha : D h A) (pair : Q = {A, B})
    (last : b ∈ cycleLayer D q s q) (bh : D b h) (hu : internal D H h u)
    (least : ∀ n z, hasWalk (internal D H) n h z → D z B → k + 2 ≤ n) : D b u := by
  have small := W.small
  rcases W.sat u b with e | ⟨n, hn, path⟩
  · exact e
  have miss : b ∉ H := by
    rw [W.first]
    intro h
    have := layer_unique W.free (by omega) le_rfl h last
    omega
  obtain ⟨i, j, a, z, len, fw, e, hz, bw⟩ := W.leave hu.2 miss path
  have low := layer_minimal W.free le_rfl last
    (hasWalk_append (mem_cycleLayer.mp (show z ∈ cycleLayer D q s (k + 2) by
      rwa [← W.second])).1 bw)
  rw [pair, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact (W.free (j + 1 + 1) (by omega) (by omega) b ⟨_, bh, _, ha, bw⟩).elim
  have := least (i + 1) a ⟨_, hu, fw⟩ e
  omega

/-- If the spare vertex t misses A, it hits B and has an internal
successor hitting A. Thus it reaches both A and B within two steps,
so it needs an internal predecessor. Minimality pins that predecessor
to position k and the previous endpoint can be used as the spare. -/
private lemma swap_spare (W : Wide D q k s x H Q)
    {A B t : V} (pair : Q = {A, B}) {p : ℕ → V}
    (step : ∀ i < k + 1, internal D H (p i) (p (i + 1)))
    (least : ∀ n z, hasWalk (internal D H) n (p 0) z → D z B → k + 1 ≤ n)
    (last : D (p (k + 1)) B) (ht : t ∈ H) (nt : ¬ D t A)
    (cover : ∀ u ∈ H, u = t ∨ ∃ i ≤ k + 1, u = p i)
    (spare : ∀ i ≤ k + 1, p i ≠ t) :
    D t B ∧ D (p k) t ∧ D (p (k + 1)) A := by
  have pos := W.pos
  have small := W.small
  have full := (step k (by omega)).2
  have tb : D t B := by
    obtain ⟨z, hz, e⟩ := W.hit t ht
    rw [pair, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (nt e).elim
    exact e
  obtain ⟨u, tu, nu⟩ := W.sep t _ (spare _ le_rfl).symm
  have um : u ∈ H := by
    apply (W.targets t ht u tu).resolve_right
    intro h
    rw [pair, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact nt tu
    exact nu last
  have sink : ∀ y ∈ H, ¬ D (p (k + 1)) y := by
    obtain ⟨h, hh, source⟩ := W.origin
    have size := W.size
    obtain ⟨r, hr, er⟩ := source_internal_of_erase (by omega) W.free W.sep H Q (by omega)
      (by omega) W.two W.hit W.targets hh source
    have count := card_erase_add_one hh
    obtain ⟨z, hm, _, stop'⟩ := reachable_sink W.free h (H.erase h) (by omega)
      ⟨r, mem_erase.mpr ⟨fun e => source h hh (e ▸ er), hr⟩, er⟩
    have hz := (mem_erase.mp hm).2
    have stop (v : V) (hv : v ∈ H) (e : D z v) : False :=
      stop' v (mem_erase.mpr ⟨fun eq => source z hz (eq ▸ e), hv⟩) e
    rcases cover z hz with h | ⟨i, hi, h⟩
    · exact (stop u um (h.symm ▸ tu)).elim
    subst z
    by_cases eq : i = k + 1
    · exact eq ▸ stop
    have e := step i (by omega)
    exact (stop _ e.2 e.1).elim
  have hitA (v : V) (hv : v ∈ H) (nv : v ≠ t) : D v A := by
    obtain ⟨i, hi, rfl⟩ := (cover v hv).resolve_left nv
    by_cases eq : i = k + 1
    · subst i
      obtain ⟨z, e, nz⟩ := W.sep _ t (spare _ le_rfl)
      have mem := (W.targets _ full z e).resolve_left (fun h => sink z h e)
      rw [pair, mem_insert, mem_singleton] at mem
      exact (mem.resolve_right (fun h => nz (h.symm ▸ tb))) ▸ e
    obtain ⟨z, hz, e⟩ := W.hit (p i) hv
    rw [pair, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact e
    have walk := piece step (Nat.zero_le i) hi
    rw [Nat.sub_zero] at walk
    exact (eq (le_antisymm hi (least i _ walk e))).elim
  have ua := hitA u um (fun e => isQFree_irrefl (by omega) W.free t (e ▸ tu))
  obtain ⟨v, vt, hv⟩ := W.extra t ht
  have vm : v ∈ H := by
    apply hv.resolve_right
    rintro ⟨i, lo, hi, _, lay⟩
    obtain ⟨z, hz, zv⟩ := W.via_second lo hi lay
    rw [pair, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact W.free (i - (k + 2) + 1 + 1 + 1) (by omega) (by omega) v ⟨_, vt, _, tu, _, ua, zv⟩
    exact W.free (i - (k + 2) + 1 + 1) (by omega) (by omega) v ⟨_, vt, _, tb, zv⟩
  obtain ⟨i, hi, rfl⟩ := (cover v vm).resolve_left
    (fun h => isQFree_irrefl (by omega) W.free t (h ▸ vt))
  have path := piece step (Nat.zero_le i) hi
  rw [Nat.sub_zero] at path
  have low := least (i + 1) t (hasWalk_append path
    (show hasWalk (internal D H) 1 _ _ from ⟨_, ⟨vt, ht⟩, rfl⟩)) tb
  have lt : i ≠ k + 1 := fun h => sink t ht (h ▸ vt)
  rw [show i = k by omega] at vt
  exact ⟨tb, vt, hitA _ full (spare _ le_rfl)⟩

/-- A path of k + 2 vertices in H and a distinct spare vertex.
The spare t points to A, as does the initial vertex of the path.
Following the whole path instead leads to B. -/
theorem chosen_paths (W : Wide D q k s x H Q) :
    ∃ t A B b, ∃ p : ℕ → V, t ∈ H ∧ D t A ∧ A ∈ Q ∧ B ∈ Q ∧
      b ∈ cycleLayer D q s q ∧ D b (p 0) ∧ D (p 0) A ∧ D (p (k + 1)) B ∧
      hasWalk D (q - (k + 2)) B b ∧
      (∀ i ≤ k + 1, p i ∈ H ∧ p i ≠ t) ∧
      (∀ i < k + 1, D (p i) (p (i + 1))) := by
  classical
  obtain ⟨h, A, B, b, d, hh, ha, _, pair, last, bh, wb, lo, hi, ⟨z, wz, ez⟩, least⟩ :=
    W.source_path
  obtain ⟨p, hp, pe, step⟩ := sequence_of_walk wz
  subst h
  subst z
  have hA : A ∈ Q := by simp [pair]
  have hB : B ∈ Q := by simp [pair]
  have small := W.small
  have mem (i : ℕ) (h : i ≤ d) : p i ∈ H := by
    cases i with
    | zero => exact hh
    | succ i => exact (step i h).2
  have strict (i j : ℕ) (ij : i < j) (jd : j ≤ d) : p i ≠ p j := by
    intro eq
    have path : hasWalk D (j - i) (p i) (p j) :=
      hasWalk_mono (fun _ _ e => e.1) (piece step ij.le jd)
    rw [eq] at path
    exact W.free _ (by omega) (by omega) _ path
  have first (i : ℕ) (id : i < d) : D (p i) A := by
    obtain ⟨u, hu, e⟩ := W.hit _ (mem i id.le)
    rw [pair, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact e
    have path := piece step (Nat.zero_le i) id.le
    rw [Nat.sub_zero] at path
    exact (id.not_ge (least i _ path e)).elim
  by_cases long : d = k + 2
  · subst d
    have bt := W.second_entry ha pair last bh (step 0 (by omega)) least
    refine ⟨p 0, A, B, b, fun i => p (i + 1), hh, ha, hA, hB, last, bt,
      first 1 (by omega), ez, wb, ?_, fun i h => (step (i + 1) (by omega)).1⟩
    exact fun i h => ⟨mem _ (by omega), (strict 0 (i + 1) (by omega) (by omega)).symm⟩
  have he : d = k + 1 := by omega
  subst d
  let S := (range (k + 2)).image p
  have sub : S ⊆ H := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact mem _ (Nat.le_of_lt_succ (mem_range.mp hi))
  have size : S.card = k + 2 := by
    refine (card_image_of_injOn ?_).trans (card_range _)
    intro i hi j hj eq
    have := mem_range.mp hi
    have := mem_range.mp hj
    rcases lt_trichotomy i j with ij | ij | ij
    · exact (strict i j ij (by omega) eq).elim
    · exact ij
    exact (strict j i ij (by omega) eq.symm).elim
  obtain ⟨t, ht, nt⟩ := exists_mem_notMem_of_card_lt_card (by rw [W.size, size]; omega :
    S.card < H.card)
  have spare (i : ℕ) (hi : i ≤ k + 1) : p i ≠ t :=
    fun e => nt (mem_image.mpr ⟨i, mem_range.mpr (by omega), e⟩)
  by_cases ta : D t A
  · exact ⟨t, A, B, b, p, ht, ta, hA, hB, last, bh, ha, ez, wb,
      fun i hi => ⟨mem i hi, spare i hi⟩, fun i hi => (step i hi).1⟩
  have cover (u : V) (hu : u ∈ H) : u = t ∨ ∃ i ≤ k + 1, u = p i := by
    have eq : H = insert t S := Eq.symm (eq_of_subset_of_card_le (insert_subset ht sub)
      (by rw [W.size, card_insert_of_notMem nt, size]))
    rw [eq] at hu
    rcases mem_insert.mp hu with e | h
    · exact Or.inl e
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact Or.inr ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), rfl⟩
  obtain ⟨tb, e, fin⟩ := W.swap_spare pair step least ez ht ta cover spare
  let r := fun i => if i ≤ k then p i else t
  have r0 : r 0 = p 0 := ite_eq_left (Nat.zero_le _)
  have rk : r (k + 1) = t := ite_eq_right (by omega)
  refine ⟨p (k + 1), A, B, b, r, mem _ le_rfl, fin, hA, hB, last, by rwa [r0], by rwa [r0],
    by rwa [rk], wb, ?_, ?_⟩
  · intro i hi
    by_cases h : i ≤ k
    · rw [show r i = p i from ite_eq_left h]
      exact ⟨mem i hi, strict i _ (by omega) le_rfl⟩
    rw [show r i = t from ite_eq_right h]
    exact ⟨ht, (spare _ le_rfl).symm⟩
  intro i hi
  rw [show r i = p i from ite_eq_left (by omega)]
  by_cases h : i = k
  · subst i
    rwa [rk]
  rw [show r (i + 1) = p (i + 1) from ite_eq_left (by omega)]
  exact (step i hi).1

omit [DecidableEq V] [Fintype V] in
private lemma stitch {p : ℕ → V} {l m : ℕ} (lt : l < m)
    (step : ∀ i < l, D (p i) (p (i + 1))) {z y : V} (e : D (p l) z)
    (path : hasWalk D (m - (l + 1)) z y) :
    ∃ f : ℕ → V, (∀ i ≤ l, f i = p i) ∧ f (l + 1) = z ∧ f m = y ∧
      ∀ i < m, D (f i) (f (i + 1)) := by
  obtain ⟨r, r0, rend, rs⟩ := sequence_of_walk path
  let f := fun i => if i ≤ l then p i else r (i - (l + 1))
  have next : f (l + 1) = z := by simp [f, r0]
  refine ⟨f, fun _ hi => ite_eq_left hi, next, by simpa [f, lt.not_ge] using rend, ?_⟩
  intro i hi
  rcases lt_trichotomy i l with low | eq | high
  · simpa [f, low.le, low] using step i low
  · subst i
    rw [next, show f l = p l from ite_eq_left le_rfl]
    exact e
  have h := rs (i - (l + 1)) (by omega)
  unfold f
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show i + 1 - (l + 1) = i - (l + 1) + 1 by omega]
  exact h

/-- Split the graph into two shortest cycles. One follows the singleton
chain to x and the spare vertex t. The other uses all remaining vertices
of H. If their later segments met, switching at the meeting point would
give a return to b of length at most q. -/
theorem rings (W : Wide D q k s x H Q) :
    ∃ F G : Fin (q + 1) → V, CycleContacts.Ring D F ∧ CycleContacts.Ring D G ∧
      ∀ i j, F i ≠ G j := by
  obtain ⟨t, A, B, b, p, ht, ta, hA, hB, last, bh, ha, fin, wb, visited, step⟩ := W.chosen_paths
  have small := W.small
  have pos := W.pos
  rw [W.second] at hA hB
  obtain ⟨u, u0, uk, us⟩ := sequence_of_walk W.sx
  let v := fun i => if i ≤ k then u i else t
  have vk : v (k + 1) = t := ite_eq_right (by omega)
  have vs (i : ℕ) (hi : i < k + 1) : D (v i) (v (i + 1)) := by
    rw [show v i = u i from ite_eq_left (by omega)]
    by_cases eq : i = k
    · subst i
      rw [uk, vk]
      exact (W.heads t).mp ht
    rw [show v (i + 1) = u (i + 1) from ite_eq_left (by omega)]
    exact us i (by omega)
  obtain ⟨f, fp, fa, fend, fs⟩ := stitch (by omega : k + 1 < q + 1) vs
    (show D (v (k + 1)) A by rwa [vk]) (mem_cycleLayer.mp hA).2
  have f0 : f 0 = s := (fp 0 (by omega)).trans (by simp [v, u0])
  have fw := fend.trans f0.symm
  obtain ⟨r, rp, rb, rend, rs⟩ := stitch (by omega : k + 1 < q) step fin wb
  let g := fun i => if i ≤ q then r i else p 0
  have gp (i : ℕ) (hi : i ≤ k + 1) : g i = p i :=
    (show g i = r i from ite_eq_left (by omega)).trans (rp i hi)
  have gw : g (q + 1) = g 0 := (show g (q + 1) = p 0 from ite_eq_right (by omega)).trans
    (gp 0 (by omega)).symm
  have gq : g q = b := (show g q = r q from ite_eq_left le_rfl).trans rend
  have gb : g (k + 2) = B := (show g (k + 2) = r (k + 2) from ite_eq_left (by omega)).trans rb
  have gs (i : ℕ) (hi : i < q + 1) : D (g i) (g (i + 1)) := by
    by_cases eq : i = q
    · subst i
      rwa [gq, gw, gp 0 (by omega)]
    rw [show g i = r i from ite_eq_left (by omega), show g (i + 1) = r (i + 1) from ite_eq_left (by omega)]
    exact rs i (by omega)
  refine ⟨_, _, as_ring (by omega) f fw fs, as_ring (by omega) g gw gs, ?_⟩
  intro i j eq
  change f i.val = g j.val at eq
  have fi : f i.val ∈ cycleLayer D q s i.val := by
    rw [← f0]
    exact on_cycleLayer fs fw (by omega)
  rw [eq] at fi
  by_cases low : j.val ≤ k + 1
  · have hj := (visited j.val low).1
    rw [W.first, ← gp j.val low] at hj
    have same := layer_unique W.free (by omega) (by omega) fi hj
    rw [same, fp _ le_rfl, vk, gp _ low] at eq
    exact (visited j.val low).2 eq.symm
  have start := segment gs (i := k + 2) (j := j.val) (by omega) (by omega)
  rw [gb] at start
  have stop := segment gs (i := j.val) (j := q) (by omega) (by omega)
  rw [gq] at stop
  have gj : g j.val ∈ cycleLayer D q s j.val := by
    have path1 := hasWalk_append (mem_cycleLayer.mp hB).1 start
    have path2 := hasWalk_append stop (mem_cycleLayer.mp last).2
    rw [show k + 2 + (j.val - (k + 2)) = j.val by omega] at path1
    rw [show q - j.val + (q + 1 - q) = q + 1 - j.val by omega] at path2
    exact mem_cycleLayer.mpr ⟨path1, path2⟩
  have same := layer_unique W.free (by omega) (by omega) fi gj
  have path := segment fs (i := k + 2) (j := i.val) (by omega) (by omega)
  rw [fa, eq] at path
  exact W.free (i.val - (k + 2) + (q - j.val) + 1 + 1) (by omega) (by omega) b
    ⟨_, bh, _, ha, hasWalk_append path stop⟩

end Wide

/-- The positive tight chain supplies all the data of the wide layer
argument as soon as its successor set has a source. -/
theorem wide_of_tight_chain [DecidableRel D] (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (sat : ShortReturnComplete D q)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    {s x : V} {k : ℕ} (pos : 0 < k) (small : k + 2 ≤ q)
    (last : (inN D s).card = 2) (pred : ∀ u, D u s → u ∉ L)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s) (deg : (outN D x).card = k + 3)
    (width : ∀ i, k + 1 < i → i ≤ q → (cycleLayer D q s i).card = 2)
    (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i) :
    WideData D q k s x (outN D x) (cycleLayer D q s (k + 2)) := by
  classical
  have sx : hasWalk D k s x := by
    suffices ∀ n y, hasWalk (fun a b => b ∈ L ∧ D b a) n y s → hasWalk D n s y from
      this _ _ chain
    intro n y
    induction n generalizing y with
    | zero => exact fun h => (show y = s from h).symm
    | succ n ih =>
      rintro ⟨z, ⟨_, ez⟩, path⟩
      exact hasWalk_append (ih _ path) (show hasWalk D 1 _ _ from ⟨_, ez, rfl⟩)
  have row (b : V) (hb : b ∈ L) (j l : V) (e : D b j) (e' : D b l) : j = l :=
    card_le_one.mp ((mem b).mp hb) _ (mem_outN.mpr e) _ (mem_outN.mpr e')
  have first : outN D x = cycleLayer D q s (k + 1) := by
    ext u
    rw [mem_outN]
    constructor
    · intro e
      obtain ⟨i, hi, lay⟩ := all u
      have path := hasWalk_append sx (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩)
      have ns : u ≠ s := fun h => hf _ (by omega) (by omega) _ (h ▸ path)
      have nx : x ∉ L := fun h => by have := (mem x).mp h; omega
      have lo := after_chain sep L mem nx e ns chain (mem_cycleLayer.mp lay).1
      have high := layer_minimal hf hi lay path
      rw [show i = k + 1 by omega] at lay
      exact lay
    intro lay
    obtain ⟨v, sv, e⟩ := before_last (mem_cycleLayer.mp lay).1
    exact (follow_chain L row chain sv).symm ▸ e
  have hit (u : V) (hu : u ∈ outN D x) : ∃ z ∈ cycleLayer D q s (k + 2), D u z :=
    next_layer s small (first ▸ hu)
  refine ⟨hf, pos, small, sep, sat, sx, fun _ => mem_outN, deg,
    width _ (by omega) small, first, rfl, hit, ?_, ?_⟩
  · intro u hu z e
    obtain ⟨i, hi, hz⟩ := all z
    have path := hasWalk_append (mem_cycleLayer.mp (show u ∈ cycleLayer D q s (k + 1)
      from first ▸ hu)).1 (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩)
    have high := layer_minimal hf hi hz path
    by_cases one : u ∈ L
    · obtain ⟨v, hv, ev⟩ := hit u hu
      exact Or.inr ((row u one _ _ ev e) ▸ hv)
    have ns : z ≠ s := fun h => hf _ (by omega) (by omega) _ (h ▸ path)
    have low := after_chain sep L mem one e ns chain (mem_cycleLayer.mp hz).1
    by_cases eq : i = k + 2
    · right; rwa [eq] at hz
    left
    rw [first]
    rw [show i = k + 1 by omega] at hz
    exact hz
  intro u hu
  obtain ⟨z, hz, nu⟩ := exists_mem_notMem_of_card_lt_card (s := {u}) (t := outN D x)
    (by rw [card_singleton]; omega)
  obtain ⟨v, vu, no⟩ := rev u z (fun eq => nu (mem_singleton.mpr eq.symm))
  refine ⟨v, vu, ?_⟩
  by_cases vh : v ∈ outN D x
  · exact Or.inl vh
  obtain ⟨i, hi, lay⟩ := all v
  have path := hasWalk_append (mem_cycleLayer.mp lay).1 (show hasWalk D 1 _ _ from ⟨_, vu, rfl⟩)
  have low := layer_minimal hf (by omega : k + 1 ≤ q) (first ▸ hu) path
  have ik : i ≠ k := by
    intro eq
    rw [eq] at lay
    exact no ((follow_chain L row chain (mem_cycleLayer.mp lay).1) ▸ mem_outN.mp hz)
  have ik1 : i ≠ k + 1 := fun eq => vh (by rw [first]; rwa [eq] at lay)
  have ls : k + 2 ≤ i := by omega
  refine Or.inr ⟨i, ls, hi, ?_, lay⟩
  intro eq
  have one := late_singletons hf sep rev L mem pred chain width all last
    (by omega : k + 1 < i) (by omega) (by omega) lay
  obtain ⟨r, hr, er⟩ := next_layer s (by omega : i < q) lay
  have same := row v one _ _ vu er
  subst r
  have := layer_unique hf (by omega : k + 1 ≤ q) (by omega) (first ▸ hu) hr
  omega

end CycleExterior

theorem PurePSDCriticalObstruction.wideData_of_positive_chain {q m : ℕ}
    (P : PurePSDCriticalObstruction q m)
    {s x : Fin m} {k : ℕ} (pos : 0 < k) (bound : 2 * k + 1 ≤ q) :
    let _ := P.decAdj
    let L := univ.filter fun i => (outN P.adj i).card ≤ 1
    (inN P.adj s).card = 2 → (∀ a, P.adj a s → a ∉ L) →
      hasWalk (fun a b => b ∈ L ∧ P.adj b a) k x s →
      (outN P.adj x).card = k + 3 →
      (∀ i, k + 1 < i → i ≤ q → (CycleExterior.cycleLayer P.adj q s i).card = 2) →
      (∀ u, ∃ i ≤ q, u ∈ CycleExterior.cycleLayer P.adj q s i) →
      CycleExterior.WideData P.adj q k s x (outN P.adj x)
        (CycleExterior.cycleLayer P.adj q s (k + 2)) := by
  classical
  let _ := P.decAdj
  have hq := P.hq
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  have rev (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj z x ∧ ¬ P.adj z y := by
    by_contra! h
    exact P.not_inN_subset hne (fun _ hz => mem_inN.mpr (h _ (mem_inN.mp hz)))
  have sat : ShortReturnComplete P.adj q := by
    obtain ⟨E, sub, free, complete⟩ := exists_shortReturnComplete P.adj P.hfree
    have eq : E = P.adj := by
      funext u v
      apply propext
      refine ⟨fun e => ?_, sub u v⟩
      by_contra hn
      have ne : u ≠ v := by intro h; subst v; exact isQFree_irrefl (by omega) free u e
      apply P.hmax u v ne hn
      apply isQFree_mono _ free
      rintro i j (h | ⟨rfl, rfl⟩)
      · exact sub i j h
      exact e
    rwa [eq] at complete
  dsimp only
  intro last pred chain deg width all
  let L := univ.filter fun i => (outN P.adj i).card ≤ 1
  exact CycleExterior.wide_of_tight_chain P.hfree sep rev sat L (by simp [L]) pos
    (by omega) last pred chain deg width all

/-- A positive tight chain with a source among the successors of its
last vertex always gives two disjoint shortest cycles. -/
theorem PurePSDCriticalObstruction.disjoint_cycles_of_sourced_chain {q m : ℕ}
    (P : PurePSDCriticalObstruction q m)
    {s x : Fin m} {k : ℕ} (pos : 0 < k) (bound : 2 * k + 1 ≤ q) :
    let _ := P.decAdj
    let L := univ.filter fun i => (outN P.adj i).card ≤ 1
    (inN P.adj s).card = 2 → (∀ a, P.adj a s → a ∉ L) →
      hasWalk (fun a b => b ∈ L ∧ P.adj b a) k x s →
      (outN P.adj x).card = k + 3 →
      (∀ i, k + 1 < i → i ≤ q → (CycleExterior.cycleLayer P.adj q s i).card = 2) →
      (∀ u, ∃ i ≤ q, u ∈ CycleExterior.cycleLayer P.adj q s i) →
      (∃ h ∈ outN P.adj x, ∀ u ∈ outN P.adj x, ¬ P.adj u h) →
      ∃ A B : Fin (q + 1) → Fin m, CycleContacts.Ring P.adj A ∧
        CycleContacts.Ring P.adj B ∧ ∀ i j, A i ≠ B j := by
  let _ := P.decAdj
  dsimp only
  intro last pred chain deg width all source
  have data := P.wideData_of_positive_chain pos bound last pred chain deg width all
  exact CycleExterior.Wide.rings ⟨data, source⟩

/-- From cutoff four onwards the wide layer is small enough that
a source is automatic. -/
theorem PurePSDCriticalObstruction.disjoint_cycles_of_positive_chain {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (hq : 4 ≤ q)
    {s x : Fin m} {k : ℕ} (pos : 0 < k) (bound : 2 * k + 1 ≤ q) :
    let _ := P.decAdj
    let L := univ.filter fun i => (outN P.adj i).card ≤ 1
    (inN P.adj s).card = 2 → (∀ a, P.adj a s → a ∉ L) →
      hasWalk (fun a b => b ∈ L ∧ P.adj b a) k x s →
      (outN P.adj x).card = k + 3 →
      (∀ i, k + 1 < i → i ≤ q → (CycleExterior.cycleLayer P.adj q s i).card = 2) →
      (∀ u, ∃ i ≤ q, u ∈ CycleExterior.cycleLayer P.adj q s i) →
      ∃ A B : Fin (q + 1) → Fin m, CycleContacts.Ring P.adj A ∧
        CycleContacts.Ring P.adj B ∧ ∀ i j, A i ≠ B j := by
  classical
  let _ := P.decAdj
  dsimp only
  intro last pred chain deg width all
  apply P.disjoint_cycles_of_sourced_chain pos bound last pred chain deg width all
  obtain ⟨u, hu⟩ := P.outN_nonempty x
  obtain ⟨v, hv⟩ := P.outN_nonempty u
  obtain ⟨h, hh, _, stop⟩ := CycleExterior.reachable_sink (isQFree_revAdj P.hfree) v
    (outN P.adj x) (by omega) ⟨u, hu, (mem_outN (adj := P.adj)).mp hv⟩
  exact ⟨h, hh, stop⟩

namespace CycleExterior
variable {V : Type*} [DecidableEq V] {D : V → V → Prop} {q : ℕ}

/-- A source-free set with size equal to the girth has exactly
one internal successor per vertex. Deleting a vertex forces a private
successor, and those successors already exhaust the set. -/
theorem internal_permutation (hq : 1 ≤ q) (hf : IsQFree D q)
    (H : Finset V) (size : H.card = q + 1)
    (full : ∀ u ∈ H, ∃ v ∈ H, D v u) :
    ∃ f : V → V, (∀ u ∈ H, f u ∈ H) ∧ (∀ u ∈ H, D u (f u)) ∧
      (∀ u ∈ H, ∀ v ∈ H, D u v → v = f u) := by
  classical
  obtain ⟨r, _⟩ := card_pos.mp (by omega : 0 < H.card)
  have : Nonempty V := ⟨r⟩
  have find (u : V) (hu : u ∈ H) : ∃ v ∈ H, D u v ∧ ∀ z ∈ H, D z v → z = u := by
    obtain ⟨a, ha, e⟩ := full u hu
    have ne : a ≠ u := by intro eq; subst a; exact isQFree_irrefl hq hf u e
    have count := card_erase_add_one hu
    obtain ⟨v, hv, _, stop⟩ := reachable_sink (isQFree_revAdj hf) u (H.erase u)
      (by omega) ⟨a, mem_erase.mpr ⟨ne, ha⟩, e⟩
    have only (z : V) (hz : z ∈ H) (ez : D z v) : z = u := by
      by_contra diff
      exact stop z (mem_erase.mpr ⟨diff, hz⟩) ez
    have vm := (mem_erase.mp hv).2
    obtain ⟨b, hb, eb⟩ := full v vm
    exact ⟨v, vm, (only b hb eb) ▸ eb, only⟩
  choose! f mem edge only using find
  have inj : Set.InjOn f H := by
    intro u hu v hv eq
    exact only v hv u hu (eq ▸ edge u hu)
  have sub : H.image f ⊆ H := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact mem _ hu
  have eq : H.image f = H := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  refine ⟨f, mem, edge, fun u hu v hv e => ?_⟩
  obtain ⟨z, hz, same⟩ := mem_image.mp (show v ∈ H.image f by rwa [eq])
  exact same.symm.trans (congrArg f (only z hz u hu (same.symm ▸ e)).symm)

/-- In a four-vertex layer with two terminal targets, every terminal
entry excludes that vertex and its internal successor from pointing
back. These two excluded pairs partition the four vertices. -/
theorem four_targets (hf : IsQFree D 3) (H Q : Finset V) (size : H.card = 4) (two : Q.card = 2)
    (hit : ∀ u ∈ H, ∃ z ∈ Q, D u z) (back : ∀ z ∈ Q, ∃ u ∈ H, D z u)
    (f : V → V) (fm : ∀ u ∈ H, f u ∈ H) (fe : ∀ u ∈ H, D u (f u)) :
    (∀ u ∈ H, ∀ a ∈ Q, ∀ b ∈ Q, D u a → D u b → a = b) ∧
    (∀ a ∈ Q, ∀ u ∈ H, ∀ v ∈ H, D a u → D a v → u = v) := by
  classical
  let miss := fun a => H.filter (fun u => ¬ D u a)
  have diff (u : V) (hu : u ∈ H) : u ≠ f u := by
    intro h
    have e := fe u hu
    rw [← h] at e
    exact isQFree_irrefl (by omega) hf u e
  have pair (a u : V) (hu : u ∈ H) (e : D a u) : ({u, f u} : Finset V) ⊆ miss a := by
    refine insert_subset (mem_filter.mpr ⟨hu, isQFree_asym (by omega) hf e⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨fm u hu, ?_⟩))
    exact fun h => hf 3 (by omega) le_rfl a ⟨_, e, _, fe u hu, _, h, rfl⟩
  have big (a : V) (ha : a ∈ Q) : 2 ≤ (miss a).card := by
    obtain ⟨u, hu, e⟩ := back a ha
    have h := card_le_card (pair a u hu e)
    rwa [card_insert_of_notMem (by simpa using diff u hu), card_singleton] at h
  have split (a b : V) (ha : a ∈ Q) (hb : b ∈ Q) (ne : a ≠ b) :
      miss a ∪ miss b = H ∧ (miss a).card = 2 := by
    have sub : miss a ∪ miss b ⊆ H := union_subset (filter_subset _ H) (filter_subset _ H)
    have eq : Q = {a, b} := Eq.symm (eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [two, ne]))
    have disj : Disjoint (miss a) (miss b) := by
      apply disjoint_left.mpr
      intro u hu hv
      obtain ⟨v, h, e⟩ := hit u (mem_filter.mp hu).1
      rw [eq, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact (mem_filter.mp hu).2 e
      exact (mem_filter.mp hv).2 e
    have count := card_le_card sub
    have := big a ha
    have := big b hb
    rw [card_union_of_disjoint disj] at count
    exact ⟨eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint disj]; omega), by omega⟩
  constructor
  · intro u hu a ha b hb ea eb
    by_contra ne
    rw [← (split a b ha hb ne).1] at hu
    rcases mem_union.mp hu with h | h
    · exact (mem_filter.mp h).2 ea
    exact (mem_filter.mp h).2 eb
  intro a ha u hu v hv eu ev
  obtain ⟨b, hb, nb⟩ := exists_mem_notMem_of_card_lt_card (s := {a}) (t := Q) (by simp [two])
  have count := (split a b ha hb (fun h => nb (mem_singleton.mpr h.symm))).2
  have eq : miss a = {u, f u} := Eq.symm (eq_of_subset_of_card_le (pair a u hu eu)
    (by simp [count, diff u hu]))
  have inc := pair a v hv ev
  rw [eq] at inc
  have get (y : V) (hy : y ∈ ({v, f v} : Finset V)) : y = u ∨ y = f u := by
    simpa only [mem_insert, mem_singleton] using inc hy
  rcases get v (by simp) with h | h
  · exact h.symm
  subst v
  rcases get _ (mem_insert_of_mem (mem_singleton.mpr rfl)) with h | h
  · have e := fe (f u) hv
    rw [h] at e
    exact (isQFree_asym (by omega) hf (fe u hu) e).elim
  exact (diff _ hv h.symm).elim

end CycleExterior

namespace CycleExterior

/-- In the remaining cutoff-three case the wide row is the only
row of degree above two. It hits a column of degree at least three. -/
theorem WideData.four_shape {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {s x : V} {H Q : Finset V}
    (W : WideData D 3 1 s x H Q) (all : ∀ v, ∃ i ≤ 3, v ∈ cycleLayer D 3 s i)
    (single : (outN D s).card ≤ 1) (pred : ∀ u, D u s → 1 < (outN D u).card)
    (no : ∀ a b, D a s → D b s → ¬ D a b)
    (full : ∀ u ∈ H, ∃ v ∈ H, D v u) :
    (∀ u, u ≠ x → (outN D u).card ≤ 2) ∧
    ∃ u, D x u ∧ 3 ≤ (inN D u).card := by
  classical
  have size : H.card = 4 := W.size
  have final (a : V) : a ∈ Q ↔ D a s := by
    rw [W.second]
    exact last_layer_iff all W.free
  have sx : D s x := by
    obtain ⟨v, e, r⟩ := W.sx
    exact (show v = x from r) ▸ e
  have single' (v : V) (e : D s v) : v = x :=
    card_le_one.mp single _ (mem_outN.mpr e) _ (mem_outN.mpr sx)
  have parts (v : V) : v = s ∨ v = x ∨ v ∈ H ∨ v ∈ Q := by
    obtain ⟨i, hi, lay⟩ := all v
    interval_cases i
    · exact Or.inl (show s = v from (mem_cycleLayer.mp lay).1).symm
    · exact Or.inr (Or.inl (single' v ((first_layer_iff (by omega) W.free all).mp lay)))
    · exact Or.inr (Or.inr (Or.inl (by rw [W.first]; exact lay)))
    exact Or.inr (Or.inr (Or.inr (by rw [W.second]; exact lay)))
  have targets (a : V) (ha : a ∈ Q) (u : V) (e : D a u) (ne : u ≠ s) : u ∈ H := by
    have e' := (final a).mp ha
    rcases parts u with eq | rfl | hu | hu
    · exact (ne eq).elim
    · have sa : s ≠ a := by intro h; subst a; exact isQFree_irrefl (by omega) W.free s e'
      obtain ⟨v, ev, nv⟩ := W.sep s a sa
      exact (nv ((single' v ev).symm ▸ e)).elim
    · exact hu
    exact (no a u e' ((final u).mp hu) e).elim
  have back (a : V) (ha : a ∈ Q) : ∃ u ∈ H, D a u := by
    obtain ⟨u, hu, ne⟩ := exists_mem_notMem_of_card_lt_card (s := {s}) (t := outN D a)
      (by rw [card_singleton]; exact pred a ((final a).mp ha))
    have e := mem_outN.mp hu
    exact ⟨u, targets a ha u e (fun h => ne (mem_singleton.mpr h)), e⟩
  obtain ⟨f, fm, fe, unique⟩ := internal_permutation (by omega) W.free H size full
  obtain ⟨left, right⟩ := four_targets W.free H Q size W.two W.hit back f fm fe
  have cap (a b : V) : ({a, b} : Finset V).card ≤ 2 := by
    have := card_insert_le a ({b} : Finset V)
    simpa using this
  constructor
  · intro u ne
    rcases parts u with rfl | h | hu | hu
    · omega
    · exact (ne h).elim
    · obtain ⟨a, ha, ea⟩ := W.hit u hu
      refine (card_le_card ?_).trans (cap (f u) a)
      intro v hv
      have e := mem_outN.mp hv
      rcases W.targets u hu v e with h | h
      · exact mem_insert.mpr (Or.inl (unique u hu v h e))
      exact mem_insert_of_mem (mem_singleton.mpr (left u hu v h a ha e ea))
    obtain ⟨a, ha, ea⟩ := back u hu
    refine (card_le_card ?_).trans (cap s a)
    intro v hv
    by_cases eq : v = s
    · exact mem_insert.mpr (Or.inl eq)
    have e := mem_outN.mp hv
    exact mem_insert_of_mem (mem_singleton.mpr (right u hu v (targets u hu v e eq) a ha e ea))
  obtain ⟨a, ha⟩ := card_pos.mp (by rw [W.two]; omega : 0 < Q.card)
  obtain ⟨u, hu, au⟩ := back a ha
  obtain ⟨v, hv, vu⟩ := full u hu
  have xu := (W.heads u).mp hu
  have xv : x ≠ v := by
    intro h
    have e := (W.heads v).mp hv
    rw [← h] at e
    exact isQFree_irrefl (by omega) W.free x e
  have ax : a ≠ x := by
    intro h
    have e := (final a).mp ha
    rw [h] at e
    exact isQFree_asym (by omega) W.free sx e
  have av : a ≠ v := by
    intro h
    subst v
    rw [W.first] at hv
    rw [W.second] at ha
    have := layer_unique W.free (by omega) (by omega) hv ha
    omega
  have sub : ({a, x, v} : Finset V) ⊆ inN D u := insert_subset (mem_inN.mpr au)
    (insert_subset (mem_inN.mpr xu) (singleton_subset_iff.mpr (mem_inN.mpr vu)))
  exact ⟨u, xu, by simpa [ax, av, xv] using card_le_card sub⟩

end CycleExterior

/-- A single degree-four row cannot account for all the excess if
it hits a column of degree at least three and there is a singleton. -/
theorem PurePSDCriticalObstruction.no_lone_four {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (hm : m = 2 * q + 2)
    {x s u : Fin m} (edge : P.adj x u)
    (high : let _ := P.decAdj; 3 ≤ (inN P.adj u).card)
    (single : let _ := P.decAdj; (outN P.adj s).card ≤ 1)
    (four : let _ := P.decAdj; (outN P.adj x).card = 4)
    (rest : let _ := P.decAdj; ∀ v, v ≠ x → (outN P.adj v).card ≤ 2) : False := by
  let _ := P.decAdj
  dsimp only at high single four rest
  let L := univ.filter fun i => (outN P.adj i).card ≤ 1
  have count : ∑ v, ((outN P.adj v).card - 2) = 2 := by
    rw [sum_eq_single x, four]
    · intro v _ ne
      exact Nat.sub_eq_zero_of_le (rest v ne)
    · simp
  have lb : 0 < L.card := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, single⟩⟩
  have edge_cost : m + L.card ≤ 2 * q + 1 + ∑ i, ((outN P.adj i).card - 2) :=
    P.edge_excess_bound.1
  let F := fun i j => if i = x then if j = u then 1 else 0 else 0
  have rows (i : Fin m) : ∑ j, F i j = if i = x then 1 else 0 := by
    by_cases h : i = x <;> simp [F, h]
  have cols (j : Fin m) : ∑ i, F i j = if j = u then 1 else 0 := by
    by_cases h : j = u <;> simp [F, h]
  have load : L.card + 2 ≤ ∑ i, ((outN P.adj i).card - 2) := by
    apply P.transport_boundary (by omega) F
    · intro i j h
      by_cases hi : i = x
      · by_cases hj : j = u
        · rwa [hi, hj]
        simp [F, hj] at h
      simp [F, hi] at h
    · dsimp only
      intro i
      rw [rows]
      split
      · subst i; omega
      exact Nat.zero_le _
    · dsimp only
      intro j
      rw [cols]
      split
      · subst j; omega
      exact Nat.zero_le _
    · change L.card ≤ _
      simp_rw [rows]
      simpa using (show L.card ≤ 1 by omega)
  omega

/-- At every cutoff a positive tight chain in a maximal critical
obstruction of order twice the girth produces disjoint shortest cycles.
At cutoff three the only missing source would violate the price bound. -/
theorem PurePSDCriticalObstruction.disjoint_cycles_of_positive_tight {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (hm : m = 2 * q + 2)
    {s x : Fin m} {k : ℕ} (pos : 0 < k) (bound : 2 * k + 1 ≤ q) :
    let _ := P.decAdj
    let L := univ.filter fun i => (outN P.adj i).card ≤ 1
    (inN P.adj s).card = 2 → (∀ a, P.adj a s → a ∉ L) →
      hasWalk (fun a b => b ∈ L ∧ P.adj b a) k x s →
      (outN P.adj x).card = k + 3 →
      (∀ i, k + 1 < i → i ≤ q → (CycleExterior.cycleLayer P.adj q s i).card = 2) →
      (∀ u, ∃ i ≤ q, u ∈ CycleExterior.cycleLayer P.adj q s i) →
      ∃ A B : Fin (q + 1) → Fin m, CycleContacts.Ring P.adj A ∧
        CycleContacts.Ring P.adj B ∧ ∀ i j, A i ≠ B j := by
  classical
  let _ := P.decAdj
  dsimp only
  intro last pred chain deg width all
  by_cases large : 4 ≤ q
  · exact P.disjoint_cycles_of_positive_chain large pos bound last pred chain deg width all
  have hq : q = 3 := by have := P.hq; omega
  subst q
  have hk : k = 1 := by omega
  subst k
  by_cases source : ∃ h ∈ outN P.adj x, ∀ u ∈ outN P.adj x, ¬ P.adj u h
  · exact P.disjoint_cycles_of_sourced_chain pos bound last pred chain deg width all source
  push Not at source
  have W := P.wideData_of_positive_chain pos bound last pred chain deg width all
  let L := univ.filter fun i => (outN P.adj i).card ≤ 1
  have mem (i : Fin m) : i ∈ L ↔ (outN P.adj i).card ≤ 1 := by simp [L]
  have no := (CycleExterior.short_chain P.hfree W.sep L mem pred chain all
    (width 3 (by omega) le_rfl)).2 pos
  obtain ⟨z, ⟨hz, _⟩, w⟩ := chain
  have single := (mem s).mp ((show z = s from w) ▸ hz)
  obtain ⟨rest, u, edge, high⟩ := W.four_shape all single
    (fun a ha => lt_of_not_ge (fun h => pred _ ha ((mem _).mpr h))) no source
  exact (P.no_lone_four hm edge high single deg rest).elim

end

end LeanCH.DirectCapstone
