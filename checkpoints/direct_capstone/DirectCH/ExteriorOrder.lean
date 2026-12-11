import checkpoints.direct_capstone.DirectCH.ExteriorBeyond
import checkpoints.direct_capstone.DirectCH.DoubleBoundary

/-! # Endpoint degrees and the order of a shortest-cycle-covered graph

Two exterior searches either fit on opposite sides of a closed cut or
force growth of the actual distance balls. Counting all initial and
terminal contacts gives a joint bound on the two degrees of a chain.
A lower bound on the other degrees improves the cut estimate by
shortening a walk to a sink.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace CycleExterior

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} {q : ℕ}

omit [DecidableEq V] in
private lemma small_sink (hf : IsQFree D q) (B : Finset V) (hn : B.Nonempty)
    (small : B.card ≤ q) : ∃ z ∈ B, ∀ y ∈ B, ¬ D z y := by
  classical
  let e : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  have free := isQFree_transport e (isQFree_subtype hf (fun a => a ∈ B))
  obtain ⟨i, hi⟩ := exists_sink_of_isQFree (card_pos.mpr hn) small free
  refine ⟨(e.symm i).1, (e.symm i).2, fun y hy => ?_⟩
  have h := hi (e ⟨y, hy⟩)
  rwa [e.symm_apply_apply] at h

/-- If the root already reaches S in one step, a sink of B can be
reached in at most |B| + 1 - |S| steps. Deleting a source preserves
every sink of the remainder and loses at most one initial successor. -/
theorem seeded_sink (hf : IsQFree D q) (root : V) (B S : Finset V)
    (small : B.card ≤ q) (hs : S ⊆ B) (hn : S.Nonempty)
    (hit : ∀ u ∈ S, D root u) :
    ∃ z ∈ B, (∃ d, d + S.card ≤ B.card + 1 ∧ hasWalk D d root z) ∧
      ∀ y ∈ B, ¬ D z y := by
  classical
  induction B using Finset.strongInductionOn generalizing S with
  | _ B ih =>
    by_cases low : S.card ≤ 1
    · obtain ⟨u, hu⟩ := hn
      obtain ⟨z, hz, ⟨d, hd, w⟩, stop⟩ :=
        reachable_sink hf root B small ⟨u, hs hu, hit u hu⟩
      exact ⟨z, hz, ⟨d, by omega, w⟩, stop⟩
    obtain ⟨x, hx, source⟩ := small_sink (isQFree_revAdj hf) B (hn.mono hs) small
    have hb := card_erase_add_one hx
    have lost : S.card ≤ (S.erase x).card + 1 := by
      by_cases h : x ∈ S
      · exact (card_erase_add_one h).ge
      rw [erase_eq_of_notMem h]
      omega
    obtain ⟨z, hz, ⟨d, hd, w⟩, stop⟩ := ih (B.erase x) (erase_ssubset hx) (S.erase x)
      (by omega) (erase_subset_erase x hs) (card_pos.mp (by omega))
      (fun y hy => hit _ (mem_erase.mp hy).2)
    have zm := (mem_erase.mp hz).2
    refine ⟨z, zm, ⟨d, by omega, w⟩, fun y hy edge => ?_⟩
    by_cases e : y = x
    · subst y; exact source z zm edge
    exact stop y (mem_erase.mpr ⟨e, hy⟩) edge

variable [Fintype V] [DecidableRel D]

omit [Fintype V] [DecidableRel D] in
private lemma off_successor (hf : IsQFree D q) {f : ℕ → V}
    (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    {T : Finset V} (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {i : ℕ} (hi : i ≤ q) {z : V} (e : D (f i) z) (ne : z ≠ f (i + 1)) : z ∈ T := by
  by_contra hn
  obtain ⟨j, hj, eq⟩ := cover z hn
  have w : hasWalk D (0 + 1) (f i) (f (j + 1)) := ⟨_, e, eq⟩
  obtain ⟨h1, h2⟩ := exit_bounds hf step wrap hi hj w
  have same : j = i := by omega
  exact ne (same ▸ eq)

omit [Fintype V] [DecidableRel D] [DecidableEq V] in
private lemma off_predecessor (hf : IsQFree D q) {f : ℕ → V}
    (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    {T : Finset V} (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {z : V} (e : D z (f 0)) (ne : z ≠ f q) : z ∈ T := by
  by_contra hn
  obtain ⟨j, hj, eq⟩ := cover z hn
  obtain ⟨i, hi, zi⟩ : ∃ i ≤ q, z = f i := by
    by_cases h : j = q
    · exact ⟨0, Nat.zero_le q, eq.trans (h ▸ wrap)⟩
    exact ⟨j + 1, by omega, eq⟩
  have w : hasWalk D (0 + 1) (f i) (f (q + 1)) := ⟨_, zi ▸ e, wrap.symm⟩
  have := (exit_bounds hf step wrap hi le_rfl w).1
  exact ne (zi.trans (congrArg f (by omega : i = q)))

/-- If every row has at least 2 + e successors, a small closed region
pays an extra e vertices in the doubled count. Apply the shorter sink
walk at the last exit of the region. -/
theorem region_degree_count (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (B : Finset V) (hbt : B ⊆ T) (small : B.card ≤ q)
    (cl : ∀ x ∈ B, ∀ y ∈ T, jump D q f x y → y ∈ B)
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ B) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u)
    {e : ℕ} (floor : ∀ x, e + 2 ≤ (outN D x).card) :
    q + S.card + e ≤ a + 2 * B.card := by
  classical
  obtain ⟨U, sub, size, close, bound, _⟩ :=
    many_seeds hf sep f step wrap T off cover B hbt small cl ha S hs hn hr
  have um := sub.trans hbt
  have ucard := card_le_card sub
  have pos := card_pos.mpr hn
  have un : U.Nonempty := card_pos.mp (by omega)
  have uq : U.card ≤ q := by omega
  obtain ⟨z, hz, sink⟩ := small_sink hf U un uq
  obtain ⟨y, hy⟩ := card_pos.mp (by have := floor z; omega : 0 < (outN D z).card)
  have zy := mem_outN.mp hy
  have ny : y ∉ T := fun h => sink y (close z hz y h (Or.inl zy)) zy
  obtain ⟨j, hj, rfl⟩ := cover y ny
  let J := (range (q + 1)).filter (fun j => ∃ u ∈ U, D u (f (j + 1)))
  have jm : j ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega), z, hz, zy⟩
  obtain ⟨i, hi, top⟩ := exists_max_image J id ⟨_, jm⟩
  obtain ⟨hiq, u, hu, edge⟩ := mem_filter.mp hi
  have iq := Nat.le_of_lt_succ (mem_range.mp hiq)
  have upper := bound u hu i iq edge
  let A := (outN D (f i)).erase (f (i + 1))
  have count : A.card + 1 = (outN D (f i)).card :=
    card_erase_add_one (mem_outN.mpr (step _ (by omega)))
  have high := floor (f i)
  have hit (v : V) (hv : v ∈ A) := mem_outN.mp (mem_erase.mp hv).2
  have atU : A ⊆ U := by
    intro v hv
    have ev := hit v hv
    exact close u hu v (off_successor hf step wrap cover iq ev (mem_erase.mp hv).1)
      (Or.inr ⟨i, iq, edge, ev⟩)
  obtain ⟨v, hv, ⟨d, hd, w⟩, stop⟩ :=
    seeded_sink hf (f i) U A uq atU (card_pos.mp (by omega)) hit
  have diff : v ≠ f i := fun eq => off i iq (eq ▸ um hv)
  obtain ⟨r, vr, ir⟩ := sep v (f i) diff
  have nr : r ∉ T := fun h => stop r (close v hv r h (Or.inl vr)) vr
  obtain ⟨l, hl, rfl⟩ := cover r nr
  have lim : l ≤ i := top l (mem_filter.mpr ⟨mem_range.mpr (by omega), v, hv, vr⟩)
  have ne : l ≠ i := by intro eq; rw [eq] at ir; exact ir (step _ (by omega))
  have path := hasWalk_append w (show hasWalk D 1 _ _ from ⟨_, vr, rfl⟩)
  have := (exit_bounds hf step wrap iq hl path).2
  omega

/-- The minimum degree can be used up to the amount allowed by a
large region. The alternative involving the opposite seeds rules out
a large region altogether. Setting e to zero imposes no condition. -/
def DegreeAllowance (D : V → V → Prop) [DecidableRel D]
    (q n d c e : ℕ) : Prop :=
  e = 0 ∨ ((∀ u, e + 2 ≤ (outN D u).card) ∧
    (d + e ≤ q + 3 ∨ n ≤ 2 * q + c))

private lemma region_allowance (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (B : Finset V) (hbt : B ⊆ T)
    (cl : ∀ x ∈ B, ∀ y ∈ T, jump D q f x y → y ∈ B)
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ B) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u)
    {d c e : ℕ} (ds : d ≤ S.card + 1) (other : B.card + c ≤ T.card + 1)
    (allow : DegreeAllowance D q (q + 1 + T.card) d c e) :
    q + d + e ≤ a + 2 * B.card + 1 := by
  rcases allow with rfl | ⟨floor, cap⟩
  · have := region_count hf sep f step wrap T off cover B hbt cl ha S hs hn hr
    omega
  by_cases small : B.card ≤ q
  · have := region_degree_count hf sep f step wrap T off cover B hbt small cl ha S hs hn hr floor
    omega
  omega

/-- Strengthened partition count, with separate minimum-degree
contributions from the forward and reverse searches. -/
private lemma partition_count (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (B : Finset V) (hbt : B ⊆ T)
    (cl : ∀ x ∈ B, ∀ y ∈ T, jump D q f x y → y ∈ B)
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ B) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u)
    (R : Finset V) (hrs : R ⊆ T \ B) (hrn : R.Nonempty) (hrr : ∀ u ∈ R, D u (f 0))
    {d c e l : ℕ} (ds : d ≤ S.card + 1) (cr : c ≤ R.card + 1)
    (forward : DegreeAllowance D q (q + 1 + T.card) d c e)
    (backward : DegreeAllowance (revAdj D) q (q + 1 + T.card) c d l) :
    2 * q + d + c + e + l ≤ a + 2 * T.card + 2 := by
  classical
  let g := fun i => f (q + 1 - i)
  have gs (i : ℕ) (hi : i < q + 1) : revAdj D (g i) (g (i + 1)) := by
    change D (f (q + 1 - (i + 1))) (f (q + 1 - i))
    rw [show q + 1 - (i + 1) = q - i by omega, show q + 1 - i = q - i + 1 by omega]
    exact step _ (by omega)
  have g0 : g 0 = f 0 := wrap
  have gw : g (q + 1) = g 0 := by simp [g, wrap]
  have goff (i : ℕ) (hi : i ≤ q) : g i ∉ T := by
    by_cases e : i = 0
    · rw [e, g0]; exact off 0 (by omega)
    exact off _ (by omega)
  have gcover (x : V) (hx : x ∉ T) : ∃ j ≤ q, x = g (j + 1) := by
    obtain ⟨j, hj, rfl⟩ := cover x hx
    by_cases e : j = q
    · exact ⟨q, le_rfl, by rw [e, wrap, gw, g0]⟩
    exact ⟨q - (j + 1), by omega, congrArg f (by omega : j + 1 = q + 1 - (q - (j + 1) + 1))⟩
  have rev_cl (x : V) (hx : x ∈ T \ B) (y : V) (hy : y ∈ T)
      (e : jump (revAdj D) q g x y) : y ∈ T \ B := by
    refine mem_sdiff.mpr ⟨hy, fun h => (mem_sdiff.mp hx).2 (cl y h x (mem_sdiff.mp hx).1 ?_)⟩
    rcases e with e | ⟨j, hj, hxj, hjy⟩
    · exact Or.inl e
    right
    refine ⟨q - j, by omega, ?_, ?_⟩
    · rw [show q - j + 1 = q + 1 - j by omega]
      exact hjy
    · rw [show q - j = q + 1 - (j + 1) by omega]
      exact hxj
  have total := card_sdiff_add_card_eq_card hbt
  have := card_le_card hs
  have := card_le_card hrs
  have left := region_allowance hf sep f step wrap T off cover B hbt cl ha S hs hn hr
    ds (by omega) forward
  have right := region_allowance (isQFree_revAdj hf) rev g gs gw T goff gcover (T \ B)
    sdiff_subset rev_cl (Nat.zero_le q) R hrs hrn (by rw [g0]; exact hrr) cr (by omega) backward
  omega

/-- If there is insufficient room for two disjoint regions, keep all
terminal predecessors outside the forward ball up to radius q - 1. -/
theorem growth_budget (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {a : ℕ} (S : Finset V) (hs : S ⊆ T) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u)
    (R : Finset V) (hrs : R ⊆ T) (hrn : R.Nonempty) (hrr : ∀ u ∈ R, D u (f 0))
    {d c e l : ℕ} (ds : d ≤ S.card + 1) (cr : c ≤ R.card + 1)
    (forward : DegreeAllowance D q (q + 1 + T.card) d c e)
    (backward : DegreeAllowance (revAdj D) q (q + 1 + T.card) c d l)
    (tight : a + 2 * T.card + 2 < 2 * q + d + c + e + l)
    {i : ℕ} (lo : a + 1 ≤ i) (hi : i < q) :
    q + (exteriorBall D (f 0) T i).card + R.card ≤ i + T.card + 1 := by
  let B := exteriorBall D (f 0) T
  have sub (j : ℕ) : B j ⊆ T := fun _ h => (mem_exteriorBall.mp h).1
  have exclude (j : ℕ) (hj : j < q) : R ⊆ T \ B j := by
    intro u hu
    refine mem_sdiff.mpr ⟨hrs hu, fun h => ?_⟩
    obtain ⟨_, n, nd, w⟩ := mem_exteriorBall.mp h
    exact hf _ (by omega) (by omega) _ (hasWalk_append w
      (show hasWalk D 1 _ _ from ⟨_, hrr u hu, rfl⟩))
  have path : hasWalk D a (f 0) (f a) := by
    simpa using segment step (Nat.zero_le a) (by omega)
  have grow (j : ℕ) (ij : i ≤ j) (hj : j < q) : (B i).card + j ≤ (B j).card + i := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      have sj : S ⊆ B j := by
        intro z hz
        exact mem_exteriorBall.mpr ⟨hs hz, a + 1, by omega, hasWalk_append path
          (show hasWalk D 1 _ _ from ⟨_, hr z hz, rfl⟩)⟩
      have strict : B j ⊂ B (j + 1) := by
        refine ⟨exteriorBall_mono (by omega), fun le => tight.not_ge ?_⟩
        exact partition_count hf sep rev f step wrap T off cover (B j) (sub j)
          (fun _ hu _ hv edge => le (jump_distance hf f step wrap hu hv edge))
          (by omega) S sj hn hr R (exclude j (by omega)) hrn hrr ds cr forward backward
      have := card_lt_card strict
      have := ih (by omega)
      omega
  have := grow (q - 1) (by omega) (by omega)
  have := card_sdiff_add_card_eq_card (sub (q - 1))
  have := card_le_card (exclude (q - 1) (by omega))
  change q + (B i).card + _ ≤ _
  omega

/-- A sink among the first successors has an entire row of second
successors. Apart from the two cycle vertices, all these vertices
contribute to the exterior ball of radius two. -/
theorem second_ball_lower (hf : IsQFree D q) (hq : 2 ≤ q)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (small : (outN D (f 0)).card ≤ q) {r : ℕ} (floor : ∀ v, r ≤ (outN D v).card) :
    (outN D (f 0)).card + r ≤ (exteriorBall D (f 0) T 2).card + 2 := by
  let H := outN D (f 0)
  let S := H.erase (f 1)
  have h1 : f 1 ∈ H := mem_outN.mpr (step 0 (by omega))
  have sn : S.card + 1 = H.card := card_erase_add_one h1
  obtain ⟨u, hu, stop⟩ := small_sink hf H ⟨_, h1⟩ small
  let A := (outN D u).erase (f 2)
  have an : r ≤ A.card + 1 := by
    have := floor u
    by_cases h : f 2 ∈ outN D u
    · exact this.trans (card_erase_add_one h).ge
    unfold A
    rw [erase_eq_of_notMem h]
    omega
  have sub : S ∪ A ⊆ exteriorBall D (f 0) T 2 := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨ne, he⟩ := mem_erase.mp h
      have e := mem_outN.mp he
      exact mem_exteriorBall.mpr ⟨off_successor hf step wrap cover (Nat.zero_le q) e ne,
        1, by omega, v, e, rfl⟩
    obtain ⟨ne, ev⟩ := mem_erase.mp h
    have e := mem_outN.mp ev
    have w : hasWalk D 2 (f 0) v := ⟨u, mem_outN.mp hu, v, e, rfl⟩
    refine mem_exteriorBall.mpr ⟨?_, 2, le_rfl, w⟩
    by_contra nt
    obtain ⟨j, hj, rfl⟩ := cover v nt
    have := (exit_bounds hf step wrap (Nat.zero_le q) hj w).1
    by_cases eq : j = 0
    · subst j; exact stop _ h1 e
    exact ne (congrArg f (by omega))
  have disj : Disjoint S A := disjoint_left.mpr fun v hs ha =>
    stop v (mem_erase.mp hs).2 (mem_outN.mp (mem_erase.mp ha).2)
  have total := card_le_card sub
  rw [card_union_of_disjoint disj] at total
  change H.card + _ ≤ _
  omega

/-- The general endpoint alternatives. The parameters d and c are
lower bounds at the two endpoints. In the growth alternative we retain
the full degrees, including the additional count from the second ball
when both endpoints coincide. -/
theorem endpoint_budget (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    {a d c e l : ℕ} (ha : a + 2 ≤ q)
    (hd : 2 ≤ d) (hc : 2 ≤ c) (out : d ≤ (outN D (f a)).card) (inc : c ≤ (inN D (f 0)).card)
    (forward : DegreeAllowance D q (Fintype.card V) d c e)
    (backward : DegreeAllowance (revAdj D) q (Fintype.card V) c d l) :
    4 * q + d + c + e + l ≤ a + 2 * Fintype.card V ∨
      (2 * q + (outN D (f a)).card + (inN D (f 0)).card ≤ a + Fintype.card V + 3 ∧
      (a = 0 → 3 ≤ q → (outN D (f 0)).card ≤ q →
        ∀ r, (∀ v, r ≤ (outN D v).card) →
          2 * q + (outN D (f 0)).card + (inN D (f 0)).card + r ≤ Fintype.card V + 5)) := by
  classical
  obtain ⟨T, total, off, cover⟩ := cycle_data hf f step wrap
  let S := (outN D (f a)).erase (f (a + 1))
  let R := (inN D (f 0)).erase (f q)
  have sn : S.card + 1 = (outN D (f a)).card :=
    card_erase_add_one (mem_outN.mpr (step _ (by omega)))
  have rn : R.card + 1 = (inN D (f 0)).card :=
    card_erase_add_one (mem_inN.mpr (by rw [← wrap]; exact step _ (by omega)))
  have hit (u : V) (hu : u ∈ S) : D (f a) u := mem_outN.mp (mem_erase.mp hu).2
  have back (u : V) (hu : u ∈ R) : D u (f 0) := mem_inN.mp (mem_erase.mp hu).2
  have hs : S ⊆ T := fun u hu => off_successor hf step wrap cover (by omega)
    (hit u hu) (mem_erase.mp hu).1
  have hr : R ⊆ T := fun u hu => off_predecessor hf step wrap cover
    (back u hu) (mem_erase.mp hu).1
  by_cases free : 4 * q + d + c + e + l ≤ a + 2 * Fintype.card V
  · exact Or.inl free
  rw [← total] at forward backward
  have growth := @growth_budget V _ D q _ _ hf sep rev f step wrap T off cover a S hs
    (card_pos.mp (by omega)) hit R hr (card_pos.mp (by omega)) back d c e l
    (by omega) (by omega) forward backward (by omega)
  right
  constructor
  · have h := growth (i := a + 1) le_rfl ha
    have path : hasWalk D a (f 0) (f a) := by
      simpa using segment step (Nat.zero_le a) (by omega)
    have sub : S ⊆ exteriorBall D (f 0) T (a + 1) := by
      intro z hz
      exact mem_exteriorBall.mpr ⟨hs hz, a + 1, le_rfl, hasWalk_append path
        (show hasWalk D 1 _ _ from ⟨_, hit z hz, rfl⟩)⟩
    have := card_le_card sub
    omega
  rintro rfl hq small r floor
  have h := growth (i := 2) (by omega) hq
  have := second_ball_lower hf (by omega) f step wrap T cover small floor
  omega

omit [DecidableEq V] in
/-- Index an arbitrary singleton chain on a shortest cycle. The
initial vertex has at least two predecessors. Consequently a
predecessor has a second successor, and the chain cannot run past
that predecessor. Only the return through the chosen arc is needed. -/
theorem chain_on_cycle
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (ret : ∀ u v, D u v → hasWalk D q v u)
    {s x : V} {k : ℕ} (inc : 2 ≤ (inN D s).card)
    (chain : hasWalk (fun u v => (outN D v).card ≤ 1 ∧ D v u) k x s) :
    k ≤ q ∧ ∃ f : ℕ → V, f 0 = s ∧ f k = x ∧ f (q + 1) = f 0 ∧
      ∀ i < q + 1, D (f i) (f (i + 1)) := by
  classical
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp inc
  have e := mem_inN.mp ha
  obtain ⟨z, az, bz⟩ := sep a b ne
  have nz : z ≠ s := fun eq => bz (eq.symm ▸ mem_inN.mp hb)
  obtain ⟨p, pq, p0, wrap, step⟩ := index_return e (ret _ _ e)
  let L := univ.filter fun i => (outN D i).card ≤ 1
  have mem (v : V) : v ∈ L ↔ (outN D v).card ≤ 1 := by simp [L]
  have w : hasWalk (fun u v => v ∈ L ∧ D v u) k x s :=
    hasWalk_mono (fun _ _ h => ⟨(mem _).mpr h.1, h.2⟩) chain
  have path : hasWalk D q s a := ret a s e
  have branch : a ∉ L := by
    intro h
    exact nz (card_le_one.mp ((mem _).mp h) _ (mem_outN.mpr az) _ (mem_outN.mpr e))
  have low := after_chain sep L mem branch az nz w
    (hasWalk_append path (show hasWalk D 1 _ _ from ⟨_, az, rfl⟩))
  have sk : hasWalk D k s (p k) := by
    have h := segment step (Nat.zero_le k) (by omega)
    rwa [Nat.sub_zero, p0] at h
  have row (u : V) (hu : u ∈ L) (v y : V) (uv : D u v) (uy : D u y) : v = y :=
    card_le_one.mp ((mem u).mp hu) _ (mem_outN.mpr uv) _ (mem_outN.mpr uy)
  exact ⟨by omega, p, p0, (follow_chain L row w sk).symm, wrap, step⟩

/-- Joint degree bound for arbitrary singleton chains. The two
estimates in the last disjunction correspond to a closed partition
and to strict growth of the exterior distance balls. -/
theorem chain_degree_tradeoff (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (ret : ∀ u v, D u v → hasWalk D q v u)
    {s x : V} {k : ℕ} (inc : 2 ≤ (inN D s).card) (out : 2 ≤ (outN D x).card)
    (chain : hasWalk (fun u v => (outN D v).card ≤ 1 ∧ D v u) k x s) :
    let d := (outN D x).card + (inN D s).card
    k ≤ q ∧ q + (outN D x).card ≤ Fintype.card V ∧ q + (inN D s).card ≤ Fintype.card V ∧
    (k + 2 ≤ q → 4 * q + d ≤ k + 2 * Fintype.card V ∨ 2 * q + d ≤ k + Fintype.card V + 3) := by
  obtain ⟨hk, f, f0, fk, wrap, step⟩ := chain_on_cycle sep ret inc chain
  obtain ⟨T, size, _, cover⟩ := cycle_data hf f step wrap
  let S := (outN D (f k)).erase (f (k + 1))
  let R := (inN D (f 0)).erase (f q)
  have sn : S.card + 1 = (outN D (f k)).card :=
    card_erase_add_one (mem_outN.mpr (step _ (by omega)))
  have rn : R.card + 1 = (inN D (f 0)).card :=
    card_erase_add_one (mem_inN.mpr (by rw [← wrap]; exact step _ (by omega)))
  have hs : S ⊆ T := fun _ h => off_successor hf step wrap cover hk
    (mem_outN.mp (mem_erase.mp h).2) (mem_erase.mp h).1
  have hr : R ⊆ T := fun _ h => off_predecessor hf step wrap cover
    (mem_inN.mp (mem_erase.mp h).2) (mem_erase.mp h).1
  have := card_le_card hs
  have := card_le_card hr
  rw [fk] at sn
  rw [f0] at rn
  refine ⟨hk, by omega, by omega, fun low => ?_⟩
  have alt := endpoint_budget hf sep rev f step wrap low out inc (by rw [fk]) (by rw [f0])
    (e := 0) (l := 0) (Or.inl rfl) (Or.inl rfl)
  rw [fk, f0] at alt
  rcases alt with h | ⟨h, _⟩ <;> omega

/-- At order 2q + 1 + t a degree at one end is constrained by
the degree at the opposite end. This includes all t ≥ 0. -/
theorem chain_order (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (ret : ∀ u v, D u v → hasWalk D q v u)
    {t : ℕ} (hm : Fintype.card V = 2 * q + 1 + t)
    {s x : V} {k : ℕ} (inc : 2 ≤ (inN D s).card) (out : 2 ≤ (outN D x).card)
    (chain : hasWalk (fun u v => (outN D v).card ≤ 1 ∧ D v u) k x s) :
    let d := (outN D x).card
    let c := (inN D s).card
    (k + 2 ≤ q → d + c ≤ k + max (2 * t + 2) (t + 4)) ∧
      d ≤ k + 2 + max t (2 * t - c) ∧ c ≤ k + 2 + max t (2 * t - d) := by
  obtain ⟨_, upper, upper', alt⟩ := chain_degree_tradeoff hf sep rev ret inc out chain
  dsimp only at alt ⊢
  by_cases low : k + 2 ≤ q
  · rcases alt low with h | h <;> omega
  omega

/-- At a common endpoint, lower bounds on the degrees force a
uniform order estimate in both alternatives. The incoming lower bound
at the chosen vertex can exceed the global incoming lower bound. -/
theorem cycle_degree_order (hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    {r c s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s) (sc : s ≤ c) (rq : r ≤ q)
    (out : ∀ v, r ≤ (outN D v).card) (inc : ∀ v, s ≤ (inN D v).card)
    (high : c ≤ (inN D (f 0)).card)
    {e l : ℕ} (er : e + 2 ≤ r) (ls : l + 2 ≤ s)
    (eq : r + e ≤ q + 3) (lq : c + l ≤ q + 3) :
    4 * q + r + c + e + l ≤ 2 * Fintype.card V := by
  have forward : DegreeAllowance D q (Fintype.card V) r c e :=
    Or.inr ⟨fun v => er.trans (out v), Or.inl eq⟩
  have backward : DegreeAllowance (revAdj D) q (Fintype.card V) c r l :=
    Or.inr ⟨fun v => ls.trans (inc v), Or.inl lq⟩
  rcases endpoint_budget hf sep rev f step wrap (by omega : 0 + 2 ≤ q)
    (by omega) (by omega) (out (f 0)) high forward backward with h | ⟨h, h2⟩
  · omega
  have := out (f 0)
  by_cases small : (outN D (f 0)).card ≤ q
  · have := h2 rfl hq small r out
    omega
  omega

omit [DecidableEq V] in
private lemma shortest [Nonempty V] (hf : IsQFree D q)
    (out : ∀ v, 0 < (outN D v).card) :
    ∃ g, q ≤ g ∧ IsQFree D g ∧ ∃ f : ℕ → V, f (g + 1) = f 0 ∧
      ∀ i < g + 1, D (f i) (f (i + 1)) := by
  classical
  have any : ∃ n, ∃ x, hasWalk D (n + 1) x x := by
    by_contra none
    have free : IsQFree D (Fintype.card V) := by
      intro n hn _ x h
      cases n with
      | zero => omega
      | succ n => exact none ⟨n, x, h⟩
    obtain ⟨v, _, stop⟩ := small_sink free univ univ_nonempty (by simp)
    obtain ⟨w, hw⟩ := card_pos.mp (out v)
    exact stop w (mem_univ _) (mem_outN.mp hw)
  let g := Nat.find any
  obtain ⟨x, path⟩ := Nat.find_spec any
  have low : q ≤ g := by
    by_contra! lt
    exact hf (g + 1) (by omega) lt _ path
  have free : IsQFree D g := by
    intro n hn hg u h
    cases n with
    | zero => omega
    | succ n => exact Nat.find_min any (show n < g from hg) ⟨u, h⟩
  obtain ⟨f, h0, he, st⟩ := sequence_of_walk path
  exact ⟨g, low, free, f, he.trans h0.symm, st⟩

/-- No maximality or return assumption is required. A shortest cycle
in the given support suffices. With minimum semidegree r this gives
order at least 2q + 2r - 2 for 3 ≤ r ≤ q and 2r ≤ q + 5. -/
theorem antichain_order [Nonempty V] (hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s) (rq : r ≤ q)
    (rsmall : 2 * r ≤ q + 5) (ssmall : 2 * s ≤ q + 5)
    (out : ∀ v, r ≤ (outN D v).card) (inc : ∀ v, s ≤ (inN D v).card) :
    2 * q + r + s ≤ Fintype.card V + 2 := by
  obtain ⟨g, low, free, f, wrap, step⟩ := shortest hf (fun v => by have := out v; omega)
  have := cycle_degree_order (hq.trans low) free sep rev f step wrap hr hs le_rfl
    (rq.trans low) out inc (inc (f 0)) (e := r - 2) (l := s - 2)
    (by omega) (by omega) (by omega) (by omega)
  omega

omit [DecidableEq V] in
private lemma high_root [Nonempty V] {r : ℕ} (hr : 1 ≤ r)
    (out : ∀ v, r ≤ (outN D v).card)
    (ret : ∀ u v, D u v → hasWalk D q v u) :
    ∃ f : ℕ → V, f (q + 1) = f 0 ∧
      (∀ i < q + 1, D (f i) (f (i + 1))) ∧ r ≤ (inN D (f 0)).card := by
  have high : ∃ v, r ≤ (inN D v).card := by
    by_contra! small
    have total : ∑ v, (inN D v).card = ∑ v, (outN D v).card := by
      simp only [inN, outN, card_filter]
      exact sum_comm
    exact total.not_lt (sum_lt_sum_of_nonempty univ_nonempty
      (fun v _ => (small v).trans_le (out v)))
  obtain ⟨v, hv⟩ := high
  obtain ⟨u, hu⟩ := card_pos.mp (hr.trans hv)
  have e := mem_inN.mp hu
  obtain ⟨f, _, f0, wrap, step⟩ := index_return e (ret _ _ e)
  exact ⟨f, wrap, step, by rwa [f0]⟩

/-- If every arc admits a shortest return, start at a vertex whose
indegree is at least the minimum outdegree. This improves the order
estimate for unequal minimum degrees. -/
theorem covered_degree_order [Nonempty V] (hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (ret : ∀ u v, D u v → hasWalk D q v u)
    {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s) (sr : s ≤ r)
    (rq : r ≤ q) (rsmall : 2 * r ≤ q + 5)
    (out : ∀ v, r ≤ (outN D v).card) (inc : ∀ v, s ≤ (inN D v).card) :
    4 * q + 3 * r + s ≤ 2 * Fintype.card V + 4 := by
  obtain ⟨f, wrap, step, high⟩ := high_root (by omega : 1 ≤ r) out ret
  have := cycle_degree_order hq hf sep rev f step wrap hr hs sr rq out inc high
    (e := r - 2) (l := s - 2) (by omega) (by omega) (by omega) (by omega)
  omega

/-- With arbitrary minimum outdegree r ≥ 3, even if it exceeds q,
a shortest-cycle-covered support with both antichains has at least
2q + r + 1 vertices. -/
theorem covered_minimum_order [Nonempty V] (hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (ret : ∀ u v, D u v → hasWalk D q v u)
    {r : ℕ} (hr : 3 ≤ r) (out : ∀ v, r ≤ (outN D v).card) :
    2 * q + r + 1 ≤ Fintype.card V := by
  by_contra! small
  obtain ⟨f, wrap, step, high⟩ := high_root (by omega : 1 ≤ r) out ret
  have forward : DegreeAllowance D q (Fintype.card V) r r 1 :=
    Or.inr ⟨fun v => by have := out v; omega, Or.inr (by omega)⟩
  have lower := out (f 0)
  rcases endpoint_budget hf sep rev f step wrap (by omega : 0 + 2 ≤ q) (by omega)
    (by omega) lower high forward (l := 0) (Or.inl rfl) with h | ⟨h, h2⟩
  · omega
  have := h2 rfl hq (by omega) r out
  omega

end CycleExterior
namespace PurePSDCriticalObstruction
variable {q m : ℕ} (P : PurePSDCriticalObstruction q m)

private lemma exterior_facts :
    (∀ x y, x ≠ y → ∃ z, P.adj x z ∧ ¬ P.adj y z) ∧
    (∀ x y, x ≠ y → ∃ z, P.adj z x ∧ ¬ P.adj z y) ∧
    (∀ x y, P.adj x y → hasWalk P.adj q y x) := by
  let _ := P.decAdj
  refine ⟨?_, ?_, ?_⟩
  · intro x y ne
    by_contra! h
    exact P.not_outN_subset ne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  · intro x y ne
    by_contra! h
    exact P.not_inN_subset ne (fun _ hz => mem_inN.mpr (h _ (mem_inN.mp hz)))
  intro x y e
  obtain ⟨u, hux, _, hyu, _⟩ := P.exists_chordless_q_add_one_cycle_of_arc e
  have hq := P.hq
  have path := hasWalk_append hyu (show hasWalk P.adj 1 u x from ⟨_, hux, rfl⟩)
  rwa [show q - 1 + 1 = q by omega] at path

/-- Every singleton chain of a maximal critical obstruction satisfies
the joint bound and both endpoint estimates. -/
theorem chain_order {t : ℕ} (hm : m = 2 * q + 1 + t) {s x : Fin m} {k : ℕ} :
    let _ := P.decAdj
    let d := (outN P.adj x).card
    let c := (inN P.adj s).card
    2 ≤ c → 2 ≤ d →
    hasWalk (fun u v => (outN P.adj v).card ≤ 1 ∧ P.adj v u) k x s →
    (k + 2 ≤ q → d + c ≤ k + max (2 * t + 2) (t + 4)) ∧
      d ≤ k + 2 + max t (2 * t - c) ∧ c ≤ k + 2 + max t (2 * t - d) := by
  let _ := P.decAdj
  dsimp only
  intro inc out chain
  obtain ⟨sep, rev, ret⟩ := P.exterior_facts
  exact CycleExterior.chain_order P.hfree sep rev ret (by simpa using hm) inc out chain

/-- Minimum outdegree r forces at least 2q + r + 1 vertices at every
cutoff when r ≥ 3. The same bound applies in reverse. -/
theorem order_of_minimum {r : ℕ} (hr : 3 ≤ r)
    (out : let _ := P.decAdj; ∀ v, r ≤ (outN P.adj v).card) :
    2 * q + r + 1 ≤ m := by
  let _ := P.decAdj
  have := P.hm
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨sep, rev, ret⟩ := P.exterior_facts
  simpa using CycleExterior.covered_minimum_order P.hq P.hfree sep rev ret hr out

/-- Joint minimum-degree estimate for maximal critical obstructions
through the range in which both degree contributions fit in the cut. -/
theorem order_of_minima {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s) (sr : s ≤ r)
    (rq : r ≤ q) (small : 2 * r ≤ q + 5)
    (out : let _ := P.decAdj; ∀ v, r ≤ (outN P.adj v).card)
    (inc : let _ := P.decAdj; ∀ v, s ≤ (inN P.adj v).card) :
    4 * q + 3 * r + s ≤ 2 * m + 4 := by
  let _ := P.decAdj
  have := P.hm
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨sep, rev, ret⟩ := P.exterior_facts
  simpa using CycleExterior.covered_degree_order P.hq P.hfree sep rev ret hr hs sr rq small out inc

end PurePSDCriticalObstruction

variable {q m : ℕ}

/-- At a first failing order, the obstruction obtained by completing
the support retains every lower bound on either degree. -/
theorem frac_of_minimum_order (hq : 3 ≤ q) (hm : q < m)
    (prev : ∀ k, 2 ≤ k → k < m → MSubFracCopos q k)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (hf : IsQFree D q)
    {r : ℕ} (hr : 3 ≤ r) (bound : m ≤ 2 * q + r)
    (degree : (∀ v, r ≤ (outN D v).card) ∨ (∀ v, r ≤ (inN D v).card)) :
    ∀ A ∈ matBox D, ∀ w ∈ simplex m, 0 ≤ mSubMatForm A q w := by
  intro A box w hw
  by_contra! neg
  obtain ⟨P, sub⟩ := maximal_core_extending hq hm prev hf box hw neg
  let _ := P.decAdj
  let _ := P.rev.decAdj
  rcases degree with out | inc
  · have large := P.order_of_minimum hr (fun v => (out v).trans (card_le_card
      (show outN D v ⊆ outN P.adj v from fun _ h =>
        mem_outN.mpr (sub _ _ (mem_outN.mp h)))))
    omega
  have large := P.rev.order_of_minimum hr (fun v => (inc v).trans (card_le_card
    (show inN D v ⊆ outN P.rev.adj v from fun _ h => mem_outN.mpr (sub _ _ (mem_inN.mp h)))))
  omega

/-- The full fractional inequality at order 2q + 3 on every q-free
support of minimum outdegree or minimum indegree at least three. -/
theorem frac_min_three_at_twice_add_three (hq : 3 ≤ q) (hm : m = 2 * q + 3)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (hf : IsQFree D q)
    (degree : (∀ v, 3 ≤ (outN D v).card) ∨ (∀ v, 3 ≤ (inN D v).card)) :
    ∀ A ∈ matBox D, ∀ w ∈ simplex m, 0 ≤ mSubMatForm A q w :=
  frac_of_minimum_order hq (by omega)
    (fun k hk hkm => mSubFracCopos_le_twice_add_two hq hk (by omega)) hf
    le_rfl hm.le degree

/-- For the uniform probability distribution, a minimum degree with
qr ≥ m makes every clipped residual zero, contradicting nonnegativity
of the fractional form. -/
theorem low_row_of_box (hq : 0 < q) (hm : 2 ≤ m)
    {D : Fin m → Fin m → Prop} [DecidableRel D]
    (good : ∀ A ∈ matBox D, ∀ w ∈ simplex m, 0 ≤ mSubMatForm A q w)
    {r : ℕ} (bound : m ≤ q * r) : ∃ v, (outN D v).card < r := by
  by_contra! out
  let w := fun _ : Fin m => (m : ℝ)⁻¹
  have pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hw (i : Fin m) : 0 ≤ w i := (inv_pos.mpr pos).le
  have total : ∑ i, w i = 1 := by simp [w, pos.ne']
  obtain ⟨A, box, eq⟩ := normUsqShiftPos_eq_matBox_attained q (by exact_mod_cast hq)
    D w hw 1 zero_le_one
  have h := good A box w ⟨hw, total⟩
  rw [← mSubMatFormR_eq_mSubMatForm] at h
  have cap : 0 ≤ normUsqShiftPos q D w 1 := by
    rw [← eq]
    exact h.trans (mSubMatFormR_le_normUsqShiftMat (by simp; omega) _ _ _ _)
  have zero (i : Fin m) : max (1 - (q : ℝ) * ∑ j ∈ outN D i, w j) 0 = 0 := by
    apply max_eq_right
    apply sub_nonpos.mpr
    unfold w
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    calc
      (1 : ℝ) = (m : ℝ) * (m : ℝ)⁻¹ := (mul_inv_cancel₀ pos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast bound.trans (Nat.mul_le_mul_left q (out i))) (inv_pos.mpr pos).le
  have sq : 0 < ∑ i, (w i) ^ 2 := sum_pos (fun _ _ => sq_pos_of_pos (inv_pos.mpr pos))
    (card_pos.mp (by simp; omega))
  unfold normUsqShiftPos at cap
  simp_rw [zero, total] at cap
  norm_num at cap
  linarith

/-- Both directions have a vertex of degree at most two at order
2q + 3. No assumptions on completed supports or antichains remain. -/
theorem low_degrees_at_twice_add_three (hq : 3 ≤ q) (hm : m = 2 * q + 3)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (hf : IsQFree D q) :
    (∃ v, (outN D v).card ≤ 2) ∧ (∃ v, (inN D v).card ≤ 2) := by
  have low {E : Fin m → Fin m → Prop} [DecidableRel E] (free : IsQFree E q) :
      ∃ v, (outN E v).card ≤ 2 := by
    by_contra! out
    have good := frac_min_three_at_twice_add_three hq hm free (Or.inl out)
    obtain ⟨v, hv⟩ := low_row_of_box (by omega : 0 < q) (by omega) good
      (by omega : m ≤ q * 3)
    have := out v
    omega
  exact ⟨low hf, low (isQFree_revAdj hf)⟩

end

end LeanCH.DirectCapstone
