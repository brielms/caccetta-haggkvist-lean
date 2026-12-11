import checkpoints.direct_capstone.DirectCH.PairedCuts

/-! # Counting vertices off a shortest directed cycle

If the outgoing neighborhoods are an antichain and a cycle of length
q + 1 has a branch, more than q / 2 vertices lie off that cycle. With
the reverse antichain too, the forward and reverse exterior regions
force a gap between consecutive branches. Counting singleton rows then
gives paired certificates through order 2q.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset
noncomputable section
namespace CycleExterior

variable {V : Type*} {D : V → V → Prop} {q : ℕ}

/-- Encode a walk by a sequence with the specified endpoints. -/
lemma sequence_of_walk {x y : V} {k : ℕ} (h : hasWalk D k x y) :
    ∃ f : ℕ → V, f 0 = x ∧ f k = y ∧ ∀ i < k, D (f i) (f (i + 1)) := by
  induction k generalizing x with
  | zero => exact ⟨fun _ => x, rfl, h, by omega⟩
  | succ k ih =>
    obtain ⟨z, hxz, hzy⟩ := h
    obtain ⟨f, hf, he, hs⟩ := ih hzy
    refine ⟨fun i => Nat.casesOn i x f, rfl, he, ?_⟩
    rintro (_ | i) hi
    · change D x (f 0)
      rwa [hf]
    · exact hs i (by omega)

lemma segment {f : ℕ → V} (step : ∀ i < q + 1, D (f i) (f (i + 1))) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ q + 1) : hasWalk D (j - i) (f i) (f j) := by
  induction j, hij using Nat.le_induction with
  | base => rw [Nat.sub_self]; rfl
  | succ j hij ih =>
    rw [show j + 1 - i = (j - i) + 1 by omega]
    exact hasWalk_append (ih (by omega)) (show hasWalk D 1 (f j) (f (j + 1)) from
      ⟨f (j + 1), step j (by omega), rfl⟩)

lemma exit_bounds {f : ℕ → V} (hf : IsQFree D q)
    (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    {i j n : ℕ} (hi : i ≤ q) (hj : j ≤ q)
    (h : hasWalk D (n + 1) (f i) (f (j + 1))) :
    j ≤ i + n ∧ (i + n ≤ q → i ≤ j) := by
  constructor
  · by_contra! lt
    have hback := segment step (i := j + 1) (j := q + 1) (by omega) le_rfl
    rw [wrap] at hback
    have hend := segment step (Nat.zero_le i) (by omega)
    exact hf _ (by omega) (by omega) _ (hasWalk_append (hasWalk_append h hback) hend)
  · intro hshort
    by_contra! lt
    have hback := segment step (i := j + 1) (j := i) (by omega) (by omega)
    exact hf _ (by omega) (by omega) _ (hasWalk_append h hback)

variable [DecidableEq V]

/-- Enlarge U inside T until every edge from the root or from the enlarged
set stays inside the enlargement or leaves T. Each newly visited vertex
has a walk from the root using at most the number of new vertices. -/
private lemma explore (D : V → V → Prop) (root : V) (T U : Finset V)
    (hu : U ⊆ T) (closed : ∀ u ∈ U, ∀ y ∈ T, D u y → y ∈ U) :
    ∃ R : Finset V, U ⊆ R ∧ R ⊆ T ∧
      (∀ y ∈ T, D root y → y ∈ R) ∧
      (∀ u ∈ R, ∀ y ∈ T, D u y → y ∈ R) ∧
      ∀ u ∈ R, u ∉ U → ∃ d, d + U.card ≤ R.card ∧ hasWalk D d root u := by
  classical
  let ok (R : Finset V) := U ⊆ R ∧
    ∀ u ∈ R, u ∉ U → ∃ d, d + U.card ≤ R.card ∧ hasWalk D d root u
  let sets := T.powerset.filter ok
  have hinit : U ∈ sets := mem_filter.mpr ⟨mem_powerset.mpr hu, Subset.rfl,
    fun _ h1 h2 => (h2 h1).elim⟩
  obtain ⟨R, hR, hmax⟩ := exists_max_image sets Finset.card ⟨U, hinit⟩
  obtain ⟨hrt, hur, reach⟩ := mem_filter.mp hR
  have sub := mem_powerset.mp hrt
  have add {y : V} (hy : y ∈ T) {d : ℕ} (hd : d + U.card ≤ R.card)
      (hp : hasWalk D (d + 1) root y) : y ∈ R := by
    by_contra hn
    have size := card_insert_of_notMem hn
    have hmem : insert y R ∈ sets := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy sub),
        hur.trans (subset_insert y R), ?_⟩
      intro u huu hnu
      rcases mem_insert.mp huu with rfl | h
      · exact ⟨d + 1, by omega, hp⟩
      obtain ⟨k, hk, w⟩ := reach u h hnu
      exact ⟨k, by omega, w⟩
    have := hmax _ hmem
    omega
  refine ⟨R, hur, sub, ?_, ?_, reach⟩
  · intro y hy h
    exact add hy (d := 0) (by simpa using card_le_card hur) ⟨y, h, rfl⟩
  intro u hu' y hy h
  by_cases hmem : u ∈ U
  · exact hur (closed u hmem y hy h)
  obtain ⟨k, hk, w⟩ := reach u hu' hmem
  exact add hy hk (hasWalk_append w (show hasWalk D 1 u y from ⟨y, h, rfl⟩))

/-- Reach a sink of a small set by walks from an exterior vertex. -/
lemma reachable_sink (hf : IsQFree D q) (root : V) (S : Finset V)
    (hs : S.card ≤ q) (start : ∃ u ∈ S, D root u) :
    ∃ z ∈ S, (∃ d ≤ S.card, hasWalk D d root z) ∧ ∀ y ∈ S, ¬ D z y := by
  classical
  obtain ⟨R, _, sub, base, closed, reach⟩ := explore D root S ∅ (empty_subset S) (by simp)
  obtain ⟨u, hu, hru⟩ := start
  have hn := card_pos.mpr (show R.Nonempty from ⟨u, base u hu hru⟩)
  let e : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  have free := isQFree_transport e (isQFree_subtype hf (fun a => a ∈ R))
  obtain ⟨i, hi⟩ := exists_sink_of_isQFree hn ((card_le_card sub).trans hs) free
  let z := e.symm i
  obtain ⟨d, hd, hw⟩ := reach z.1 z.2 (notMem_empty _)
  refine ⟨z.1, sub z.2, ⟨d, by have := card_le_card sub; omega, hw⟩, ?_⟩
  intro y hy h
  let a : R := ⟨y, closed z.1 z.2 y hy h⟩
  apply hi (e a)
  rw [e.symm_apply_apply]
  exact h

/-- Follow an exterior edge, or pass through a cycle edge backwards
between two exterior contacts. -/
def jump (D : V → V → Prop) (q : ℕ) (f : ℕ → V) (x y : V) : Prop :=
  D x y ∨ ∃ i ≤ q, D x (f (i + 1)) ∧ D (f i) y

/-- Start the search with all of S at distance one. Each added vertex
increases the maximum distance by at most one. Only the last vertex
can attain the final bound if the search has advanced beyond S. -/
private lemma seeded_explore (E : V → V → Prop) (root : V) (B S : Finset V)
    (hs : S ⊆ B) (hsr : ∀ u ∈ S, E root u) :
    ∃ U : Finset V, S ⊆ U ∧ U ⊆ B ∧
      (∀ u ∈ U, ∀ y ∈ B, E u y → y ∈ U) ∧
      (∀ u ∈ U, ∃ d, d + S.card ≤ U.card + 1 ∧ hasWalk E d root u) ∧
      (S.card < U.card → ∃ last, ∀ u ∈ U, u ≠ last →
        ∃ d, d + S.card ≤ U.card ∧ hasWalk E d root u) := by
  classical
  let ok (U : Finset V) := S ⊆ U ∧
    (∀ u ∈ U, ∃ d, d + S.card ≤ U.card + 1 ∧ hasWalk E d root u) ∧
    (S.card < U.card → ∃ last, ∀ u ∈ U, u ≠ last →
      ∃ d, d + S.card ≤ U.card ∧ hasWalk E d root u)
  let K := B.powerset.filter ok
  have he : S ∈ K := mem_filter.mpr ⟨mem_powerset.mpr hs, Subset.rfl,
    (fun u h => ⟨1, by omega, u, hsr u h, rfl⟩), fun h => (lt_irrefl _ h).elim⟩
  obtain ⟨U, hu, hmax⟩ := exists_max_image K Finset.card ⟨S, he⟩
  obtain ⟨sub, su, reach, last⟩ := mem_filter.mp hu
  refine ⟨U, su, mem_powerset.mp sub, ?_, reach, last⟩
  intro u huu y hy huy
  by_contra hn
  have size := card_insert_of_notMem hn
  have hm : insert y U ∈ K := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy (mem_powerset.mp sub)),
      su.trans (subset_insert _ _), ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · obtain ⟨d, hd, w⟩ := reach u huu
        exact ⟨d + 1, by omega, hasWalk_append w (show hasWalk E 1 _ _ from ⟨_, huy, rfl⟩)⟩
      obtain ⟨d, hd, w⟩ := reach x h
      exact ⟨d, by omega, w⟩
    · intro _
      refine ⟨y, fun x hx hne => ?_⟩
      obtain ⟨d, hd, w⟩ := reach x ((mem_insert.mp hx).resolve_left hne)
      exact ⟨d, by omega, w⟩
  have := hmax _ hm
  omega

lemma many_seeds (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (B : Finset V) (hbt : B ⊆ T) (hb : B.card ≤ q)
    (cl : ∀ x ∈ B, ∀ y ∈ T, jump D q f x y → y ∈ B)
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ B) (hne : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u) :
    ∃ U : Finset V, U ⊆ B ∧ q + S.card ≤ a + 2 * U.card ∧
      (∀ u ∈ U, ∀ y ∈ T, jump D q f u y → y ∈ U) ∧
      (∀ u ∈ U, ∀ j ≤ q, D u (f (j + 1)) → j + S.card ≤ a + U.card + 1) ∧
      (S.card < U.card → ∃ last, ∀ u ∈ U, u ≠ last →
        ∀ j ≤ q, D u (f (j + 1)) → j + S.card ≤ a + U.card) := by
  classical
  let E := fun x y => y ∈ B ∧ jump D q f x y
  obtain ⟨U, base, sub, closed, reach, last⟩ := seeded_explore E (f a) B S hs
    (fun u hu => ⟨hs hu, Or.inl (hr u hu)⟩)
  have hut := sub.trans hbt
  have close (u : V) (hu : u ∈ U) (y : V) (hy : y ∈ T) (e : jump D q f u y) : y ∈ U := by
    have h := cl u (sub hu) y hy e
    exact closed u hu y h ⟨h, e⟩
  -- A jump over a cycle edge changes the last cycle index. The amount
  -- of advance is paid by the real walk since the preceding change.
  let mark := fun n x => ∃ i ≤ q, ∃ k : ℕ, i + k ≤ n ∧ hasWalk D k (f i) x
  have follow (d : ℕ) (x y : V) (n : ℕ) (p : hasWalk E d x y) (h : mark n x) : mark (n + d) y := by
    induction d generalizing x n with
    | zero =>
      change x = y at p
      subst y
      exact h
    | succ d ih =>
      obtain ⟨z, ⟨_, e⟩, w⟩ := p
      rw [show n + (d + 1) = n + 1 + d by omega]
      apply ih z (n + 1) w
      obtain ⟨i, hi, k, hk, hw⟩ := h
      rcases e with e | ⟨j, hj, hxj, hjz⟩
      · exact ⟨i, hi, k + 1, by omega, hasWalk_append hw
          (show hasWalk D 1 x z from ⟨_, e, rfl⟩)⟩
      have hwalk := hasWalk_append hw
        (show hasWalk D 1 x (f (j + 1)) from ⟨_, hxj, rfl⟩)
      have := (exit_bounds hf step wrap hi hj hwalk).1
      exact ⟨j, hj, 1, by omega, z, hjz, rfl⟩
  have distance (u : V) (d : ℕ) (w : hasWalk E d (f a) u)
      (j : ℕ) (hj : j ≤ q) (e : D u (f (j + 1))) : j ≤ a + d := by
    obtain ⟨i, hi, k, hk, hw⟩ := follow d (f a) u a w ⟨a, ha, 0, by omega, rfl⟩
    have hwalk := hasWalk_append hw (show hasWalk D 1 u (f (j + 1)) from ⟨_, e, rfl⟩)
    have := (exit_bounds hf step wrap hi hj hwalk).1
    omega
  have bound (u : V) (hu : u ∈ U) (j : ℕ) (hj : j ≤ q) (e : D u (f (j + 1))) :
      j + S.card ≤ a + U.card + 1 := by
    obtain ⟨d, hd, w⟩ := reach u hu
    have := distance u d w j hj e
    omega
  refine ⟨U, sub, ?_, close, bound, ?_⟩
  swap
  ·
    intro gt
    obtain ⟨z, hz⟩ := last gt
    refine ⟨z, fun u hu hne j hj e => ?_⟩
    obtain ⟨d, hd, w⟩ := hz u hu hne
    have := distance u d w j hj e
    omega
  have exit (i : ℕ) (hi : i ≤ q) (hit : ∃ x ∈ U, D (f i) x) (hsmall : i + U.card ≤ q) :
      ∃ j ≤ q, i < j ∧ ∃ z ∈ U, D z (f (j + 1)) := by
    obtain ⟨z, hz, ⟨d, hd, hw⟩, hsink⟩ := reachable_sink hf (f i) U
      ((card_le_card sub).trans hb) hit
    have hne : z ≠ f i := fun e => off i hi (e ▸ hut hz)
    obtain ⟨y, hzy, hny⟩ := sep z (f i) hne
    have hy : y ∉ T := fun h => hsink y (close z hz y h (Or.inl hzy)) hzy
    obtain ⟨j, hj, rfl⟩ := cover y hy
    have hw' := hasWalk_append hw (show hasWalk D 1 z (f (j + 1)) from ⟨_, hzy, rfl⟩)
    have le := (exit_bounds hf step wrap hi hj hw').2 (by omega)
    have ne : j ≠ i := by intro h; rw [h] at hny; exact hny (step i (by omega))
    exact ⟨j, hj, by omega, z, hz, hzy⟩
  by_contra! small
  obtain ⟨x, hx⟩ := hne
  have hax := hr x hx
  have hxU := base hx
  have := card_le_card base
  obtain ⟨b, hb', _, eb⟩ := exit a ha ⟨x, hxU, hax⟩ (by omega)
  let J := (range (q + 1)).filter (fun j => ∃ z ∈ U, D z (f (j + 1)))
  have bj : b ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega), eb⟩
  obtain ⟨i, hi, top⟩ := exists_max_image J id ⟨b, bj⟩
  obtain ⟨hiq, u, hu, e⟩ := mem_filter.mp hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hiq)
  have hiu := bound u hu i hi' e
  have hne : f i ≠ u := fun h => off i hi' (h.symm ▸ hut hu)
  obtain ⟨y, hiy, hny⟩ := sep (f i) u hne
  have hy : y ∈ T := by
    by_contra h
    obtain ⟨j, hj, rfl⟩ := cover y h
    have w : hasWalk D (0 + 1) (f i) (f (j + 1)) := ⟨_, hiy, rfl⟩
    obtain ⟨h1, h2⟩ := exit_bounds hf step wrap hi' hj w
    have eq : j = i := by omega
    rw [eq] at hny
    exact hny e
  have hyU := close u hu y hy (Or.inr ⟨i, hi', e, hiy⟩)
  obtain ⟨j, hj, hij, ej⟩ := exit i hi' ⟨y, hyU, hiy⟩ (by omega)
  exact hij.not_ge (top j (mem_filter.mpr ⟨mem_range.mpr (by omega), ej⟩))

private lemma closed_region (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (B : Finset V) (hbt : B ⊆ T) (hb : B.card ≤ q)
    (cl : ∀ x ∈ B, ∀ y ∈ T, jump D q f x y → y ∈ B)
    {a : ℕ} (ha : a ≤ q) (start : ∃ x ∈ B, D (f a) x) :
    ∃ U : Finset V, U ⊆ B ∧ q < a + 2 * U.card ∧
      (∀ u ∈ U, ∀ y ∈ T, jump D q f u y → y ∈ U) ∧
      ∀ u ∈ U, ∀ j ≤ q, D u (f (j + 1)) → j ≤ a + U.card := by
  obtain ⟨u, hu, he⟩ := start
  obtain ⟨U, sub, big, close, bound, _⟩ := many_seeds hf sep f step wrap T off cover B
    hbt hb cl ha {u} (singleton_subset_iff.mpr hu) (singleton_nonempty u) (by simpa)
  simp only [card_singleton] at big bound
  exact ⟨U, sub, by omega, close, fun x hx j hj e => by have := bound x hx j hj e; omega⟩

/-- A forward region and a reverse region cannot be disjoint when
their two starting positions are too close. The reverse seed enters
the initial cycle vertex, and the forward seed exits at position a. -/
theorem contact_gap (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {a : ℕ} (start : ∃ x ∈ T, D (f a) x) (last : ∃ y ∈ T, D y (f 0)) :
    q ≤ a + T.card := by
  classical
  by_contra! small
  obtain ⟨U, hu, hsize, cl, bound⟩ := closed_region hf sep f step wrap T off cover T
    Subset.rfl (by omega) (fun _ _ _ hy _ => hy) (by omega) start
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
  have rev_cl (x : V) (hx : x ∈ T \ U) (y : V) (hy : y ∈ T)
      (e : jump (revAdj D) q g x y) : y ∈ T \ U := by
    refine mem_sdiff.mpr ⟨hy, fun h => (mem_sdiff.mp hx).2 (cl y h x (mem_sdiff.mp hx).1 ?_)⟩
    rcases e with e | ⟨j, hj, hxj, hjy⟩
    · exact Or.inl e
    right
    refine ⟨q - j, by omega, ?_, ?_⟩
    · rw [show q - j + 1 = q + 1 - j by omega]
      exact hjy
    · rw [show q - j = q + 1 - (j + 1) by omega]
      exact hxj
  have seed : ∃ y ∈ T \ U, revAdj D (g 0) y := by
    obtain ⟨y, hy, he⟩ := last
    refine ⟨y, mem_sdiff.mpr ⟨hy, ?_⟩, by rw [g0]; exact he⟩
    intro h
    have := bound y h q le_rfl (by rwa [wrap])
    have := card_le_card hu
    omega
  have total := card_sdiff_add_card_eq_card hu
  obtain ⟨W, hw, hlarge, _, _⟩ := closed_region (isQFree_revAdj hf) rev g gs gw T goff gcover
    (T \ U) sdiff_subset (by omega) rev_cl (Nat.zero_le q) seed
  have := card_le_card hw
  omega

/-- At exterior size q, a branch with a + 1 exterior successors
at position a forces every exterior vertex to be reached. Unless all
vertices are already initial successors, there is only one possible
exterior predecessor of the initial cycle vertex. -/
theorem seed_limit (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (ht : T.card = q) {a : ℕ} (ha : a ≤ q) (S : Finset V)
    (hs : S ⊆ T) (hr : ∀ x ∈ S, D (f a) x) (hbig : a + 1 ≤ S.card)
    (last : ∃ y ∈ T, D y (f 0)) :
    S.card = a + 1 ∧ (a + 1 < q → ∃ z, ∀ y ∈ T, D y (f 0) → y = z) := by
  classical
  obtain ⟨U, hu, hsize, cl, bound, unique⟩ := many_seeds hf sep f step wrap T off cover T
    Subset.rfl ht.le (fun _ _ _ hy _ => hy) ha S hs (card_pos.mp (by omega)) hr
  have meet : ∃ y ∈ U, D y (f 0) := by
    by_contra! disj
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
    have rev_cl (x : V) (hx : x ∈ T \ U) (y : V) (hy : y ∈ T)
        (e : jump (revAdj D) q g x y) : y ∈ T \ U := by
      refine mem_sdiff.mpr ⟨hy, fun h => (mem_sdiff.mp hx).2 (cl y h x (mem_sdiff.mp hx).1 ?_)⟩
      rcases e with e | ⟨j, hj, hxj, hjy⟩
      · exact Or.inl e
      right
      refine ⟨q - j, by omega, ?_, ?_⟩
      · rw [show q - j + 1 = q + 1 - j by omega]
        exact hjy
      · rw [show q - j = q + 1 - (j + 1) by omega]
        exact hxj
    have seed : ∃ y ∈ T \ U, revAdj D (g 0) y := by
      obtain ⟨y, hy, he⟩ := last
      exact ⟨y, mem_sdiff.mpr ⟨hy, fun h => disj y h he⟩, by rw [g0]; exact he⟩
    have total := card_sdiff_add_card_eq_card hu
    obtain ⟨W, hw, hlarge, _, _⟩ := closed_region (isQFree_revAdj hf) rev g gs gw T goff gcover
      (T \ U) sdiff_subset (by omega) rev_cl (Nat.zero_le q) seed
    have := card_le_card hw
    omega
  obtain ⟨y, hy, hye⟩ := meet
  have endbound := bound y hy q le_rfl (by rwa [wrap])
  have := card_le_card hu
  have hall : U = T := eq_of_subset_of_card_le hu (by omega)
  refine ⟨by omega, fun lt => ?_⟩
  obtain ⟨z, hz⟩ := unique (by omega)
  refine ⟨z, fun v hv he => ?_⟩
  by_contra hne
  have low := hz v (hall.symm ▸ hv) hne q le_rfl (by rwa [wrap])
  omega

/-- Count the exterior by advancing the last reachable branch on the
cycle. The first vertex has an outgoing edge to the exterior. -/
theorem twice_exterior (hf : IsQFree D q) (hq : 1 ≤ q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (first : ∃ x ∈ T, D (f 0) x) : q < 2 * T.card := by
  by_contra! h
  obtain ⟨U, sub, hsize, _, _⟩ := closed_region hf sep f step wrap T off cover T
    Subset.rfl (by omega) (fun _ _ _ hy _ => hy) (Nat.zero_le 1 |>.trans hq) first
  have := card_le_card sub
  omega

theorem cycle_data [Fintype V] (hf : IsQFree D q) (f : ℕ → V)
    (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0) :
    ∃ T : Finset V, q + 1 + T.card = Fintype.card V ∧
      (∀ i ≤ q, f i ∉ T) ∧ (∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1)) := by
  classical
  let C := (range (q + 1)).image (fun i => f (i + 1))
  let T := Cᶜ
  have cover (x : V) (hx : x ∉ T) : ∃ j ≤ q, x = f (j + 1) := by
    have h : x ∈ C := by simpa [T] using hx
    obtain ⟨j, hj, hjx⟩ := mem_image.mp h
    exact ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), hjx.symm⟩
  have off (i : ℕ) (hi : i ≤ q) : f i ∉ T := by
    apply notMem_compl.mpr
    cases i with
    | zero => exact mem_image.mpr ⟨q, mem_range.mpr (by omega), wrap⟩
    | succ i => exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
  have inj : Set.InjOn (fun i => f (i + 1)) ↑(range (q + 1)) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    change f (i + 1) = f (j + 1) at he
    rcases lt_trichotomy i j with lt | eq | gt
    · have hw := segment step (i := i + 1) (j := j + 1) (by omega) (by omega)
      rw [he] at hw
      exact (hf _ (by omega) (by omega) _ hw).elim
    · exact eq
    · have hw := segment step (i := j + 1) (j := i + 1) (by omega) (by omega)
      rw [he] at hw
      exact (hf _ (by omega) (by omega) _ hw).elim
  have size : C.card = q + 1 := (card_image_of_injOn inj).trans (card_range _)
  exact ⟨T, by rw [← size]; simp [T], off, cover⟩

/-- The amount by which a branch exceeds degree two is at most
its position on the cycle when the last tail also branches. Equality
at an early position forces indegree two at the first vertex. -/
theorem boundary_spacing [Fintype V] [DecidableRel D] (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    {k : ℕ} (hk : k ≤ q) (ha : 1 < (outN D (f q)).card)
    (hm : Fintype.card V = 2 * q + 1) :
    (outN D (f k)).card ≤ k + 2 ∧
      ((outN D (f k)).card = k + 2 → k + 1 < q → (inN D (f 0)).card ≤ 2) := by
  classical
  obtain ⟨T, total, off, cover⟩ := cycle_data hf f step wrap
  have ht : T.card = q := by omega
  let S := (outN D (f k)).erase (f (k + 1))
  have sc : S.card + 1 = (outN D (f k)).card :=
    card_erase_add_one (mem_outN.mpr (step k (by omega)))
  by_cases big : k + 1 ≤ S.card
  · have hs : S ⊆ T := by
      intro x hx
      obtain ⟨hn, hx'⟩ := mem_erase.mp hx
      by_contra notT
      obtain ⟨j, hj, e⟩ := cover x notT
      have w : hasWalk D (0 + 1) (f k) (f (j + 1)) :=
        ⟨x, mem_outN.mp hx', e⟩
      obtain ⟨h1, h2⟩ := exit_bounds hf step wrap hk hj w
      have eq : j = k := by omega
      exact hn (eq ▸ e)
    have unique (y : V) (h : D y (f 0)) (hn : y ∉ T) : y = f q := by
      obtain ⟨j, hj, e⟩ := cover y hn
      obtain ⟨i, hi, eq⟩ : ∃ i ≤ q, y = f i := by
        by_cases h' : j = q
        · exact ⟨0, Nat.zero_le q, e.trans (h' ▸ wrap)⟩
        exact ⟨j + 1, by omega, e⟩
      have w : hasWalk D (0 + 1) (f i) (f (q + 1)) := ⟨_, eq ▸ h, wrap.symm⟩
      have := (exit_bounds hf step wrap hi le_rfl w).1
      exact eq.trans (congrArg f (by omega : i = q))
    have last : ∃ y ∈ T, D y (f 0) := by
      obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp ha
      obtain ⟨z, hz, hne⟩ : ∃ z, D (f q) z ∧ z ≠ f 0 := by
        by_cases e : u = f 0
        · exact ⟨v, mem_outN.mp hv, fun h => ne (e.trans h.symm)⟩
        exact ⟨u, mem_outN.mp hu, e⟩
      obtain ⟨y, hy, no⟩ := rev _ _ hne.symm
      exact ⟨y, by by_contra h; exact no ((unique y hy h).symm ▸ hz), hy⟩
    obtain ⟨size, last'⟩ := seed_limit hf sep rev f step wrap T off cover ht hk S hs
      (fun _ h => mem_outN.mp (mem_erase.mp h).2) big last
    refine ⟨by omega, fun _ lt => ?_⟩
    obtain ⟨z, hz⟩ := last' lt
    have incl : inN D (f 0) ⊆ {f q, z} := by
      intro y hy
      by_cases hy' : y ∈ T
      · exact mem_insert_of_mem (mem_singleton.mpr (hz y hy' (mem_inN.mp hy)))
      · exact mem_insert.mpr (Or.inl (unique y (mem_inN.mp hy) hy'))
    exact (card_le_card incl).trans (by
      have := card_insert_le (f q) ({z} : Finset V)
      simpa using this)
  · omega

/-- A vertex with two different successors and a shortest return from
one of them already forces the order bound. No saturation is needed. -/
theorem order_of_branch [Fintype V] (hf : IsQFree D q) (hq : 1 ≤ q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    {a b c : V} (hab : D a b) (hac : D a c) (hne : b ≠ c)
    (back : hasWalk D q b a) : 3 * (q + 1) ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨p, hp, hlast, hs⟩ := sequence_of_walk back
  let f : ℕ → V := fun i => Nat.casesOn i a p
  have step (i : ℕ) (hi : i < q + 1) : D (f i) (f (i + 1)) := by
    cases i with
    | zero => change D a (p 0); rwa [hp]
    | succ i => exact hs i (by omega)
  have wrap : f (q + 1) = f 0 := hlast
  obtain ⟨T, total, off, cover⟩ := cycle_data hf f step wrap
  have hc : c ∈ T := by
    by_contra h
    obtain ⟨j, hj, e⟩ := cover c h
    have hw : hasWalk D (0 + 1) (f 0) (f (j + 1)) := ⟨c, hac, e⟩
    have h0 := (exit_bounds hf step wrap (Nat.zero_le q) hj hw).1
    have he : j = 0 := by omega
    rw [he] at e
    exact hne (hp.symm.trans e.symm)
  have hn := twice_exterior hf hq sep f step wrap T off cover ⟨c, hc, hac⟩
  omega

/-- If the last tail on the cycle branches and another tail at
position k branches, the forward distance k + 1 between those branches
is at least twice the cycle length minus the graph order. -/
theorem spacing [Fintype V] [DecidableRel D] (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    {k : ℕ} (hk : k ≤ q) (ha : 1 < (outN D (f q)).card)
    (hb : 1 < (outN D (f k)).card) : 2 * q + 1 ≤ Fintype.card V + k := by
  classical
  obtain ⟨T, total, off, cover⟩ := cycle_data hf f step wrap
  have diff (i : ℕ) (_hi : i ≤ q) (h : 1 < (outN D (f i)).card) :
      ∃ z, D (f i) z ∧ z ≠ f (i + 1) := by
    obtain ⟨a, ha', b, hb', ne⟩ := one_lt_card.mp h
    by_cases h' : a = f (i + 1)
    · exact ⟨b, mem_outN.mp hb', fun e => ne (h'.trans e.symm)⟩
    exact ⟨a, mem_outN.mp ha', h'⟩
  have start : ∃ x ∈ T, D (f k) x := by
    obtain ⟨x, hx, hne⟩ := diff k hk hb
    refine ⟨x, ?_, hx⟩
    by_contra h
    obtain ⟨j, hj, e⟩ := cover x h
    have hw : hasWalk D (0 + 1) (f k) (f (j + 1)) := ⟨_, hx, e⟩
    obtain ⟨h1, h2⟩ := exit_bounds hf step wrap hk hj hw
    have je : j = k := by omega
    exact hne (je ▸ e)
  have last : ∃ y ∈ T, D y (f 0) := by
    obtain ⟨z, hz, hne⟩ := diff q le_rfl ha
    obtain ⟨y, hy, no⟩ := rev _ _ hne.symm
    refine ⟨y, ?_, wrap ▸ hy⟩
    by_contra h
    obtain ⟨j, hj, e⟩ := cover y h
    obtain ⟨i, hi, eq⟩ : ∃ i ≤ q, y = f i := by
      by_cases h' : j = q
      · exact ⟨0, Nat.zero_le q, e.trans (h' ▸ wrap)⟩
      exact ⟨j + 1, by omega, e⟩
    rw [eq] at hy no
    have hw : hasWalk D (0 + 1) (f i) (f (q + 1)) := ⟨_, hy, rfl⟩
    have := (exit_bounds hf step wrap hi le_rfl hw).1
    have hiq : i = q := by omega
    rw [hiq] at no
    exact no hz
  have := contact_gap hf sep rev f step wrap T off cover start last
  omega

omit [DecidableEq V] in
/-- Index the cycle so the chosen arc is its last edge. -/
theorem index_return {a b : V} (hab : D a b) (back : hasWalk D q b a) :
    ∃ f : ℕ → V, f q = a ∧ f 0 = b ∧ f (q + 1) = f 0 ∧
      ∀ i < q + 1, D (f i) (f (i + 1)) := by
  obtain ⟨p, hp, he, hs⟩ := sequence_of_walk back
  let f := fun i => if i ≤ q then p i else b
  have fq : f q = a := by simp [f, he]
  have f0 : f 0 = b := by simp [f, hp]
  have wrap : f (q + 1) = f 0 := by simp [f, hp]
  have step (i : ℕ) (hi : i < q + 1) : D (f i) (f (i + 1)) := by
    by_cases h : i = q
    · subst i; rwa [fq, wrap, f0]
    · simpa [f, show i ≤ q by omega, show i + 1 ≤ q by omega] using hs i (by omega)
  exact ⟨f, fq, f0, wrap, step⟩

/-- At small orders every successor of a branch has outdegree
at most one. Below 2q this also holds two steps from the branch. Use a shortest return through the chosen arc. -/
theorem short_successors [Fintype V] [DecidableRel D] (hf : IsQFree D q) (hq : 3 ≤ q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    {a b : V} (hab : D a b) (back : hasWalk D q b a) (ha : 1 < (outN D a).card)
    (hm : Fintype.card V ≤ 2 * q) :
    (outN D b).card ≤ 1 ∧
      (Fintype.card V < 2 * q → ∀ c, D b c → (outN D c).card ≤ 1) := by
  obtain ⟨f, fq, f0, wrap, step⟩ := index_return hab back
  have hbranch : 1 < (outN D (f q)).card := by rwa [fq]
  have small (k : ℕ) (hk : k ≤ q) (hm' : Fintype.card V + k ≤ 2 * q) :
      (outN D (f k)).card ≤ 1 := by
    by_contra! h
    have := spacing hf sep rev f step wrap hk hbranch h
    omega
  have hb := small 0 (by omega) (by omega)
  rw [f0] at hb
  refine ⟨hb, fun hlt c hbc => ?_⟩
  have hb1 : D b (f 1) := by simpa only [f0] using step 0 (by omega)
  have hc : c = f 1 := card_le_one.mp hb _ (mem_outN.mpr hbc) _ (mem_outN.mpr hb1)
  rw [hc]
  exact small 1 (by omega) (by omega)

/-- Choose all singleton rows and their respective heads, then one more
row and column. Each neighborhood meets its opposite set at most once. -/
theorem certificate_of_singletons [Fintype V] [DecidableRel D] (hm : 2 ≤ Fintype.card V)
    (L : Finset V) (f : V → V)
    (hrow : ∀ i ∈ L, ∀ j, D i j ↔ f i = j)
    (hcol : ∀ i ∈ L, ∀ j, D j (f i) → j = i)
    (a : V) (ha : a ∉ L) (hsize : q ≤ L.card) : DegreeProduct D q := by
  classical
  have inj : Set.InjOn f L := by
    intro i hi j hj he
    exact hcol j hj i ((hrow i hi _).mpr he)
  let M := L.image f
  have eq : M.card = L.card := card_image_of_injOn inj
  have lt : M.card < Fintype.card V := by
    rw [eq, ← card_univ]
    exact card_lt_card ⟨subset_univ _, fun sub => ha (sub (mem_univ _))⟩
  obtain ⟨b, hb⟩ : ∃ b, b ∉ M := by
    by_contra! h
    rw [eq_univ_iff_forall.mpr h, card_univ] at lt
    omega
  let p := fun i => if i ∈ insert a L then 1 else 0
  let v := fun i => if i ∈ insert b M then 1 else 0
  have mass (S N : Finset V) :
      (∑ i ∈ S, if i ∈ N then 1 else 0 : ℕ) = (S ∩ N).card := by
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  have sp : ∑ i, p i = L.card + 1 := by
    unfold p
    rw [mass, univ_inter, card_insert_of_notMem ha]
  have sv : ∑ j, v j = L.card + 1 := by
    unfold v
    rw [mass, univ_inter, card_insert_of_notMem hb, eq]
  refine DegreeProduct.of_integer_certificate hm p v (by rw [sp]; omega) ?_ ?_
  · intro i
    have one : (outN D i ∩ insert b M).card ≤ 1 := by
      have only (x : V) (hx : x ∈ outN D i ∩ insert b M) : x = if i ∈ L then f i else b := by
        obtain ⟨hix, hx⟩ := mem_inter.mp hx
        have edge := mem_outN.mp hix
        split
        · exact ((hrow i ‹i ∈ L› x).mp edge).symm
        rcases mem_insert.mp hx with rfl | h
        · rfl
        obtain ⟨u, hu, rfl⟩ := mem_image.mp h
        exact (‹i ∉ L› ((hcol u hu i edge).symm ▸ hu)).elim
      exact card_le_one.mpr fun x hx y hy => (only x hx).trans (only y hy).symm
    have pi : p i ≤ 1 := by unfold p; split <;> omega
    rw [sp]
    unfold v
    rw [mass]
    have := Nat.mul_le_mul_left q one
    omega
  · intro j
    have one : (inN D j ∩ insert a L).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx', hx⟩ := mem_inter.mp hx
      obtain ⟨hy', hy⟩ := mem_inter.mp hy
      have ex := mem_inN.mp hx'
      have ey := mem_inN.mp hy'
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hy with rfl | hy
        · rfl
        rw [← (hrow y hy j).mp ey] at ex
        exact hcol y hy _ ex
      rw [← (hrow x hx j).mp ex] at ey
      exact (hcol x hx _ ey).symm
    have vj : v j ≤ 1 := by unfold v; split <;> omega
    rw [sv]
    unfold p
    rw [mass]
    have := Nat.mul_le_mul_left q one
    omega

end CycleExterior

/-- Two outgoing arcs must share some tail. Otherwise the antichain
condition also bounds the indegrees by one and unit weights certify
the paired inequalities. -/
theorem PurePSDCriticalObstruction.branch {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    ∃ a b c, P.adj a b ∧ P.adj a c ∧ b ≠ c := by
  let _ := P.decAdj
  by_contra! functional
  have ho (a : Fin m) : (outN P.adj a).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    exact functional a b c (mem_outN.mp hb) (mem_outN.mp hc)
  have hi (b : Fin m) : (inN P.adj b).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha c hc
    by_contra hne
    apply P.not_outN_subset hne
    intro x hx
    have h : x = b := functional a x b (mem_outN.mp hx) (mem_inN.mp ha)
    exact mem_outN.mpr (h.symm ▸ mem_inN.mp hc)
  have hm := P.hm
  have hq := P.hq
  have small (S : Finset (Fin m)) (hS : S.card ≤ 1) : 1 + q * S.card ≤ m := by
    have := Nat.mul_le_mul_left q hS
    omega
  apply P.toPurePSDCriticalCore.not_degreeProduct
  apply DegreeProduct.of_integer_certificate (by simp; omega) (fun _ => 1) (fun _ => 1)
  · simp; omega
  · intro i; simpa using small _ (ho i)
  · intro j; simpa using small _ (hi j)

/-- Order bound for every critical obstruction, for every cutoff. -/
theorem PurePSDCriticalObstruction.three_halves_order {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) : 3 * (q + 1) ≤ 2 * m := by
  let _ := P.decAdj
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  obtain ⟨a, b, c, hab, hac, hne⟩ := P.branch
  obtain ⟨u, hua, _, hb, _⟩ := P.exists_chordless_q_add_one_cycle_of_arc hab
  have hq := P.hq
  have back : hasWalk P.adj q b a := by
    have h := hasWalk_append hb (show hasWalk P.adj 1 u a from ⟨a, hua, rfl⟩)
    rwa [show q - 1 + 1 = q by omega] at h
  simpa using CycleExterior.order_of_branch P.hfree (by omega) sep hab hac hne back

/-- Keep all the arcs of a specified failing graph when extracting the
maximal obstruction. In particular every cycle of D survives. -/
theorem maximal_core_extending {q m : ℕ} (hq : 3 ≤ q) (hqm : q < m)
    (prev : ∀ k, 2 ≤ k → k < m → MSubFracCopos q k)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (hf : IsQFree D q)
    {A : Fin m → Fin m → ℝ} (hA : A ∈ matBox D)
    {x : Fin m → ℝ} (hx : x ∈ simplex m) (hneg : mSubMatForm A q x < 0) :
    ∃ P : PurePSDCriticalObstruction q m, ∀ u v, D u v → P.adj u v := by
  classical
  obtain ⟨E, sub, he, hc⟩ := exists_shortReturnComplete D hf
  have box : A ∈ matBox E := by
    intro u v
    refine ⟨(hA u v).1, (hA u v).2.trans ?_⟩
    by_cases hd : D u v
    · simp [adjMat, hd, sub _ _ hd]
    · simp only [adjMat, hd, ↓reduceIte]
      split <;> norm_num
  obtain ⟨C, eq⟩ := exists_purePSDCriticalCore_of_fail hq hqm prev E he ⟨A, box, x, hx, hneg⟩
  have keep : ∀ u v, D u v → C.adj u v := by rw [eq]; exact sub
  refine ⟨{ C with hmax := ?_ }, keep⟩
  intro u v _ hno hfree
  rw [eq] at hno hfree
  obtain ⟨k, hk, hw⟩ := (hc v u).resolve_left hno
  exact hfree (k + 1) (by omega) hk u
    ⟨v, Or.inr ⟨rfl, rfl⟩, hasWalk_mono (fun _ _ h => Or.inl h) hw⟩

/-- Extract a maximal obstruction at the given first failing order. The
same fractional matrix witnesses failure on a maximal completion. -/
theorem maximal_core_of_first_failure {q m : ℕ} (hq : 3 ≤ q) (hm : 2 ≤ m)
    (prev : ∀ k, 2 ≤ k → k < m → MSubFracCopos q k) (fail : ¬ MSubFracCopos q m) :
    Nonempty (PurePSDCriticalObstruction q m) := by
  classical
  have hqm : q < m := lt_of_not_ge fun le => fail (mSubFracCopos_base_le_q hm le)
  unfold MSubFracCopos at fail
  push Not at fail
  obtain ⟨D, _, hf, A, hA, x, hx, hneg⟩ := fail
  obtain ⟨P, _⟩ := maximal_core_extending hq hqm prev hf hA hx hneg
  exact ⟨P⟩

/-- Unconditional all-cutoff fractional matrix closure through the new
order range. This statement quantifies over the entire fractional box. -/
theorem mSubFracCopos_of_twice_order_lt {q m : ℕ} (hq : 3 ≤ q) (hm : 2 ≤ m)
    (hsmall : 2 * m < 3 * (q + 1)) : MSubFracCopos q m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_contra hfail
    obtain ⟨P⟩ := maximal_core_of_first_failure hq hm
      (fun k hk hkm => ih k hkm hk (by omega)) hfail
    exact hsmall.not_ge P.three_halves_order

/-- In particular a pair of nonnegative certificates always exists on
each q-free graph in the indicated order range. -/
theorem degreeProduct_of_twice_order_lt {V : Type*} [Fintype V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q)
    (hm : 2 ≤ Fintype.card V) (hsmall : 2 * Fintype.card V < 3 * (q + 1)) :
    DegreeProduct D q :=
  DegreeProduct.of_frac (by omega) hm (mSubFracCopos_of_twice_order_lt hq hm hsmall) hf

/-- At every cutoff a minimal critical obstruction needs at least
2q + 1 vertices. Singleton rows occupy the two positions following a
branch when the order is strictly below 2q. At equality one suffices. -/
theorem PurePSDCriticalObstruction.double_order {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) : 2 * q < m := by
  classical
  let _ := P.decAdj
  by_contra! hm
  have hq := P.hq
  have hqm := P.hm
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  have rev (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj z x ∧ ¬ P.adj z y := by
    by_contra! h
    exact P.not_inN_subset hne (fun _ hz => mem_inN.mpr (h _ (mem_inN.mp hz)))
  obtain ⟨a, b, c, hab, hac, hne⟩ := P.branch
  have other (i : Fin m) : ∃ j, i ≠ j := by
    by_cases e : i = b
    · exact ⟨c, e ▸ hne⟩
    exact ⟨b, e⟩
  have out (i : Fin m) : ∃ j, P.adj i j := by
    obtain ⟨j, hij⟩ := other i
    obtain ⟨k, h, _⟩ := sep i j hij
    exact ⟨k, h⟩
  choose f edge using out
  let L := univ.filter fun i => (outN P.adj i).card ≤ 1
  have mem (i : Fin m) : i ∈ L ↔ (outN P.adj i).card ≤ 1 := by simp [L]
  have row (i : Fin m) (hi : i ∈ L) (j : Fin m) : P.adj i j ↔ f i = j := by
    constructor
    · intro h
      exact card_le_one.mp ((mem i).mp hi) _ (mem_outN.mpr (edge i)) _ (mem_outN.mpr h)
    · rintro rfl; exact edge i
  have col (i : Fin m) (hi : i ∈ L) (j : Fin m) (h : P.adj j (f i)) : j = i := by
    by_contra ne
    obtain ⟨z, hiz, hjz⟩ := sep i j (Ne.symm ne)
    exact hjz (((row i hi z).mp hiz) ▸ h)
  have inj : Set.InjOn f L := by
    intro i hi j hj e
    exact col j hj i ((row i hi _).mpr e)
  let J := (L.image f)ᶜ
  have total : L.card + J.card = m := by
    have h : (L.image f).card + J.card = m := by simp [J]
    rwa [card_image_of_injOn inj] at h
  have near (j : Fin m) (hj : j ∈ J) :
      j ∈ L ∧ (m < 2 * q → f j ∈ L) := by
    obtain ⟨k, hjk⟩ := other j
    obtain ⟨i, hij, _⟩ := rev j k hjk
    have hi : 1 < (outN P.adj i).card := by
      by_contra! h
      have hl := (mem i).mpr h
      exact (mem_compl.mp hj) (mem_image.mpr ⟨i, hl, (row i hl j).mp hij⟩)
    obtain ⟨u, hui, _, hju, _⟩ := P.exists_chordless_q_add_one_cycle_of_arc hij
    have back : hasWalk P.adj q j i := by
      have h := hasWalk_append hju (show hasWalk P.adj 1 u i from ⟨i, hui, rfl⟩)
      rwa [show q - 1 + 1 = q by omega] at h
    obtain ⟨one, two⟩ := CycleExterior.short_successors P.hfree hq sep rev hij back hi
      (by simpa using hm)
    exact ⟨(mem j).mpr one, fun lt => (mem _).mpr (two (by simpa using lt) _ (edge j))⟩
  have sub : J ⊆ L := fun j hj => (near j hj).1
  have hsize : q ≤ L.card := by
    have le := card_le_card sub
    by_cases he : m = 2 * q
    · omega
    have hlt : m < 2 * q := by omega
    have next : J.image f ⊆ L := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact (near j hj).2 hlt
    have hd : Disjoint J (J.image f) := by
      apply disjoint_left.mpr
      intro x hx h
      exact (mem_compl.mp hx) (image_mono f sub h)
    have nd := card_le_card (union_subset sub next)
    have inj' : Set.InjOn f J := fun _ hi _ hj e => inj (sub hi) (sub hj) e
    rw [card_union_of_disjoint hd, card_image_of_injOn inj'] at nd
    have := P.three_halves_order
    omega
  have ha : a ∉ L := fun h => hne (((row a h b).mp hab).symm.trans ((row a h c).mp hac))
  exact P.toPurePSDCriticalCore.not_degreeProduct
    (CycleExterior.certificate_of_singletons (by simp; omega) L f row col a ha hsize)

/-- Unconditional fractional copositivity for all orders through twice
the cutoff, including equality. -/
theorem mSubFracCopos_le_twice_cutoff {q m : ℕ} (hq : 3 ≤ q) (hm : 2 ≤ m)
    (hsmall : m ≤ 2 * q) : MSubFracCopos q m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_contra hfail
    obtain ⟨P⟩ := maximal_core_of_first_failure hq hm
      (fun k hk hkm => ih k hkm hk (by omega)) hfail
    exact hsmall.not_gt P.double_order

theorem degreeProduct_le_twice_cutoff {V : Type*} [Fintype V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q)
    (hm : 2 ≤ Fintype.card V) (hsmall : Fintype.card V ≤ 2 * q) :
    DegreeProduct D q :=
  DegreeProduct.of_frac (by omega) hm (mSubFracCopos_le_twice_cutoff hq hm hsmall) hf

end

end LeanCH.DirectCapstone
