import checkpoints.direct_capstone.DirectCH.PairedCuts

/-! # Counting vertices off a shortest directed cycle

If the outgoing neighborhoods are an antichain and a cycle of length q + 1 has a
branch, then more than q / 2 vertices lie off that cycle. The proof keeps
track of the part of the exterior already reached from earlier branches.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset
noncomputable section
namespace CycleExterior

variable {V : Type*} {D : V → V → Prop} {q : ℕ}

/-- Encode a walk by a sequence with the specified endpoints. -/
private lemma sequence_of_walk {x y : V} {k : ℕ} (h : hasWalk D k x y) :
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

private lemma segment {f : ℕ → V} (step : ∀ i < q + 1, D (f i) (f (i + 1))) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ q + 1) : hasWalk D (j - i) (f i) (f j) := by
  induction j, hij using Nat.le_induction with
  | base => rw [Nat.sub_self]; rfl
  | succ j hij ih =>
    rw [show j + 1 - i = (j - i) + 1 by omega]
    exact hasWalk_append (ih (by omega)) (show hasWalk D 1 (f j) (f (j + 1)) from
      ⟨f (j + 1), step j (by omega), rfl⟩)

private lemma exit_bounds {f : ℕ → V} (hf : IsQFree D q)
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

private lemma reachable_sink (hf : IsQFree D q) (root : V) (S : Finset V)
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

/-- Count the exterior by advancing the last reachable branch on the
cycle. The first vertex has an outgoing edge to the exterior. For every
new branch we charge only vertices outside the old closed set. -/
theorem twice_exterior (hf : IsQFree D q) (hq : 1 ≤ q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (first : ∃ x ∈ T, D (f 0) x) : q < 2 * T.card := by
  classical
  by_contra! small
  let valid (i : ℕ) := ∃ U : Finset V, U ⊆ T ∧ i ≤ U.card ∧
    (∀ u ∈ U, ∀ y ∈ T, D u y → y ∈ U) ∧
    (∀ u ∈ U, ∀ j ≤ q, D u (f (j + 1)) → j ≤ i) ∧
    ∃ x ∈ T, D (f i) x
  have init : valid 0 := ⟨∅, empty_subset _, by simp, by simp, by simp, first⟩
  let indices := (range (T.card + 1)).filter valid
  have h0 : 0 ∈ indices := mem_filter.mpr ⟨mem_range.mpr (by omega), init⟩
  obtain ⟨i, hmem, hmax⟩ := exists_max_image indices id ⟨0, h0⟩
  obtain ⟨U, hut, hiu, closeU, boundU, start⟩ := (mem_filter.mp hmem).2
  have hit := hiu.trans (card_le_card hut)
  have hi : i ≤ q := by omega
  obtain ⟨R, hur, hrt, base, closeR, reach⟩ := explore D (f i) T U hut closeU
  have hrt' := card_le_card hrt
  have inR : ∃ x ∈ R, D (f i) x := by
    obtain ⟨x, hx, he⟩ := start
    exact ⟨x, base x hx he, he⟩
  obtain ⟨z, hz, ⟨d, hd, path⟩, sink⟩ := reachable_sink hf (f i) R (by omega) inR
  have zne : z ≠ f i := by rintro rfl; exact off i hi (hrt hz)
  obtain ⟨y, hzy, hny⟩ := sep z (f i) zne
  have hy : y ∉ T := fun hy => sink y (closeR z hz y hy hzy) hzy
  obtain ⟨k, hk, rfl⟩ := cover y hy
  have hkne : k ≠ i := by intro h; rw [h] at hny; exact hny (step i (by omega))
  have hki : i < k := by
    have hp : hasWalk D (d + 1) (f i) (f (k + 1)) :=
      hasWalk_append path (show hasWalk D 1 z (f (k + 1)) from ⟨_, hzy, rfl⟩)
    have := (exit_bounds hf step wrap hi hk hp).2 (by omega)
    omega
  let targets := (range (q + 1)).filter (fun j => ∃ u ∈ R, D u (f (j + 1)))
  have hkt : k ∈ targets := mem_filter.mpr ⟨mem_range.mpr (by omega), z, hz, hzy⟩
  obtain ⟨j, hj, hlast⟩ := exists_max_image targets id ⟨k, hkt⟩
  have hij : i < j := hki.trans_le (hlast k hkt)
  obtain ⟨hj', u, hu, huj⟩ := mem_filter.mp hj
  have hjq : j ≤ q := Nat.le_of_lt_succ (mem_range.mp hj')
  have hnu : u ∉ U := fun h => hij.not_ge (boundU u h j hjq huj)
  obtain ⟨l, hl, hwalk⟩ := reach u hu hnu
  have hjr : j ≤ R.card := by
    have hp : hasWalk D (l + 1) (f i) (f (j + 1)) :=
      hasWalk_append hwalk (show hasWalk D 1 u (f (j + 1)) from ⟨_, huj, rfl⟩)
    have := (exit_bounds hf step wrap hi hjq hp).1
    omega
  have hne : f j ≠ u := fun e => off j hjq (e.symm ▸ hrt hu)
  obtain ⟨x, hx, hnx⟩ := sep (f j) u hne
  have hxT : x ∈ T := by
    by_contra no
    obtain ⟨a, ha, he⟩ := cover x no
    have hw : hasWalk D (0 + 1) (f j) (f (a + 1)) := ⟨x, hx, he⟩
    obtain ⟨h1, h2⟩ := exit_bounds hf step wrap hjq ha hw
    have : a = j := by omega
    rw [he, this] at hnx
    exact hnx huj
  have next : valid j := by
    refine ⟨R, hrt, hjr, closeR, ?_, x, hxT, hx⟩
    intro b hb a ha hba
    exact hlast a (mem_filter.mpr ⟨mem_range.mpr (by omega), b, hb, hba⟩)
  exact hij.not_ge (hmax j (mem_filter.mpr ⟨mem_range.mpr (by omega), next⟩))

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
  have hc : c ∈ T := by
    by_contra h
    obtain ⟨j, hj, e⟩ := cover c h
    have hw : hasWalk D (0 + 1) (f 0) (f (j + 1)) := ⟨c, hac, e⟩
    have h0 := (exit_bounds hf step wrap (Nat.zero_le q) hj hw).1
    have he : j = 0 := by omega
    rw [he] at e
    exact hne (hp.symm.trans e.symm)
  have hn := twice_exterior hf hq sep f step wrap T off cover ⟨c, hc, hac⟩
  have total : C.card + T.card = Fintype.card V := by simp [T]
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
  obtain ⟨E, sub, he, hc⟩ := exists_shortReturnComplete D hf
  have box : A ∈ matBox E := by
    intro u v
    refine ⟨(hA u v).1, (hA u v).2.trans ?_⟩
    by_cases hd : D u v
    · simp [adjMat, hd, sub _ _ hd]
    · simp only [adjMat, hd, ↓reduceIte]
      split <;> norm_num
  obtain ⟨C, eq⟩ := exists_purePSDCriticalCore_of_fail hq hqm prev E he ⟨A, box, x, hx, hneg⟩
  refine ⟨{ C with hmax := ?_ }⟩
  intro u v _ hno hfree
  rw [eq] at hno hfree
  obtain ⟨k, hk, hw⟩ := (hc v u).resolve_left hno
  exact hfree (k + 1) (by omega) hk u
    ⟨v, Or.inr ⟨rfl, rfl⟩, hasWalk_mono (fun _ _ h => Or.inl h) hw⟩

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

end

end LeanCH.DirectCapstone
