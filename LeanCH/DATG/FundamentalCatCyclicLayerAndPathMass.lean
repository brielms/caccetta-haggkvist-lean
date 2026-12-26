import LeanCH.DATG.DirectedHomologyReturnAndForcedPassage
import LeanCH.DATG.PositiveIntertwinersAndMovableDiag

/-! # Ordered path labels, sink gates, cyclic layers and path mass -/

open Finset

namespace DATG.Capstone

/-! ## The directed path category (Pillar 20, §6)

Words consist of actual directed edges. The relations below generate the
congruence of replacing a bypass of length at most q by its shortcut. Only
the first factor of a bypass will need to be compared with that shortcut.
-/

section OrderedPaths

variable {n q : ℕ} {D : OrientedDigraph n}

/-- A composable edge word with specified endpoints. -/
inductive DirectedEdgeWord (D : OrientedDigraph n) :
    Fin n → List (Fin n × Fin n) → Fin n → Prop
  | nil (x) : DirectedEdgeWord D x [] x
  | cons {x y z p} (e : D.adj x y = true) (t : DirectedEdgeWord D y p z) :
      DirectedEdgeWord D x ((x,y) :: p) z

private lemma edgeWord_append {x y z : Fin n} {p r}
    (a : DirectedEdgeWord D x p y) (b : DirectedEdgeWord D y r z) :
    DirectedEdgeWord D x (p ++ r) z := by
  induction a with
  | nil => exact b
  | cons e _ ih => exact .cons e (ih b)

private lemma edgeWord_walk {x y : Fin n} {p}
    (a : DirectedEdgeWord D x p y) : D.hasWalk p.length x y := by
  induction a with
  | nil => rfl
  | cons e _ ih => exact ⟨_, e, ih⟩

/-- The defining relations of the directed category, closed under composition. -/
inductive ShortcutWordEq (q : ℕ) (D : OrientedDigraph n) :
    List (Fin n × Fin n) → List (Fin n × Fin n) → Prop
  | refl (p) : ShortcutWordEq q D p p
  | symm {p r} (e : ShortcutWordEq q D p r) : ShortcutWordEq q D r p
  | trans {p r s} (e : ShortcutWordEq q D p r) (f : ShortcutWordEq q D r s) :
      ShortcutWordEq q D p s
  | append {p r s t} (e : ShortcutWordEq q D p r) (f : ShortcutWordEq q D s t) :
      ShortcutWordEq q D (p ++ s) (r ++ t)
  | bypass {x y z p} (e : D.adj x z = true) (f : D.adj x y = true)
      (w : DirectedEdgeWord D y p z) (hp : p ≠ []) (hk : p.length < q) :
      ShortcutWordEq q D [(x,z)] ((x,y) :: p)

private lemma shortcutWord_empty {p r} (a : ShortcutWordEq q D p r) : p = [] ↔ r = [] := by
  induction a with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | append _ _ ih jh => simp only [List.append_eq_nil_iff, ih, jh]
  | bypass => simp

/-- Left cancellation is required only for composable words. -/
def CancelsDirectedPrefixes (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ x y z p r s, DirectedEdgeWord D x p y → DirectedEdgeWord D y r z →
    DirectedEdgeWord D y s z → ShortcutWordEq q D (p ++ r) (p ++ s) →
      ShortcutWordEq q D r s

/-- A functor on the presented path category into a one-object ordered group. -/
structure PositivePathFunctor (q : ℕ) (D : OrientedDigraph n)
    {G : Type*} [Group G] [PartialOrder G] (a : Fin n × Fin n → G) : Prop where
  positive : ∀ x y, D.adj x y = true → 1 < a (x,y)
  respects : ∀ p r, ShortcutWordEq q D p r → (p.map a).prod = (r.map a).prod

/-- An arc cannot absorb a positive loop by the defining relations. -/
def NoArcAbsorption (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ x y p, D.adj x y = true → DirectedEdgeWord D y p y → p ≠ [] →
    ¬ ShortcutWordEq q D [(x,y)] ((x,y) :: p)

theorem CancelsDirectedPrefixes.noAbsorption (h : CancelsDirectedPrefixes q D) :
    NoArcAbsorption q D := by
  intro x y p e w hp he
  have hc := h x y y [(x,y)] [] p (.cons e (.nil y)) (.nil y) w he
  exact hp ((shortcutWord_empty hc).mp rfl)

theorem PositivePathFunctor.noAbsorption {G : Type*} [Group G] [PartialOrder G]
    [MulLeftStrictMono G] {a : Fin n × Fin n → G} (h : PositivePathFunctor q D a) :
    NoArcAbsorption q D := by
  have pos {x y p} (w : DirectedEdgeWord D x p y) : p ≠ [] → 1 < (p.map a).prod := by
    induction w with
    | nil => exact fun hn => (hn rfl).elim
    | @cons x y z p e _ ih =>
      intro _
      rw [List.map_cons, List.prod_cons]
      by_cases hp : p = []
      · simpa only [hp, List.map_nil, List.prod_nil, mul_one] using h.positive x y e
      · apply (h.positive x y e).trans
        simpa only [mul_one] using mul_lt_mul_right (ih hp) (a (x,y))
  intro x y p _ w hp he
  have hv := h.respects _ _ he
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at hv
  exact (pos w hp).ne (mul_left_cancel hv)

private def firstArcStep (q : ℕ) (D : OrientedDigraph n) (x y z : Fin n) : Prop :=
  D.adj x y = true ∧ D.adj x z = true ∧
    ∃ p, DirectedEdgeWord D y p z ∧ p ≠ [] ∧ p.length < q

private lemma firstArc_chain {x y z : Fin n}
    (h : Relation.TransGen (firstArcStep q D x) y z) :
    D.adj x y = true ∧ ∃ p, DirectedEdgeWord D y p z ∧ p ≠ [] ∧
      ShortcutWordEq q D [(x,z)] ((x,y) :: p) := by
  induction h with
  | single h =>
    obtain ⟨a, b, p, w, hp, hk⟩ := h
    exact ⟨a, p, w, hp, .bypass b a w hp hk⟩
  | tail _ h ih =>
    obtain ⟨a, b, r, w, hr, hk⟩ := h
    obtain ⟨e, p, t, hp, he⟩ := ih
    exact ⟨e, p ++ r, edgeWord_append t w, by simp [hp],
      .trans (.bypass b a w hr hk) (.append he (.refl r))⟩

private lemma firstArc_selector (ha : NoArcAbsorption q D)
    (hs : ∀ x, (D.outNbrs x).Nonempty) (x : Fin n) :
    ∃ y, D.adj x y = true ∧ ∀ z, ¬ firstArcStep q D x y z := by
  classical
  let R := firstArcStep q D x
  let pred (y) := univ.filter fun u => Relation.TransGen R u y
  obtain ⟨y, hy, hm⟩ := exists_max_image _ (fun y => (pred y).card) (hs x)
  refine ⟨y, (mem_filter.mp hy).2, fun z h => ?_⟩
  have hne : ¬ Relation.TransGen R y y := by
    intro hyy
    obtain ⟨e, p, w, hp, he⟩ := firstArc_chain hyy
    exact ha x y p e w hp he
  have hlt : pred y ⊂ pred z := by
    refine ⟨fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.tail h⟩, ?_⟩
    exact fun b => hne (mem_filter.mp (b (mem_filter.mpr
      ⟨mem_univ y, Relation.TransGen.single h⟩))).2
  exact (card_lt_card hlt).not_ge (hm z (mem_filter.mpr ⟨mem_univ _, h.2.1⟩))

/-- A collision of two greedy rows would give a larger first arc. -/
theorem noArcAbsorption_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (ha : NoArcAbsorption q D) :
    WeightedBinaryCH q D := by
  change WeightedBinCH q D
  apply omittingWindow_weightedBinCH hn hq
  intro hs r
  choose s hs' hm using firstArc_selector ha hs
  let p (i : ℕ) := s^[i] r
  have step (i : ℕ) : p (i+1) = s (p i) := Function.iterate_succ_apply' s i r
  have arc (i : ℕ) : D.adj (p i) (p (i+1)) = true := by rw [step]; exact hs' _
  have seg (i k : ℕ) : ∃ t, DirectedEdgeWord D (p i) t (p (i+k)) ∧ t.length = k := by
    induction k generalizing i with
    | zero => exact ⟨[], .nil _, rfl⟩
    | succ k ih =>
      obtain ⟨t, hw, ht⟩ := ih (i+1)
      rw [show i + k.succ = i + 1 + k by omega]
      exact ⟨_, .cons (arc i) hw, by simp [ht]⟩
  have diff (i j : ℕ) (hij : i < j) (hj : j < q) (e : p i = p j) : False := by
    obtain ⟨t, hw, ht⟩ := seg i (j-i)
    rw [Nat.add_sub_of_le hij.le, ← e] at hw
    exact hf ⟨t.length, by omega, by omega, _, edgeWord_walk hw⟩
  refine ⟨p, fun i _ => arc i, ?_, ?_, ?_⟩
  · intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (diff i j h (mem_range.mp hj) he).elim
    · exact h
    · exact (diff j i h (mem_range.mp hi) he.symm).elim
  · intro i hi
    refine ⟨mem_univ _, fun e => ?_⟩
    obtain ⟨t, hw, ht⟩ := seg 0 i
    rw [zero_add] at hw
    exact hf ⟨t.length+1, by omega, by omega, p i, r, (mem_filter.mp e).2, edgeWord_walk hw⟩
  · intro i j hij hj z _ ei ej
    obtain ⟨t, hw, ht⟩ := seg (i+1) (j-(i+1))
    rw [Nat.add_sub_of_le (show i+1 ≤ j from hij), step i] at hw
    have hw' := edgeWord_append hw (DirectedEdgeWord.cons (mem_filter.mp ej).2 (.nil z))
    exact hm (p i) z ⟨hs' _, (mem_filter.mp ei).2, _, hw', by simp, by simp [ht]; omega⟩

/-- In particular, one-sided cancellation alone suffices. -/
theorem prefixCancellation_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (hc : CancelsDirectedPrefixes q D) :
    WeightedBinaryCH q D :=
  noArcAbsorption_weightedCH hn hq hf hc.noAbsorption

/-- In a group-labelled lift, a path of product g takes a sheet s to s*g.
Absence of positive closed lifts therefore excludes every arc absorption.
This applies in particular to labels in the group of the universal cover. -/
theorem acyclicGroupLift_weightedCH {G : Type*} [Group G] (a : Fin n × Fin n → G)
    (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (functorial : ∀ p r, ShortcutWordEq q D p r → (p.map a).prod = (r.map a).prod)
    (dag : ∀ x p, DirectedEdgeWord D x p x → p ≠ [] → ∀ s : G, s * (p.map a).prod ≠ s) :
    WeightedBinaryCH q D := by
  apply noArcAbsorption_weightedCH hn hq hf
  intro x y p _ w hp he
  apply dag y p w hp (a (x,y))
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
    (functorial _ _ he).symm

/-- Positive ordered lifting needs neither a right order nor a length ratio. -/
theorem positivePathFunctor_weightedCH {G : Type*} [Group G] [PartialOrder G]
    [MulLeftStrictMono G] {a : Fin n × Fin n → G} (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (ha : PositivePathFunctor q D a) :
    WeightedBinaryCH q D :=
  noArcAbsorption_weightedCH hn hq hf ha.noAbsorption

end OrderedPaths

/-! ## Scalar gluing through a sink gate (Pillar 20, Theorem 11) -/

section SinkGate

variable {n q : ℕ} {D : OrientedDigraph n}

private lemma gate_induced_row (T : Finset (Fin n))
    (h : WeightedBinaryCH q (binaryInduce D fun i => (T.equivFin.symm i).val))
    (a : Fin n → ℝ) (ha : ∀ v, 0 ≤ a v) :
    ∃ x ∈ T, a x + q * (∑ y ∈ T, if D.adj x y then a y else 0) ≤ ∑ y ∈ T, a y := by
  let e := T.equivFin.symm
  have reindex (f : Fin n → ℝ) : ∑ i, f (e i) = ∑ j ∈ T, f j := by
    rw [e.sum_comp (fun i : T => f i)]
    exact T.sum_attach f
  obtain ⟨i, hi⟩ := h (fun j => a (e j)) fun j => ha _
  refine ⟨e i, (e i).property, ?_⟩
  rw [OrientedDigraph.outNbrs, sum_filter] at hi
  dsimp only [binaryInduce] at hi
  rw [← reindex, ← reindex a]
  exact hi

/-- Every private vertex meeting the separator also hits its sink z. It is
enough to cover the exits of z by the private sets. No girth assumption is
needed for this gluing step. -/
theorem sinkGate_gluing_weightedCH {ι : Type*} [Fintype ι]
    (S : Finset (Fin n)) (z : Fin n) (U : ι → Finset (Fin n))
    (hz : z ∈ S) (hsep : ∀ i, Disjoint S (U i))
    (hdis : Set.PairwiseDisjoint (↑(univ : Finset ι) : Set ι) U)
    (hexit : D.outNbrs z ⊆ univ.biUnion U)
    (hrows : ∀ i, ∀ x ∈ U i, D.outNbrs x ⊆ S ∪ U i)
    (hgate : ∀ i, ∀ x ∈ U i, ∀ y ∈ S, D.adj x y = true → D.adj x z = true)
    (hpiece : ∀ i, WeightedBinaryCH q
      (binaryInduce D fun j => ((insert z (U i)).equivFin.symm j).val)) :
    WeightedBinaryCH q D := by
  classical
  intro w hw
  by_contra! bad
  let a (v : Fin n) := if v = z then ∑ y ∈ S, w y else w v
  have ha (v) : 0 ≤ a v := by
    unfold a
    split
    · exact sum_nonneg fun y _ => hw y
    · exact hw v
  have az : a z = ∑ y ∈ S, w y := ite_eq_left rfl
  have hp (i : ι) :
      (q : ℝ) * (∑ y ∈ U i, if D.adj z y then w y else 0) ≤ ∑ y ∈ U i, w y := by
    have hzu : z ∉ U i := disjoint_left.mp (hsep i) hz
    have au (v) (hv : v ∈ U i) : a v = w v :=
      ite_eq_right (fun e : v = z => hzu (e ▸ hv))
    obtain ⟨x, hx, hwin⟩ := gate_induced_row _ (hpiece i) a ha
    rw [sum_insert hzu, sum_insert hzu, az, sum_congr rfl au] at hwin
    have er : (∑ y ∈ U i, if D.adj x y then a y else 0) =
        ∑ y ∈ U i, if D.adj x y then w y else 0 :=
      sum_congr rfl fun y hy => by rw [au y hy]
    rw [er] at hwin
    rcases mem_insert.mp hx with rfl | hu
    · rw [az, D.irrefl] at hwin
      simpa using hwin
    have hS : (∑ y ∈ S, if D.adj x y then w y else 0) ≤
        if D.adj x z then ∑ y ∈ S, w y else 0 := by
      by_cases e : D.adj x z = true
      · rw [ite_eq_left e]
        exact sum_le_sum fun y _ => by split; exact le_rfl; exact hw _
      · rw [ite_eq_right e]
        exact le_of_eq (sum_eq_zero fun y hy => ite_eq_right fun f => e (hgate i x hu y hy f))
    have hm : (S ∪ U i).filter (fun y => D.adj x y = true) = D.outNbrs x := by
      ext y
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨hrows i x hu h, (mem_filter.mp h).2⟩⟩
    exfalso
    apply (bad x).not_ge
    rw [← hm, sum_filter, sum_union (hsep i), ← au x hu]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add hS le_rfl) (Nat.cast_nonneg q))) (hwin.trans ?_)
    rw [← sum_union (hsep i)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hw y
  let P := univ.biUnion U
  have hzP : z ∉ P := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (hsep i) hz hi
  have ht := sum_le_sum (s := univ) fun i _ => hp i
  rw [← mul_sum, ← sum_biUnion hdis, ← sum_biUnion hdis] at ht
  have hm : P.filter (fun y => D.adj z y = true) = D.outNbrs z := by
    ext y
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨hexit h, (mem_filter.mp h).2⟩⟩
  apply (bad z).not_ge
  rw [← hm, sum_filter]
  refine (add_le_add le_rfl ht).trans ?_
  rw [← sum_insert hzP]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hw y

end SinkGate

/-! ## Cyclic layers (Pillar 14, Theorems 8 and 9)

We use a finite argument in place of the infinite series in (17). Move
each diagonal atom to a second copy one layer later. A pair of successive
layers then has combined mass at least four times the minimum row mass.
-/

section CyclicLayers
open scoped Classical

variable {V : Type*} {R : V → V → Prop} {h q : ℕ}

private lemma layerWalk_join {k l : ℕ} {x y z : V}
    (a : voltageWalk R k x y) (b : voltageWalk R l y z) :
    voltageWalk R (k+l) x z := by
  induction k generalizing x with
  | zero => change x = y at a; subst x; simpa using b
  | succ k ih =>
    obtain ⟨u, e, t⟩ := a
    rw [Nat.succ_add]
    exact ⟨u, e, ih t⟩

private lemma layerWalk_advance {c : V → ZMod h} (step : ∀ x y, R x y → c y = c x + 1)
    {x y : V} {k : ℕ} (p : voltageWalk R k x y) : c y = c x + k := by
  induction k generalizing x with
  | zero => change x = y at p; subst y; simp
  | succ k ih =>
    obtain ⟨z, e, t⟩ := p
    rw [ih t, step x z e, Nat.cast_succ]
    abel

private lemma layerWalk_extend (hs : ∀ x, ∃ y, R x y) (x : V) (k : ℕ) :
    ∃ y, voltageWalk R k x y := by
  induction k generalizing x with
  | zero => exact ⟨x, rfl⟩
  | succ k ih =>
    obtain ⟨z, e⟩ := hs x
    obtain ⟨y, t⟩ := ih z
    exact ⟨y, z, e, t⟩

private lemma layer_pair_bound (S T : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    {d : ℝ} (hd : 0 < d) (hS : d ≤ ∑ x ∈ S, w x)
    (hr : ∀ x ∈ S, d ≤ ∑ y ∈ T, if R x y then w y else 0)
    (hc : ∀ y ∈ T, (∑ x ∈ S, if R x y then w x else 0) ≤ (∑ x ∈ S, w x) - d) :
    4*d ≤ (∑ x ∈ S, w x) + ∑ y ∈ T, w y := by
  let a := ∑ x ∈ S, w x
  let b := ∑ y ∈ T, w y
  have e : a*d ≤ (a-d)*b := by
    calc
      a*d = ∑ x ∈ S, w x * d := Finset.sum_mul _ _ _
      _ ≤ ∑ x ∈ S, w x * ∑ y ∈ T, if R x y then w y else 0 :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hr x hx) (hw x)
      _ = ∑ y ∈ T, (∑ x ∈ S, if R x y then w x else 0) * w y := by
        simp only [mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
        rw [sum_comm]
      _ ≤ ∑ y ∈ T, (a-d) * w y :=
        sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hc y hy) (hw y)
      _ = (a-d)*b := (Finset.mul_sum _ _ _).symm
  have hab : 0 < a + b := add_pos_of_pos_of_nonneg (hd.trans_le hS)
    (sum_nonneg fun y _ => hw y)
  change 4*d ≤ a+b
  apply le_of_mul_le_mul_right _ hab
  nlinarith only [e, sq_nonneg (a-b)]

private lemma layer_total [Fintype V] [Nonempty V] [NeZero h] (hh : 2 ≤ h)
    (hq : q < 2*h) (c : V → ZMod h) (step : ∀ x y, R x y → c y = c x + 1)
    (hf : h ≤ q → ∀ x, ¬ voltageWalk R h x x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) {d : ℝ} (hd : 0 < d)
    (hr : ∀ x, d ≤ ∑ y, if R x y then w y else 0) :
    ((q : ℝ)+1)*d ≤ ∑ x, w x := by
  let L (i : ZMod h) := univ.filter fun x => c x = i
  let W (i : ZMod h) := ∑ x ∈ L i, w x
  have total : ∑ i, W i = ∑ x, w x :=
    sum_fiberwise_of_maps_to (g := c) (fun _ _ => mem_univ _) w
  have hs (x) : ∃ y, R x y := by
    by_contra! hx
    have e := hr x
    simp [hx] at e
    exact hd.not_ge e
  have full (i : ZMod h) : (L i).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨y, p⟩ := layerWalk_extend hs x (i - c x).val
    refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [layerWalk_advance step p, ZMod.natCast_zmod_val]
    abel
  have outgoing (i : ZMod h) (x : V) (hx : x ∈ L i) :
      d ≤ ∑ y ∈ L (i+1), if R x y then w y else 0 := by
    apply (hr x).trans_eq
    symm
    refine sum_subset (subset_univ _) fun y _ hy => ite_eq_right fun e => ?_
    exact hy (mem_filter.mpr ⟨mem_univ _, by rw [step x y e, (mem_filter.mp hx).2]⟩)
  have floorW (i : ZMod h) : d ≤ W i := by
    obtain ⟨x, hx⟩ := full (i-1)
    have e := outgoing _ x hx
    rw [sub_add_cancel] at e
    exact e.trans (sum_le_sum fun y _ => by split; exact le_rfl; exact hw y)
  by_cases hl : h ≤ q
  · have pair (i : ZMod h) : 4*d ≤ W i + W (i+1) := by
      apply layer_pair_bound (L i) (L (i+1)) w hw hd (floorW i) (outgoing i)
      intro y hy
      obtain ⟨z, p⟩ := layerWalk_extend hs y (h-2)
      have hz : c z + 1 = i := by
        rw [layerWalk_advance step p, (mem_filter.mp hy).2, Nat.cast_sub hh,
          ZMod.natCast_self, Nat.cast_ofNat]
        ring
      have sub : univ.filter (fun x => R z x) ⊆ (L i).filter (fun x => ¬ R x y) := by
        intro x hx
        have a := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (step _ _ a).trans hz⟩, fun b => ?_⟩
        have t := layerWalk_join p (show voltageWalk R 2 z y from ⟨x, a, y, b, rfl⟩)
        rw [Nat.sub_add_cancel hh] at t
        exact hf hl y t
      have hsub := sum_le_sum_of_subset_of_nonneg sub (f := w) (fun x _ _ => hw x)
      rw [sum_filter] at hsub
      have eq := sum_filter_add_sum_filter_not (L i) (fun x => R x y) w
      rw [sum_filter] at eq
      exact le_sub_iff_add_le.mpr ((add_le_add le_rfl ((hr z).trans hsub)).trans_eq eq)
    have e := sum_le_sum (s := univ) fun i _ => pair i
    have shift : ∑ i, W (i+1) = ∑ i, W i :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod h)) W
    rw [sum_add_distrib, shift, total, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at e
    have hq' : (q : ℝ) + 1 ≤ 2*(h : ℝ) := by exact_mod_cast (show q+1 ≤ 2*h from hq)
    exact (mul_le_mul_of_nonneg_right hq' hd.le).trans (by linarith only [e])
  · have e := sum_le_sum (s := univ) fun i _ => floorW i
    rw [total, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at e
    have hq' : (q : ℝ) + 1 ≤ h := by exact_mod_cast (show q+1 ≤ h by omega)
    exact (mul_le_mul_of_nonneg_right hq' hd.le).trans e

/-- The delayed copy of x has phase one later than the original copy.
The number of ordinary edges traversed compensates for the change of delay. -/
private def layerDelay (R : V → V → Prop) (x y : V × Bool) : Prop :=
  ∃ k : ℕ, k + y.2.toNat = x.2.toNat + 1 ∧ voltageWalk R k x.1 y.1

private lemma layerDelay_walk {k : ℕ} {x y : V × Bool}
    (p : voltageWalk (layerDelay R) k x y) :
    ∃ l, l + y.2.toNat = x.2.toNat + k ∧ voltageWalk R l x.1 y.1 := by
  induction k generalizing x with
  | zero => change x = y at p; subst x; exact ⟨0, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨z, ⟨a, ha, u⟩, t⟩ := p
    obtain ⟨b, hb, v⟩ := ih t
    exact ⟨a+b, by omega, layerWalk_join u v⟩

private lemma layerDelay_rows [Fintype V] (hs : ∀ x, ∃ y, R x y)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℕ) {d : ℝ}
    (hr : ∀ x, d ≤ w x + q * (∑ y, if R x y then w y else 0)) :
    ∀ x, d ≤ ∑ y : V × Bool, if layerDelay R x y then
      (if y.2 then w y.1 else (q : ℝ) * w y.1) else 0 := by
  let u (y : V × Bool) := if y.2 then w y.1 else (q : ℝ) * w y.1
  have hu (y) : 0 ≤ u y := by
    unfold u
    split
    · exact hw _
    · exact mul_nonneg (Nat.cast_nonneg _) (hw _)
  have primary (x : V) : d ≤ ∑ y, if layerDelay R (x,false) y then u y else 0 := by
    apply (hr x).trans
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_add_distrib]
    apply add_le_add
    · have e : layerDelay R (x,false) (x,true) := ⟨0, rfl, rfl⟩
      apply le_trans _ (single_le_sum (f := fun y =>
        if layerDelay R (x,false) (y,true) then u (y,true) else 0)
        (fun y _ => by split; exact hu _; exact le_rfl) (mem_univ x))
      simp [e, u]
    · rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases e : R x y
      · have p : layerDelay R (x,false) (y,false) := ⟨1, rfl, y, e, rfl⟩
        rw [ite_eq_left e, ite_eq_left p]
        exact le_rfl
      · rw [ite_eq_right e, mul_zero]
        split
        · exact hu _
        · exact le_rfl
  rintro ⟨x, b⟩
  cases b
  · exact primary x
  · obtain ⟨z, e⟩ := hs x
    apply (primary z).trans
    refine sum_le_sum fun y _ => ?_
    by_cases p : layerDelay R (z,false) y
    · have p' : layerDelay R (x,true) y := by
        obtain ⟨l, hl, t⟩ := p
        change l + y.2.toNat = 0+1 at hl
        exact ⟨l+1, by change l+1+y.2.toNat = 1+1; omega, z, e, t⟩
      rw [ite_eq_left p, ite_eq_left p']
    · rw [ite_eq_right p]
      by_cases p' : layerDelay R (x,true) y
      · rw [ite_eq_left p']; exact hu _
      · simp only [ite_eq_right p', le_refl]

private lemma layered_relation_weighted [Fintype V] [Nonempty V] [NeZero h]
    (hh : 2 ≤ h) (hq : q < 2*h) (c : V → ZMod h)
    (step : ∀ x y, R x y → c y = c x + 1)
    (hf : h ≤ q → ∀ x, ¬ voltageWalk R h x x) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ x, w x + q * (∑ y, if R x y then w y else 0) ≤ ∑ y, w y := by
  by_contra! bad
  have hs (x) : ∃ y, R x y := by
    by_contra! hx
    have e := bad x
    simp [hx] at e
    exact e.not_ge (single_le_sum (f := w) (fun i _ => hw i) (mem_univ x))
  let f (x) := w x + q * (∑ y, if R x y then w y else 0)
  obtain ⟨r, _, hr⟩ := exists_min_image univ f univ_nonempty
  let u (y : V × Bool) := if y.2 then w y.1 else (q : ℝ) * w y.1
  let c' (y : V × Bool) := c y.1 + (y.2.toNat : ZMod h)
  have hu (y) : 0 ≤ u y := by
    unfold u
    split
    · exact hw _
    · exact mul_nonneg (Nat.cast_nonneg _) (hw _)
  have step' (x y) (p : layerDelay R x y) : c' y = c' x + 1 := by
    obtain ⟨k, e, t⟩ := p
    unfold c'
    rw [layerWalk_advance step t, add_assoc, ← Nat.cast_add, e, Nat.cast_add,
      Nat.cast_one, add_assoc]
  have hf' (he : h ≤ q) (x) (p : voltageWalk (layerDelay R) h x x) : False := by
    obtain ⟨l, hl, t⟩ := layerDelay_walk p
    rw [show l = h by omega] at t
    exact hf he _ t
  have hd : 0 < f r := (sum_nonneg (s := univ) fun i _ => hw i).trans_lt (bad r)
  have total := layer_total hh hq c' step' hf' u hu hd
    (layerDelay_rows hs w hw q (fun x => hr x (mem_univ x)))
  have eu : ∑ y, u y = ((q : ℝ)+1) * ∑ y, w y := by
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun i _ => by simp [u, add_mul, add_comm]
  rw [eu] at total
  exact (mul_lt_mul_of_pos_left (bad r) (show (0 : ℝ) < q+1 by positivity)).not_ge total

variable {n : ℕ} {D : OrientedDigraph n}

private lemma layer_lift_walk (rep : V → Fin n) (c : V → ZMod h) (b : ZMod h → ℕ)
    (step : ∀ x y, R x y → c y = c x + 1)
    (cost : ∀ x y, R x y → ∃ l, 1 ≤ l ∧ l ≤ 1 + b (c y) ∧ D.hasWalk l (rep x) (rep y))
    {k : ℕ} {x y : V} (p : voltageWalk R k x y) :
    ∃ m, k ≤ m ∧ m ≤ k + (∑ i ∈ range k, b (c x + 1 + i)) ∧
      D.hasWalk m (rep x) (rep y) := by
  induction k generalizing x with
  | zero =>
    change x = y at p
    subst x
    exact ⟨0, le_rfl, Nat.zero_le _, rfl⟩
  | succ k ih =>
    obtain ⟨z, e, t⟩ := p
    obtain ⟨l, hl, hl', u⟩ := cost x z e
    obtain ⟨m, hm, hm', v⟩ := ih t
    have shift : (∑ i ∈ range k, b (c x + 1 + ((i+1 : ℕ) : ZMod h))) =
        ∑ i ∈ range k, b (c z + 1 + i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [step _ _ e, Nat.cast_add, Nat.cast_one]
      congr 1
      abel
    refine ⟨l+m, by omega, ?_, binaryWalkAppend u v⟩
    rw [sum_range_succ', shift, Nat.cast_zero, add_zero, ← step _ _ e]
    omega

private lemma layer_budget [NeZero h] (b : ZMod h → ℕ) (u : ZMod h) :
    (∑ i ∈ range h, b (u+i)) = ∑ i, b i := by
  refine sum_bij (fun i _ => u + (i : ZMod h)) (fun _ _ => mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro i hi j hj he
    have e := congrArg ZMod.val (add_left_cancel he)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at e
  · intro z _
    refine ⟨(z-u).val, mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]
    abel

/-- Disjoint blocks, each with one representative. The phase of an arc
from a representative is the phase of the block in which it lands.
The path budget is needed only when a full turn fits in q steps. -/
theorem representativeBlocks_weightedCH [Fintype V] [Nonempty V] [NeZero h]
    (hq : 2 ≤ q) (hh : q < 2*h) (hf : ¬ D.hasDirectedCycleLe q)
    (rep : V → Fin n) (B : V → Finset (Fin n)) (c : V → ZMod h) (b : ZMod h → ℕ)
    (hown : ∀ x, rep x ∈ B x)
    (hdis : Set.PairwiseDisjoint (↑(univ : Finset V) : Set V) B)
    (hwalk : ∀ x, ∀ u ∈ B x, ∃ l ≤ b (c x), D.hasWalk l u (rep x))
    (hhead : ∀ x, ∀ u ∈ D.outNbrs (rep x), ∃ y, u ∈ B y ∧ c y = c x + 1)
    (hbudget : h ≤ q → h + ∑ i, b i ≤ q) :
    WeightedBinaryCH q D := by
  let A (x y : V) := c y = c x + 1 ∧ ∃ u ∈ B y, D.adj (rep x) u = true
  let : DecidableRel A := fun x y => Classical.propDecidable (A x y)
  have step (x y) (e : A x y) : c y = c x + 1 := e.1
  have cost (x y) (e : A x y) :
      ∃ l, 1 ≤ l ∧ l ≤ 1 + b (c y) ∧ D.hasWalk l (rep x) (rep y) := by
    obtain ⟨u, hu, a⟩ := e.2
    obtain ⟨k, hk, t⟩ := hwalk y u hu
    exact ⟨k+1, by omega, by omega, u, a, t⟩
  have noReturn (le : h ≤ q) (x) (p : voltageWalk A h x x) : False := by
    obtain ⟨m, hm, hm', t⟩ := layer_lift_walk rep c b step cost p
    rw [layer_budget] at hm'
    exact hf ⟨m, by omega, hm'.trans (hbudget le), rep x, t⟩
  intro w hw
  let a (x : V) := ∑ u ∈ B x, w u
  have ha (x) : 0 ≤ a x := sum_nonneg fun u _ => hw u
  obtain ⟨x, hx⟩ := layered_relation_weighted (by omega : 2 ≤ h) hh c step noReturn a ha
  have total : ∑ y, a y ≤ ∑ u, w u := by
    unfold a
    rw [← sum_biUnion hdis]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hw u
  let T := univ.filter (A x)
  have sub : D.outNbrs (rep x) ⊆ T.biUnion B := by
    intro u hu
    obtain ⟨y, hy, e⟩ := hhead x u hu
    exact mem_biUnion.mpr ⟨y, mem_filter.mpr
      ⟨mem_univ _, e, u, hy, (mem_filter.mp hu).2⟩, hy⟩
  have heads : (∑ u ∈ D.outNbrs (rep x), w u) ≤ ∑ y, if A x y then a y else 0 := by
    have hT : Set.PairwiseDisjoint (↑T : Set V) B := by
      intro i _ j _ hij
      exact hdis (mem_univ i) (mem_univ j) hij
    apply (sum_le_sum_of_subset_of_nonneg sub (f := w) (fun u _ _ => hw u)).trans_eq
    rw [sum_biUnion hT]
    exact sum_filter (A x) a
  exact ⟨rep x, (add_le_add (single_le_sum (f := w) (fun u _ => hw u) (hown x))
    (mul_le_mul_of_nonneg_left heads (Nat.cast_nonneg q))).trans (hx.trans total)⟩

/-- Short paths to representatives, with arbitrary rows outside the chosen
representatives and no global grading assumption on the original graph. -/
theorem shortPathsToRepresentatives_weightedCH [Fintype V] [Nonempty V] [NeZero h]
    (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (rep : V → Fin n) (B : V → Finset (Fin n)) (c : V → ZMod h) (b : ZMod h → ℕ)
    (hown : ∀ x, rep x ∈ B x)
    (hdis : Set.PairwiseDisjoint (↑(univ : Finset V) : Set V) B)
    (hwalk : ∀ x, ∀ u ∈ B x, ∃ l ≤ b (c x), D.hasWalk l u (rep x))
    (hhead : ∀ x, ∀ u ∈ D.outNbrs (rep x), ∃ y, u ∈ B y ∧ c y = c x + 1)
    (budget : h + ∑ i, b i ≤ q) (upper : q ≤ 2*h-1) :
    WeightedBinaryCH q D :=
  representativeBlocks_weightedCH hq (by omega) hf rep B c b
    hown hdis hwalk hhead (fun _ => budget)

/-- A cyclic grading of a nonempty terminal set suffices. -/
theorem cyclicLayers_terminal_weightedCH (hq : 2 ≤ q) (hh : q < 2*h)
    (hf : ¬ D.hasDirectedCycleLe q) (S : Finset (Fin n)) (hne : S.Nonempty)
    (c : Fin n → ZMod h)
    (hstep : ∀ x ∈ S, ∀ y ∈ D.outNbrs x, y ∈ S ∧ c y = c x + 1) :
    WeightedBinaryCH q D := by
  let : NeZero h := ⟨by omega⟩
  let : Nonempty S := hne.to_subtype
  apply representativeBlocks_weightedCH hq hh hf (fun x : S => x.val)
    (fun x => {x.val}) (fun x => c x.val) (fun _ => 0)
  · exact fun _ => mem_singleton_self _
  · intro x _ y _ hxy
    exact disjoint_left.mpr fun u hx hy => hxy (Subtype.ext
      ((mem_singleton.mp hx).symm.trans (mem_singleton.mp hy)))
  · intro x u hu
    exact ⟨0, le_rfl, mem_singleton.mp hu⟩
  · intro x u hu
    obtain ⟨hin, eq⟩ := hstep x.val x.property u hu
    exact ⟨⟨u, hin⟩, mem_singleton_self _, eq⟩
  · intro he
    simpa using he

/-- Pillar 14, Theorem 8, for all permitted periods, including h above q. -/
theorem cyclicLayers_weightedCH (hn : 0 < n) (hq : 2 ≤ q) (hh : q < 2*h)
    (hf : ¬ D.hasDirectedCycleLe q) (c : Fin n → ZMod h)
    (hstep : ∀ x y, D.adj x y = true → c y = c x + 1) : WeightedBinaryCH q D :=
  cyclicLayers_terminal_weightedCH hq hh hf univ ⟨⟨0, hn⟩, mem_univ _⟩ c
    fun x _ y hy => ⟨mem_univ _, hstep x y (mem_filter.mp hy).2⟩

end CyclicLayers


/-! ## The entropy estimate for the path tensor

If a weight exceeds one half, set it to one half and scale up the other
weights. Their gain pays for the loss at the exceptional coordinate
because its stationary mass is at most one third.
-/

section PathEntropy

open Real

private lemma path_odds_tangent {v a t : ℝ} (hv : 1 ≤ v) (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 3) (ht : 0 < t) (hc : a * t ≤ 1 / 2) :
    log t - log (v - a * t) ≤ -log (v - a) + v / (v - a) * (t - 1) := by
  let f (s : ℝ) := log s - log (v - a * s)
  let d (s : ℝ) := v / (s * (v - a * s))
  have der (s : ℝ) (hs : 0 < s) (hb : a * s ≤ 1 / 2) : HasDerivAt f (d s) s := by
    have he : 0 < v - a * s := by linarith
    have h₁ := (hasDerivAt_id' s).log hs.ne'
    have h₂ := (((hasDerivAt_id' s).const_mul a).const_sub v).log he.ne'
    have eq : d s = 1 / s - -(a * 1) / (v - a * s) := by
      rw [div_sub_div _ _ hs.ne' he.ne']
      unfold d
      congr 1
      ring
    rw [eq]
    exact h₁.sub h₂
  have mv (x y : ℝ) (hx : 0 < x) (hy : a * y ≤ 1 / 2) (hlt : x < y) :
      ∃ c ∈ Set.Ioo x y, d c = (f y - f x) / (y - x) := by
    have hd (s : ℝ) (hs : s ∈ Set.Icc x y) := der s (hx.trans_le hs.1)
      ((mul_le_mul_of_nonneg_left hs.2 ha).trans hy)
    exact exists_hasDerivAt_eq_slope f d hlt (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => hd s (Set.Ioo_subset_Icc_self hs))
  have hv' : 0 < v := by linarith
  have hva : 0 < v - a := by linarith
  have h1 : f 1 = -log (v - a) := by simp [f]
  change f t ≤ _
  rw [← h1]
  rcases lt_trichotomy t 1 with hl | he | hg
  · obtain ⟨s, ⟨hs, hs'⟩, hm⟩ := mv t 1 ht (by linarith) hl
    have hb : a * s ≤ a := by nlinarith
    have hp : 0 < s * (v - a * s) := mul_pos (ht.trans hs) (by linarith)
    have hle : s * (v - a * s) ≤ v - a := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs'.le) (show 0 ≤ v - a - a * s by linarith)]
    have hd : v / (v - a) ≤ d s := div_le_div_of_nonneg_left hv'.le hp hle
    rw [hm, le_div_iff₀ (by linarith : 0 < 1 - t)] at hd
    linarith
  · simp [he]
  · obtain ⟨s, ⟨hs, hs'⟩, hm⟩ := mv 1 t zero_lt_one hc hg
    have hb := (mul_le_mul_of_nonneg_left hs'.le ha).trans hc
    have hle : v - a ≤ s * (v - a * s) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (show 0 ≤ v - a - a * s by linarith)]
    have hd : d s ≤ v / (v - a) := div_le_div_of_nonneg_left hv'.le hva hle
    rw [hm, div_le_iff₀ (by linarith : 0 < t - 1)] at hd
    linarith

private noncomputable def pathOdds (v p w : ℝ) := p * (log w - log p - log (v - w))

private lemma path_odds_small {p w a v : ℝ} (hv : 1 ≤ v) (ha : a ≤ 1 / 3)
    (hp : 0 ≤ p) (hpa : p ≤ a) (hw : 0 ≤ w) (hs : 0 < p → 0 < w) (hc : w ≤ 1/2) :
    pathOdds v p w ≤ -p * log (v-a) + v / (v-a) * (w-p) := by
  have hva : 0 < v - a := by linarith
  rcases hp.eq_or_lt with he | hp'
  · subst p
    simpa [pathOdds] using mul_nonneg (div_nonneg (show 0 ≤ v by linarith) hva.le) hw
  have hw' := hs hp'
  let t := w / p
  have ht : 0 < t := div_pos hw' hp'
  have het : p * t = w := mul_div_cancel₀ _ hp'.ne'
  have ht' : log t = log w - log p := log_div hw'.ne' hp'.ne'
  have h : log t - log (v - w) ≤ -log (v-a) + v / (v-a) * (t-1) := by
    rcases le_total t 1 with h | h
    · have hc' : a * t ≤ 1/2 := by nlinarith
      have hu : w ≤ a * t := het.ge.trans (mul_le_mul_of_nonneg_right hpa ht.le)
      exact (sub_le_sub_left (log_le_log (by linarith : 0 < v - a*t)
        (sub_le_sub_left hu v)) _).trans (path_odds_tangent hv (hp.trans hpa) ha ht hc')
    · have hb := path_odds_tangent hv hp (hpa.trans ha) ht (het.le.trans hc)
      rw [het] at hb
      exact hb.trans (add_le_add (neg_le_neg (log_le_log hva (sub_le_sub_left hpa v)))
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by linarith) hva (sub_le_sub_left hpa v))
          (sub_nonneg.mpr h)))
  unfold pathOdds
  rw [← ht']
  refine (mul_le_mul_of_nonneg_left h hp).trans_eq ?_
  calc
    _ = -p * log (v-a) + v / (v-a) * (p*t-p) := by ring
    _ = _ := by rw [het]

variable {ι : Type*} [Fintype ι] {μ w : ι → ℝ} {a v : ℝ}

private lemma path_odds_sum_small (hv : 1 ≤ v) (ha : a ≤ 1 / 3)
    (hp : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1) (hpa : ∀ i, μ i ≤ a)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hs : ∀ i, 0 < μ i → 0 < w i) (hc : ∀ i, w i ≤ 1/2) :
    ∑ i, pathOdds v (μ i) (w i) ≤ -log (v-a) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    path_odds_small hv ha (hp i) (hpa i) (hw i) (hs i) (hc i)
  rw [sum_add_distrib, ← sum_mul, sum_neg_distrib, ← mul_sum, sum_sub_distrib, hm, hw1] at h
  simpa using h

private lemma path_weight_lt_one (hp : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1)
    (hpa : ∀ i, μ i ≤ a) (ha : a ≤ 1/3) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hs : ∀ i, 0 < μ i → 0 < w i) (r : ι) : w r < 1 := by
  classical
  have he : 0 < ∑ i ∈ univ.erase r, μ i := by
    rw [sum_erase_eq_sub (mem_univ r), hm]
    linarith [hpa r]
  obtain ⟨i, hi, hpi⟩ := (sum_pos_iff_of_nonneg (fun j _ => hp j)).mp he
  have h := (hs i hpi).trans_le (single_le_sum (f := w) (fun j _ => hw j) hi)
  rw [sum_erase_eq_sub (mem_univ r), hw1] at h
  linarith

private lemma path_heavy_log {x c : ℝ} (hv : 1 ≤ v) (hx : 1/2 < x) (hx' : x < 1)
    (hc : c * (1-x) = 1/2) (hc' : 1 ≤ c) :
    log x - log (v-x) ≤ log (1/2) - log (v-1/2) + 2 * log c := by
  have h₁ : 0 < v-x := by linarith
  have h₂ : 0 < v-1/2 := by linarith
  have hx0 : 0 < x := by linarith
  have hc0 : 0 < c := by linarith
  have h₃ : x / (v-x) ≤ (1/2) / (v-1/2) * c^2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h₁ h₂]
    have h4 : x ≤ c^2 * (1-x) := by
      have eq : c^2 * (1-x) = c/2 := by linear_combination c * hc
      rw [eq]
      apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-x)
      nlinarith [sq_nonneg (x-1/2)]
    have h5 : 2*x ≤ c^2 := by
      have hu := mul_le_mul_of_nonneg_left (show 1-x ≤ 1/2 by linarith) (sq_nonneg c)
      linarith only [h4, hu]
    linarith only [h4, mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h5)]
  have h := log_le_log (div_pos hx0 h₁) h₃
  rw [log_div hx0.ne' h₁.ne', log_mul (div_pos (by norm_num : (0:ℝ) < 1/2) h₂).ne' (pow_pos hc0 2).ne',
    log_div (by norm_num : (1:ℝ)/2 ≠ 0) h₂.ne', log_pow, Nat.cast_ofNat] at h
  exact h

/-- Pillar 25 (22). Zero coordinates contribute zero. Both arguments are laws. -/
theorem pathMass_entropy_concavity (hv : 1 ≤ v) (ha : a ≤ 1 / 3)
    (hp : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1) (hpa : ∀ i, μ i ≤ a)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hs : ∀ i, 0 < μ i → 0 < w i) :
    ∑ i, μ i * log (w i / (μ i * (v - w i))) ≤ -log (v-a) := by
  classical
  have hwlt := path_weight_lt_one hp hm hpa ha hw hw1 hs
  have odds (i : ι) : μ i * log (w i / (μ i * (v - w i))) = pathOdds v (μ i) (w i) := by
    rcases (hp i).eq_or_lt with hi | hi
    · simp [pathOdds, ← hi]
    have hvi : 0 < v - w i := by linarith [hwlt i]
    unfold pathOdds
    rw [log_div (hs i hi).ne' (mul_pos hi hvi).ne', log_mul hi.ne' hvi.ne', ← sub_sub]
  simp_rw [odds]
  by_cases h : ∀ i, w i ≤ 1/2
  · exact path_odds_sum_small hv ha hp hm hpa hw hw1 hs h
  push Not at h
  obtain ⟨r, hr⟩ := h
  let c := (1/2) / (1-w r)
  have hd : 0 < 1-w r := sub_pos.mpr (hwlt r)
  have hc : c * (1-w r) = 1/2 := div_mul_cancel₀ _ hd.ne'
  have hc' : 1 ≤ c := (one_le_div hd).mpr (by linarith)
  have hc0 : 0 < c := zero_lt_one.trans_le hc'
  let u (i : ι) := if i = r then (1:ℝ)/2 else c*w i
  have hu (i) : 0 ≤ u i := by
    unfold u
    split
    · norm_num
    · exact mul_nonneg hc0.le (hw i)
  have hus (i) (hi : 0 < μ i) : 0 < u i := by
    unfold u
    split
    · norm_num
    · exact mul_pos hc0 (hs i hi)
  have hur : u r = 1/2 := by simp [u]
  have hue : ∑ i ∈ univ.erase r, u i = 1/2 := by
    calc
      _ = ∑ i ∈ univ.erase r, c * w i := sum_congr rfl fun i hi =>
        ite_eq_right (mem_erase.mp hi).1
      _ = _ := by rw [← mul_sum, sum_erase_eq_sub (mem_univ r), hw1, hc]
  have hu1 : ∑ i, u i = 1 := by
    rw [← add_sum_erase _ u (mem_univ r), hur, hue]
    norm_num
  have hub (i) : u i ≤ 1/2 := by
    by_cases hi : i = r
    · rw [hi, hur]
    exact (single_le_sum (f := u) (fun j _ => hu j)
      (mem_erase.mpr ⟨hi, mem_univ i⟩)).trans_eq hue
  have gain : ∑ i ∈ univ.erase r, (pathOdds v (μ i) (w i) + μ i * log c) ≤
      ∑ i ∈ univ.erase r, pathOdds v (μ i) (u i) := by
    apply sum_le_sum
    intro i hi
    rcases (hp i).eq_or_lt with he | he
    · simp [pathOdds, ← he]
    have hui : u i = c * w i := ite_eq_right (mem_erase.mp hi).1
    have hle : w i ≤ u i := by rw [hui]; exact le_mul_of_one_le_left (hw i) hc'
    have hlog := log_le_log (by linarith [hub i] : 0 < v - u i) (sub_le_sub_left hle v)
    unfold pathOdds
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ he.le
    rw [hui, log_mul hc0.ne' (hs i he).ne']
    rw [hui] at hlog
    linarith
  rw [sum_add_distrib, ← sum_mul, sum_erase_eq_sub (f := μ) (mem_univ r), hm] at gain
  have loss : pathOdds v (μ r) (w r) ≤ pathOdds v (μ r) (u r) + 2 * μ r * log c := by
    rw [hur]
    unfold pathOdds
    linarith [mul_le_mul_of_nonneg_left (path_heavy_log hv hr (hwlt r) hc hc') (hp r)]
  refine le_trans ?_ (path_odds_sum_small hv ha hp hm hpa hu hu1 hus hub)
  rw [← add_sum_erase _ (fun i => pathOdds v (μ i) (w i)) (mem_univ r),
      ← add_sum_erase _ (fun i => pathOdds v (μ i) (u i)) (mem_univ r)]
  linarith [mul_le_mul_of_nonneg_right (show 2 * μ r ≤ 1 - μ r by linarith [hpa r])
    (log_nonneg hc')]

end PathEntropy

/-! ## Open walks of arbitrary order

The cycle polytope is used in its flow formulation. A probability is
admissible if it is both marginals of a unit flow supported on the arcs.
The atom bound is proved directly by counting successive hitting events.
-/

section PathMass

open Real

variable {n q g h : ℕ} {D : OrientedDigraph n} {μ w : Fin n → ℝ}

def PathProbability (p : Fin n → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Extended formulation by normalized nonnegative circulations. -/
def PathCycleLaw (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  PathProbability p ∧ ∃ F : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ F i j) ∧
    (∀ i j, D.adj i j ≠ true → F i j = 0) ∧
    (∀ i, ∑ j, F i j = p i) ∧ ∀ j, ∑ i, F i j = p j

/-- A simple cycle is a permutation on a nonempty subset with one orbit.
The values of the successor map off that subset are immaterial. -/
structure PathSimpleCycle (D : OrientedDigraph n) (S : Finset (Fin n))
    (s : Fin n → Fin n) : Prop where
  nonempty : S.Nonempty
  perm : S.image s = S
  edge : ∀ i ∈ S, D.adj i (s i) = true
  orbit : ∀ i ∈ S, ∀ j ∈ S, ∃ k : ℕ, s^[k] i = j

noncomputable def uniformPathCycle (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then 1 / (S.card : ℝ) else 0

def pathCycleGenerators (D : OrientedDigraph n) : Set (Fin n → ℝ) :=
  {p | ∃ S s, PathSimpleCycle D S s ∧ p = uniformPathCycle S}

private noncomputable def cycleCurrent (S : Finset (Fin n)) (s : Fin n → Fin n)
    (c : ℝ) (i j : Fin n) : ℝ := if i ∈ S then (if s i = j then c else 0) else 0

private lemma cycle_current_sums {S : Finset (Fin n)} {s : Fin n → Fin n}
    (h : PathSimpleCycle D S s) (c : ℝ) (i : Fin n) :
    (∑ j, cycleCurrent S s c i j) = (if i ∈ S then c else 0) ∧
    (∑ j, cycleCurrent S s c j i) = (if i ∈ S then c else 0) := by
  constructor
  · by_cases hi : i ∈ S <;> simp [cycleCurrent, hi]
  · have hi : Set.InjOn s (↑S : Set (Fin n)) :=
      card_image_iff.mp (congrArg Finset.card h.perm)
    calc
      _ = ∑ j ∈ S, if s j = i then c else 0 := by
        have eq : univ.filter (fun j => j ∈ S) = S := by ext; simp
        unfold cycleCurrent
        rw [← sum_filter, eq]
      _ = ∑ j ∈ S.image s, if j = i then c else 0 :=
        (sum_image (f := fun j => if j = i then c else 0) hi).symm
      _ = _ := by rw [h.perm]; simp

private lemma uniform_cycle_prob {S : Finset (Fin n)} (hne : S.Nonempty) :
    PathProbability (uniformPathCycle S) := by
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  constructor
  · intro i
    unfold uniformPathCycle
    split <;> positivity
  · change (∑ i, if i ∈ S then 1 / (S.card : ℝ) else 0) = 1
    rw [← sum_filter]
    have eq : univ.filter (fun j => j ∈ S) = S := by ext; simp
    rw [eq, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']

private lemma path_cycle_generator_law {p : Fin n → ℝ} (hp : p ∈ pathCycleGenerators D) :
    PathCycleLaw D p := by
  obtain ⟨S, s, hc, rfl⟩ := hp
  refine ⟨uniform_cycle_prob hc.nonempty, cycleCurrent S s (1 / (S.card : ℝ)), ?_, ?_,
    fun i => (cycle_current_sums hc _ i).1, fun j => (cycle_current_sums hc _ j).2⟩
  · intro i j
    unfold cycleCurrent
    split_ifs <;> positivity
  · intro i j hij
    unfold cycleCurrent
    split_ifs with hi hs
    · exact (hij (hs ▸ hc.edge i hi)).elim
    · rfl
    · rfl

private lemma path_cycle_laws_convex (D : OrientedDigraph n) :
    Convex ℝ {p | PathCycleLaw D p} := by
  rintro p ⟨⟨hp, hp1⟩, F, hn, he, hr, hc⟩ u ⟨⟨hu, hu1⟩, G, gn, ge, gr, gc⟩ a b ha hb hab
  refine ⟨⟨fun i => add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hu i)), ?_⟩,
    (fun i j => a * F i j + b * G i j),
    fun i j => add_nonneg (mul_nonneg ha (hn i j)) (mul_nonneg hb (gn i j)), ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hp1, hu1, mul_one, hab]
  · intro i j hij
    simp only [he i j hij, ge i j hij, mul_zero, add_zero]
  · intro i
    simp only [sum_add_distrib, ← mul_sum, hr, gr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · intro j
    simp only [sum_add_distrib, ← mul_sum, hc, gc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma positive_flow_cycle (F : Fin n → Fin n → ℝ)
    (hn : ∀ i j, 0 ≤ F i j) (he : ∀ i j, D.adj i j ≠ true → F i j = 0)
    (bal : ∀ i, ∑ j, F j i = ∑ j, F i j) (ht : 0 < ∑ i, ∑ j, F i j) :
    ∃ S s, PathSimpleCycle D S s ∧ ∀ i ∈ S, 0 < F i (s i) := by
  classical
  let T := univ.filter fun i => 0 < ∑ j, F i j
  have tn : T.Nonempty := by
    obtain ⟨i, hi, h⟩ := (sum_pos_iff_of_nonneg (fun i _ =>
      sum_nonneg (fun j _ => hn i j))).mp ht
    exact ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
  have step (i) : ∃ j, i ∈ T → j ∈ T ∧ 0 < F i j := by
    by_cases hi : i ∈ T
    · obtain ⟨j, hj, hp⟩ := (sum_pos_iff_of_nonneg (fun j _ => hn i j)).mp (mem_filter.mp hi).2
      refine ⟨j, fun _ => ⟨mem_filter.mpr ⟨hj, ?_⟩, hp⟩⟩
      rw [← bal j]
      exact hp.trans_le (single_le_sum (f := fun k => F k j)
        (fun k _ => hn k j) (mem_univ i))
    · exact ⟨i, fun h => (hi h).elim⟩
  choose s hs using step
  let closed (S : Finset (Fin n)) := S.Nonempty ∧ ∀ i ∈ S, s i ∈ S
  have tmem : T ∈ T.powerset.filter closed :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), tn, fun i hi => (hs i hi).1⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image (T.powerset.filter closed) Finset.card ⟨T, tmem⟩
  obtain ⟨hsub, hne, hcl⟩ := mem_filter.mp hS
  have sub : S ⊆ T := mem_powerset.mp hsub
  have minimal (U : Finset (Fin n)) (hu : U ⊆ S) (hu' : closed U) : U = S :=
    eq_of_subset_of_card_le hu (hmin U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans sub), hu'⟩))
  have pos (i) (hi : i ∈ S) := (hs i (sub hi)).2
  refine ⟨S, s, ⟨hne, ?_, fun i hi => ?_, ?_⟩, pos⟩
  · have h₀ : S.image s ⊆ S := by
      rintro _ hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact hcl i hi
    exact minimal _ h₀ ⟨hne.image s, fun _ hx => mem_image_of_mem s (h₀ hx)⟩
  · by_contra h
    exact (pos i hi).ne' (he _ _ h)
  · intro i hi j hj
    let U := S.filter fun y => ∃ k : ℕ, s^[k] i = y
    have hU : U = S := by
      apply minimal _ (filter_subset _ _)
      refine ⟨⟨i, mem_filter.mpr ⟨hi, 0, rfl⟩⟩, ?_⟩
      intro y hy
      obtain ⟨hys, k, rfl⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hcl _ hys, k+1, Function.iterate_succ_apply' s k i⟩
    exact (mem_filter.mp (show j ∈ U by rw [hU]; exact hj)).2

private noncomputable def pathFlowSupport (F : Fin n → Fin n → ℝ) :=
  univ.filter fun e : Fin n × Fin n => 0 < F e.1 e.2

private lemma path_flow_reduction (F : Fin n → Fin n → ℝ)
    (hn : ∀ i j, 0 ≤ F i j) (he : ∀ i j, D.adj i j ≠ true → F i j = 0)
    (bal : ∀ i, ∑ j, F j i = ∑ j, F i j) (ht : 0 < ∑ i, ∑ j, F i j) :
    ∃ (G : Fin n → Fin n → ℝ) (p : Fin n → ℝ) (u : ℝ),
      p ∈ pathCycleGenerators D ∧ 0 < u ∧ pathFlowSupport G ⊂ pathFlowSupport F ∧
      (∀ i j, 0 ≤ G i j) ∧ (∀ i j, D.adj i j ≠ true → G i j = 0) ∧
      (∀ i, ∑ j, G j i = ∑ j, G i j) ∧
      ∀ i, (∑ j, F i j) = u * p i + ∑ j, G i j := by
  obtain ⟨S, s, hcy, pos⟩ := positive_flow_cycle F hn he bal ht
  obtain ⟨r, hr, hmin⟩ := exists_min_image S (fun i => F i (s i)) hcy.nonempty
  let c := F r (s r)
  have hc : 0 < c := pos r hr
  let G (i j) := F i j - cycleCurrent S s c i j
  have bound (i j) : 0 ≤ G i j ∧ G i j ≤ F i j := by
    unfold G cycleCurrent
    split_ifs with hi hij
    · subst j
      exact ⟨sub_nonneg.mpr (hmin i hi), sub_le_self _ hc.le⟩
    · rw [sub_zero]
      exact ⟨hn i j, le_rfl⟩
    · rw [sub_zero]
      exact ⟨hn i j, le_rfl⟩
  have hS : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hcy.nonempty
  refine ⟨G, uniformPathCycle S, S.card * c, ⟨S, s, hcy, rfl⟩, mul_pos hS hc,
    ?_, fun i j => (bound i j).1, ?_, ?_, ?_⟩
  · constructor
    · intro e h
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.trans_le (bound e.1 e.2).2⟩
    · intro sub
      have h : (r, s r) ∈ pathFlowSupport F := mem_filter.mpr ⟨mem_univ _, hc⟩
      have bad : 0 < G r (s r) := (mem_filter.mp (sub h)).2
      simp [G, cycleCurrent, hr, c] at bad
  · intro i j hij
    exact le_antisymm ((bound i j).2.trans_eq (he i j hij)) (bound i j).1
  · intro i
    unfold G
    rw [sum_sub_distrib, sum_sub_distrib, bal, (cycle_current_sums hcy c i).1,
      (cycle_current_sums hcy c i).2]
  · intro i
    unfold G
    rw [sum_sub_distrib, (cycle_current_sums hcy c i).1]
    have eq : (S.card : ℝ) * c * uniformPathCycle S i = if i ∈ S then c else 0 := by
      unfold uniformPathCycle
      split
      · rw [mul_comm _ c, mul_assoc, mul_div_cancel₀ _ hS.ne', mul_one]
      · rw [mul_zero]
    rw [eq, add_comm, sub_add_cancel]

private lemma path_flow_decomposition (D : OrientedDigraph n) (k : ℕ)
    (F : Fin n → Fin n → ℝ) (hk : (pathFlowSupport F).card = k)
    (hn : ∀ i j, 0 ≤ F i j) (he : ∀ i j, D.adj i j ≠ true → F i j = 0)
    (bal : ∀ i, ∑ j, F j i = ∑ j, F i j) (ht : 0 < ∑ i, ∑ j, F i j) :
    ∃ p ∈ convexHull ℝ (pathCycleGenerators D),
      ∀ i, (∑ j, F i j) = (∑ l, ∑ j, F l j) * p i := by
  induction k using Nat.strongRecOn generalizing F with
  | ind k ih =>
    obtain ⟨G, p, u, hp, hu, hsub, gn, ge, gb, row⟩ := path_flow_reduction F hn he bal ht
    have hmem := subset_convexHull ℝ (pathCycleGenerators D) hp
    let t := ∑ i, ∑ j, F i j
    let b := ∑ i, ∑ j, G i j
    have tot : t = u + b := by
      calc
        _ = ∑ i, (u * p i + ∑ j, G i j) := sum_congr rfl fun i _ => row i
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, (path_cycle_generator_law hp).1.2, mul_one]
    have nn (i) : 0 ≤ ∑ j, G i j := sum_nonneg fun j _ => gn i j
    have hb : 0 ≤ b := sum_nonneg fun i _ => nn i
    have residual : ∃ z ∈ convexHull ℝ (pathCycleGenerators D), ∀ i, (∑ j, G i j) = b * z i := by
      rcases hb.eq_or_lt with h0 | hpos
      · refine ⟨p, hmem, fun i => ?_⟩
        rw [← h0, zero_mul]
        exact le_antisymm ((single_le_sum (f := fun l => ∑ j, G l j)
          (fun j _ => nn j) (mem_univ i)).trans_eq h0.symm) (nn i)
      · exact ih _ ((card_lt_card hsub).trans_eq hk) G rfl gn ge gb hpos
    obtain ⟨z, hz, hz'⟩ := residual
    have coeff : u/t + b/t = 1 := by rw [← add_div, ← tot, div_self ht.ne']
    refine ⟨(u/t) • p + (b/t) • z, (convex_convexHull ℝ _) hmem hz
      (div_nonneg hu.le ht.le) (div_nonneg hb ht.le) coeff, ?_⟩
    intro i
    change (∑ j, F i j) = t * (u/t * p i + b/t * z i)
    rw [row i, hz' i, mul_add, ← mul_assoc t, mul_div_cancel₀ _ ht.ne',
      ← mul_assoc t, mul_div_cancel₀ _ ht.ne']

/-- The balanced-flow formulation gives exactly the convex hull of the
uniform laws on directed simple cycles, even when the graph has no cycles. -/
theorem pathCycleLaw_iff_cycleHull :
    PathCycleLaw D μ ↔ μ ∈ convexHull ℝ (pathCycleGenerators D) := by
  constructor
  · rintro ⟨hp, F, hn, he, hr, hc⟩
    have ht : (∑ i, ∑ j, F i j) = 1 := by simp only [hr, hp.2]
    obtain ⟨p, hmem, hrep⟩ := path_flow_decomposition D _ F rfl hn he
      (fun i => (hc i).trans (hr i).symm) (by rw [ht]; exact zero_lt_one)
    have eq : μ = p := funext fun i => by simpa only [hr, hp.2, one_mul] using hrep i
    rwa [eq]
  · intro h
    exact convexHull_min (fun _ hp => path_cycle_generator_law hp) (path_cycle_laws_convex D) h

/-- The contraction of the path tensor in its last h slots. -/
noncomputable def pathTailMass (D : OrientedDigraph n) (p : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0, _ => 1
  | h+1, i => ∑ j ∈ D.outNbrs i, p j * pathTailMass D p h j

/-- Probability of a directed walk in h+1 independent samples, with repeats allowed. -/
noncomputable def pathTensorMass (D : OrientedDigraph n) (h : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ i, p i * pathTailMass D p h i

noncomputable def pathLambda (D : OrientedDigraph n) (h : ℕ) : ℝ :=
  sSup (pathTensorMass D h '' {p | PathProbability p})

noncomputable def pathCycleLambda (D : OrientedDigraph n) (h : ℕ) : ℝ :=
  sSup (pathTensorMass D h '' {p | PathCycleLaw D p})

private lemma path_mass_bdd (D : OrientedDigraph n) (h : ℕ) :
    BddAbove (pathTensorMass D h '' {p | PathProbability p}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, ⟨hp, hm⟩, rfl⟩
  have tail (k : ℕ) (i : Fin n) : pathTailMass D p k i ≤ 1 := by
    induction k generalizing i with
    | zero => exact le_rfl
    | succ k ih =>
      rw [pathTailMass]
      calc
        _ ≤ ∑ j ∈ D.outNbrs i, p j :=
          sum_le_sum fun j _ => mul_le_of_le_one_right (hp j) (ih j)
        _ ≤ ∑ j, p j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp j)
        _ = 1 := hm
  exact (sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (tail h i)).trans_eq hm

private lemma path_mass_bounds (hc : PathCycleLaw D μ) (h : ℕ) :
    pathTensorMass D h μ ≤ pathCycleLambda D h ∧ pathCycleLambda D h ≤ pathLambda D h := by
  have sub : pathTensorMass D h '' {p | PathCycleLaw D p} ⊆
      pathTensorMass D h '' {p | PathProbability p} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp.1, rfl⟩
  have mem : pathTensorMass D h μ ∈ pathTensorMass D h '' {p | PathCycleLaw D p} :=
    ⟨μ, hc, rfl⟩
  exact ⟨le_csSup ((path_mass_bdd D h).mono sub) mem,
    csSup_le_csSup (path_mass_bdd D h) ⟨_, mem⟩ sub⟩

/-- No positive return before g implies the sharp atom cap for every balanced law. -/
theorem pathCycleLaw_atom_cap (hc : PathCycleLaw D μ) (hg : 0 < g)
    (hf : ¬ D.hasDirectedCycleLe (g-1)) (r : Fin n) : μ r ≤ 1 / (g : ℝ) := by
  classical
  obtain ⟨⟨hp, hm⟩, F, hn, he, hr, hcol⟩ := hc
  let B (k : ℕ) (i : Fin n) := ∃ d < k, D.hasWalk d i r
  let R (k : ℕ) (i : Fin n) : ℝ := if B k i then 1 else 0
  have step (k : ℕ) (hk : k < g) (i : Fin n) :
      (if i = r then μ i else 0) + ∑ j, F i j * R k j ≤ μ i * R (k+1) i := by
    by_cases hi : i = r
    · subst i
      have hb : B (k+1) r := ⟨0, Nat.succ_pos _, rfl⟩
      have hz (j) : F r j * R k j = 0 := by
        by_cases e : D.adj r j = true
        · have hb' : ¬ B k j := by
            rintro ⟨d, hd, hw⟩
            exact hf ⟨d+1, by omega, by omega, r, j, e, hw⟩
          simp [R, hb']
        · rw [he r j e, zero_mul]
      rw [sum_eq_zero (fun j _ => hz j)]
      simp [R, hb]
    rw [ite_eq_right hi, zero_add, ← hr i, sum_mul]
    refine sum_le_sum fun j _ => ?_
    by_cases e : D.adj i j = true
    · apply mul_le_mul_of_nonneg_left _ (hn i j)
      by_cases hj : B k j
      · obtain ⟨d, hd, hw⟩ := hj
        have hb : B (k+1) i := ⟨d+1, by omega, j, e, hw⟩
        unfold R
        rw [ite_eq_left hb]
        split <;> norm_num
      · unfold R
        rw [ite_eq_right hj]
        split <;> norm_num
    · rw [he _ _ e, zero_mul, zero_mul]
  have grow (k : ℕ) (hk : k ≤ g) : (k : ℝ) * μ r ≤ ∑ i, μ i * R k i := by
    induction k with
    | zero => simp [R, B]
    | succ k ih =>
      have hh := sum_le_sum (s := univ) (fun i _ => step k (by omega) i)
      rw [sum_add_distrib, sum_comm (f := fun i j => F i j * R k j)] at hh
      simp only [← sum_mul, hcol, sum_ite_eq', mem_univ, ↓reduceIte] at hh
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [ih (by omega)]
  rw [le_div_iff₀ (by exact_mod_cast hg : 0 < (g : ℝ)), mul_comm]
  refine (grow g le_rfl).trans ((sum_le_sum fun i _ =>
    mul_le_of_le_one_right (hp i) (show R g i ≤ 1 by unfold R; split <;> norm_num)).trans_eq hm)

private lemma path_exp_average {p : Fin n → ℝ} (hp : PathProbability p) (z : Fin n → ℝ) :
    exp (∑ i, p i * z i) ≤ ∑ i, p i * exp (z i) := by
  simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
    (t := univ) (w := p) (p := z) (fun i _ => hp.1 i) hp.2 (fun i _ => Set.mem_univ (z i))

private lemma path_tail_nonneg (hp : PathProbability μ) (D : OrientedDigraph n)
    (k : ℕ) (i : Fin n) : 0 ≤ pathTailMass D μ k i := by
  induction k generalizing i with
  | zero => exact zero_le_one
  | succ k ih =>
    rw [pathTailMass]
    exact sum_nonneg fun j _ => mul_nonneg (hp.1 j) (ih j)

private lemma path_stationary_sum {K : Fin n → Fin n → ℝ}
    (ht : ∀ j, ∑ i, μ i * K i j = μ j) (z : Fin n → ℝ) :
    ∑ i, μ i * (∑ j, K i j * z j) = ∑ j, μ j * z j := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, ht]

/-- Recursion with a conditional logarithmic lower bound at each step. -/
private lemma path_jensen_step {K : Fin n → Fin n → ℝ} {y : Fin n → ℝ}
    (hp : PathProbability μ) (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 < y i)
    (hk : ∀ i j, K i j = if D.adj i j = true then w j / y i else 0)
    (hr : ∀ i, PathProbability (K i)) (ht : ∀ j, ∑ i, μ i * K i j = μ j)
    (f : Fin n → ℝ) (k : ℕ)
    (ih : ∀ j, 0 < μ j → exp (f j) ≤ pathTailMass D μ k j)
    (i : Fin n) (hi : 0 < μ i) :
    exp (log (y i) + ∑ j, K i j * (log (μ j) - log (w j) + f j)) ≤
      pathTailMass D μ (k+1) i := by
  rw [exp_add, exp_log (hy i), pathTailMass, OrientedDigraph.outNbrs, sum_filter]
  refine (mul_le_mul_of_nonneg_left (path_exp_average (hr i)
    (fun j => log (μ j) - log (w j) + f j)) (hy i).le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases e : D.adj i j = true
  · rw [ite_eq_left e]
    rcases (hw j).eq_or_lt with hj | hj
    · rw [hk, ite_eq_left e, ← hj, zero_div, zero_mul, mul_zero]
      exact mul_nonneg (hp.1 j) (path_tail_nonneg hp D k j)
    have hpj : 0 < μ j := by
      have hkj : 0 < K i j := by rw [hk, ite_eq_left e]; exact div_pos hj (hy i)
      rw [← ht j]
      exact (mul_pos hi hkj).trans_le (single_le_sum (f := fun l => μ l * K l j)
        (fun l _ => mul_nonneg (hp.1 l) ((hr l).1 j)) (mem_univ i))
    rw [hk, ite_eq_left e, exp_add, exp_sub, exp_log hpj, exp_log hj]
    calc
      _ = μ j * exp (f j) := by
        have hyi := hy i
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih j hpj) hpj.le
  · rw [hk, ite_eq_right e, ite_eq_right e, zero_mul, mul_zero]

private noncomputable def pathLogRec (K : Fin n → Fin n → ℝ) (μ w y : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0, _ => 0
  | k+1, i => log (y i) + ∑ j, K i j * (log (μ j) - log (w j) + pathLogRec K μ w y k j)

private lemma path_log_rec_total {K : Fin n → Fin n → ℝ} (ht : ∀ j, ∑ i, μ i * K i j = μ j)
    (w y : Fin n → ℝ) (k : ℕ) :
    ∑ i, μ i * pathLogRec K μ w y k i =
      (k : ℝ) * ∑ j, μ j * (log (y j) + (log (μ j) - log (w j))) := by
  induction k with
  | zero => simp [pathLogRec]
  | succ k ih =>
    simp only [pathLogRec, mul_add, sum_add_distrib, Nat.cast_succ]
    have h₁ := path_stationary_sum ht (fun j => log (μ j) - log (w j))
    have h₂ := path_stationary_sum ht (pathLogRec K μ w y k)
    rw [h₁, h₂, ih]
    simp only [mul_add, sum_add_distrib]
    ring

private lemma path_stationary_lower {K : Fin n → Fin n → ℝ} {y : Fin n → ℝ} {b : ℝ}
    (hp : PathProbability μ) (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 < y i)
    (hk : ∀ i j, K i j = if D.adj i j = true then w j / y i else 0)
    (hr : ∀ i, PathProbability (K i)) (ht : ∀ j, ∑ i, μ i * K i j = μ j)
    (hb : 0 < b) (hl : log b ≤ ∑ i, μ i * (log (y i) + (log (μ i) - log (w i))))
    (h : ℕ) : b ^ h ≤ pathTensorMass D h μ := by
  have lower (k : ℕ) (i : Fin n) (hi : 0 < μ i) :
      exp (pathLogRec K μ w y k i) ≤ pathTailMass D μ k i := by
    induction k generalizing i with
    | zero => simp [pathLogRec, pathTailMass]
    | succ k ih =>
      exact path_jensen_step hp hw hy hk hr ht (pathLogRec K μ w y k) k ih i hi
  calc
    _ = exp ((h : ℝ) * log b) := by rw [exp_nat_mul, exp_log hb]
    _ ≤ exp (∑ i, μ i * pathLogRec K μ w y h i) := by
      rw [path_log_rec_total ht]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))
    _ ≤ ∑ i, μ i * exp (pathLogRec K μ w y h i) := path_exp_average hp _
    _ ≤ _ := by
      unfold pathTensorMass
      refine sum_le_sum fun i _ => ?_
      rcases (hp.1 i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (lower h i hi) hi.le

private lemma path_entropy_floor {y : Fin n → ℝ} {v a : ℝ}
    (hp : PathProbability μ) (hw : PathProbability w) (hs : ∀ i, 0 < μ i → 0 < w i)
    (ha : a ≤ 1/3) (hc : ∀ i, μ i ≤ a) (hv : 1 ≤ v) (hq : 0 < (q : ℝ))
    (hy : ∀ i, 0 < y i) (hf : ∀ i, v - w i ≤ (q : ℝ) * y i) :
    log ((v-a) / q) ≤ ∑ i, μ i * (log (y i) + (log (μ i) - log (w i))) := by
  have ent := pathMass_entropy_concavity hv ha hp.1 hp.2 hc hw.1 hw.2 hs
  have each (i) : -μ i * log (q : ℝ) ≤
      μ i * (log (y i) + (log (μ i) - log (w i))) +
      μ i * log (w i / (μ i * (v - w i))) := by
    rcases (hp.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    have hd : 0 < v - w i := by
      linarith [path_weight_lt_one hp.1 hp.2 hc ha hw.1 hw.2 hs i]
    have hf' := log_le_log hd (hf i)
    rw [log_mul hq.ne' (hy i).ne'] at hf'
    rw [log_div (hs i hi).ne' (mul_pos hi hd).ne', log_mul hi.ne' hd.ne']
    linarith [mul_le_mul_of_nonneg_left hf' hi.le]
  have hsum := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib, ← sum_mul, sum_neg_distrib, hp.2] at hsum
  rw [log_div (by linarith : v - a ≠ 0) hq.ne']
  linarith

private lemma path_score_lt_one (hw : PathProbability w)
    (hs : ∀ i, (D.outNbrs i).Nonempty) {v : ℝ} (hv : 1 ≤ v)
    (hscore : ∀ i, v ≤ binaryRowScore q D w i) (i : Fin n) : w i < 1 := by
  by_contra! hi
  have hz (j) (hj : j ≠ i) : w j = 0 := by
    have h := single_le_sum (f := w) (fun l _ => hw.1 l)
      (mem_erase.mpr ⟨hj, mem_univ j⟩)
    rw [sum_erase_eq_sub (mem_univ i), hw.2] at h
    linarith [hw.1 j]
  obtain ⟨j, hj⟩ := hs i
  have e := (mem_filter.mp hj).2
  have hne : j ≠ i := by
    rintro rfl
    simp [D.irrefl] at e
  have he : ∑ k ∈ D.outNbrs j, w k = 0 := by
    refine sum_eq_zero fun k hk => hz k ?_
    intro hki
    subst k
    have h := (mem_filter.mp hk).2
    rw [D.antisymm _ _ e] at h
    contradiction
  have hh := hscore j
  rw [binaryRowScore, hz j hne, he, mul_zero, add_zero] at hh
  linarith

/-- Every feasible score at least one yields one cycle law working simultaneously
for all path orders. It suffices that g is a lower bound for the girth. -/
theorem pathMass_of_score_floor (hn : 0 < n) (hq : 2 ≤ q) (hg : q < g)
    (hf : ¬ D.hasDirectedCycleLe (g-1)) (hs : ∀ i, (D.outNbrs i).Nonempty)
    {v : ℝ} (hv : 1 ≤ v) (hw : PathProbability w) (hscore : ∀ i, v ≤ binaryRowScore q D w i) :
    ∃ μ, PathCycleLaw D μ ∧ ∀ h : ℕ, ((v - 1 / (g : ℝ)) / q)^h ≤ pathTensorMass D h μ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let y (i) := ∑ j ∈ D.outNbrs i, w j
  have hfloor (i) : v - w i ≤ (q : ℝ) * y i := by
    have hi := hscore i
    unfold binaryRowScore at hi
    unfold y
    linarith
  have hy (i) : 0 < y i := pos_of_mul_pos_right
    ((sub_pos.mpr ((path_score_lt_one hw hs hv hscore i).trans_le hv)).trans_le (hfloor i)) hq'.le
  let K : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if D.adj i j = true then w j / y i else 0
  have edge (i j) : K i j = if D.adj i j = true then w j / y i else 0 := rfl
  have hk (i) : PathProbability (K i) := by
    constructor
    · intro j
      rw [edge]
      split
      · exact div_nonneg (hw.1 j) (hy i).le
      · exact le_rfl
    · simp only [edge]
      rw [← sum_filter, ← sum_div]
      exact div_self (hy i).ne'
  obtain ⟨p, hp, hm, hstat⟩ := datg_stationary_of_constant_rows (T := K) (c := 1)
    (fun i => (hk i).1) (fun i => (hk i).2)
  rw [one_smul] at hstat
  have ht (j) : ∑ i, p i * K i j = p j := congrFun hstat j
  have hc : PathCycleLaw D p := by
    refine ⟨⟨hp, hm⟩, fun i j => p i * K i j, fun i j => mul_nonneg (hp i) ((hk i).1 j),
      fun i j hij => ?_, fun i => ?_, ht⟩
    · simp only [edge, ite_eq_right hij, mul_zero]
    · rw [← mul_sum, (hk i).2, mul_one]
  have hpw (i) (hi : 0 < p i) : 0 < w i := by
    rcases (hw.1 i).eq_or_lt with he | he
    · have hz : p i = 0 := by
        rw [← ht i]
        exact sum_eq_zero fun j _ => by simp [edge, ← he]
      exact (hi.ne' hz).elim
    · exact he
  have ha : 1 / (g : ℝ) ≤ 1 / 3 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 3 ≤ g by omega))
  have cap := pathCycleLaw_atom_cap hc (by omega) hf
  have hl := path_entropy_floor hc.1 hw hpw ha cap hv hq' hy hfloor
  exact ⟨p, hc, path_stationary_lower hc.1 hw.1 hy edge hk ht
    (div_pos (by linarith) hq') hl⟩

/-- The max-min score of the binary game on a nonempty graph. -/
noncomputable def pathGameValue (q : ℕ) (D : OrientedDigraph n) (hn : 0 < n) : ℝ :=
  sSup ((fun w => univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (binaryRowScore q D w)) '' {w | PathProbability w})

private lemma path_game_attains (q : ℕ) (D : OrientedDigraph n) (hn : 0 < n) :
    (∃ w, PathProbability w ∧ ∀ i, pathGameValue q D hn ≤ binaryRowScore q D w i) ∧
    (∀ w, PathProbability w → ∃ i, binaryRowScore q D w i ≤ pathGameValue q D hn) := by
  let r : Fin n := ⟨0, hn⟩
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨r, mem_univ _⟩
  let m (p : Fin n → ℝ) := univ.inf' ne (binaryRowScore q D p)
  let S : Set (Fin n → ℝ) := {p | PathProbability p}
  have sn : S.Nonempty := by
    refine ⟨fun i => if i = r then 1 else 0, fun i => ?_, ?_⟩
    · by_cases e : i = r <;> simp [e]
    · simp
  have closed : IsClosed S := by
    have eq : S = (⋂ i, {p : Fin n → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
      ext p
      simp [S, PathProbability]
    rw [eq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have compact : IsCompact S := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)) closed
    intro p hp
    exact ⟨hp.1, fun i => (single_le_sum (f := p) (fun j _ => hp.1 j)
      (mem_univ i)).trans_eq hp.2⟩
  have cont : Continuous m := by
    apply Continuous.finset_inf'_apply (f := fun i p => binaryRowScore q D p i) ne
    intro i _
    unfold binaryRowScore
    fun_prop
  obtain ⟨p, hp, hmax⟩ := compact.exists_isMaxOn sn cont.continuousOn
  have hi : m p ∈ m '' S := ⟨p, hp, rfl⟩
  have hu : ∀ z ∈ m '' S, z ≤ m p := by
    rintro _ ⟨w, hw, rfl⟩
    exact hmax hw
  have eq : pathGameValue q D hn = m p :=
    le_antisymm (csSup_le ⟨_, hi⟩ hu) (le_csSup ⟨m p, hu⟩ hi)
  rw [eq]
  refine ⟨⟨p, hp, fun i => inf'_le _ (mem_univ i)⟩, ?_⟩
  intro w hw
  obtain ⟨i, _, he⟩ := exists_mem_eq_inf' ne (binaryRowScore q D w)
  exact ⟨i, he.ge.trans (hmax hw)⟩

theorem pathGameValue_le_one_iff (hn : 0 < n) :
    pathGameValue q D hn ≤ 1 ↔ WeightedBinaryCH q D := by
  obtain ⟨⟨p, hp, hf⟩, hu⟩ := path_game_attains q D hn
  constructor
  · intro h w hw
    let W := ∑ j, w j
    rcases (show 0 ≤ W from sum_nonneg fun j _ => hw j).eq_or_lt with hW | hW
    · have hz (i) : w i = 0 := le_antisymm
        ((single_le_sum (fun j _ => hw j) (mem_univ i)).trans_eq hW.symm) (hw i)
      exact ⟨⟨0, hn⟩, by simp [hz]⟩
    have hm : ∑ i, w i / W = 1 := by rw [← sum_div]; exact div_self hW.ne'
    obtain ⟨i, hi⟩ := hu (fun j => w j / W) ⟨fun j => div_nonneg (hw j) hW.le, hm⟩
    refine ⟨i, ?_⟩
    have hl := hi.trans h
    simp only [binaryRowScore, ← sum_div, ← mul_div_assoc, ← add_div] at hl
    exact (div_le_one hW).mp hl
  · intro h
    obtain ⟨i, hi⟩ := h p hp.1
    exact (hf i).trans (hi.trans_eq hp.2)

/-- Pillar 25, Theorem 7. Here k = h+1 and g may be any girth lower bound above q. -/
theorem sharp_pathMass_all_orders (hn : 0 < n) (hq : 2 ≤ q) (hg : q < g)
    (hf : ¬ D.hasDirectedCycleLe (g-1)) (hs : ∀ i, (D.outNbrs i).Nonempty)
    (hv : 1 ≤ pathGameValue q D hn) (h : ℕ) :
    ((pathGameValue q D hn - 1 / (g : ℝ)) / q)^h ≤ pathCycleLambda D h ∧
      pathCycleLambda D h ≤ pathLambda D h := by
  obtain ⟨w, hw, hscore⟩ := (path_game_attains q D hn).1
  obtain ⟨p, hp, hl⟩ := pathMass_of_score_floor hn hq hg hf hs hv hw hscore
  obtain ⟨h₁, h₂⟩ := path_mass_bounds hp h
  exact ⟨(hl h).trans h₁, h₂⟩

/-- A single path order suffices. The conclusion also covers graphs with sinks. -/
theorem pathLambda_weightedBinaryCH (hn : 0 < n) (hq : 2 ≤ q) (hg : q < g)
    (hf : ¬ D.hasDirectedCycleLe (g-1)) (hh : 1 ≤ h)
    (test : pathLambda D h ≤ ((1 - 1 / (g : ℝ)) / q)^h) : WeightedBinaryCH q D := by
  by_cases hs : ∀ i, (D.outNbrs i).Nonempty
  · apply (pathGameValue_le_one_iff hn).mp
    by_contra! hv
    obtain ⟨h₁, h₂⟩ := sharp_pathMass_all_orders hn hq hg hf hs hv.le h
    have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have ha : 1 / (g : ℝ) ≤ 1 := by
      simpa using one_div_le_one_div_of_le
        (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast (show 1 ≤ g by omega) : (1 : ℝ) ≤ g)
    have lt := div_lt_div_of_pos_right (sub_lt_sub_right hv (1 / (g : ℝ))) hq'
    exact (pow_lt_pow_left₀ lt (div_nonneg (sub_nonneg.mpr ha) hq'.le)
      (show h ≠ 0 by omega)).not_ge (h₁.trans (h₂.trans test))
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  intro w hw
  refine ⟨i, ?_⟩
  rw [hi, sum_empty, mul_zero, add_zero]
  exact single_le_sum (fun j _ => hw j) (mem_univ i)

end PathMass

end DATG.Capstone
