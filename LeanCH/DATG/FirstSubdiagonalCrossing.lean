import Mathlib

/-!
# DATG Turn 16: Table-Free Crossing of the First Subdiagonal (`CH(q, q + 1)` for `q ≥ 4096`)

Standalone, completely self-contained, table-free Lean 4.35 formalization of
`research/dag_ch/dag_turn16_uhp_datg.md` §§1–2:

- **Main Theorem (`DATG.Turn16.CH_first_subdiagonal`):**
  For every `q ≥ 4096`, `1 ≤ r ≤ q + 1`, and every nonempty finite loopless simple digraph
  `D` with girth `> q` (`QFree q D`) and minimum out-degree `≥ r`,
  `q * r < Fintype.card V`.
  In particular, `CH(q, q + 1)` holds for all `q ≥ 4096` (`CH_first_subdiagonal_diag_plus_one`)!

- **Reusable building blocks:**
  1. `terminal_regular_reduction` (§1.1): reduce any counterexample to a strongly connected
     `r`-outregular host of no larger order.
  2. `twin_completion_bound` (§1.1, `(2)`): independent-twin completion bound
     `q * d < |X| + ∑_{i ∈ X} (d - d_X^+(i))` whenever `CH(q, d)` holds.
  3. `CH_deg_one`, `CH_deg_two`, `shell_peeling` (§1.1, `(3)`).
  4. `CH_sparse_wedge` (§1.2): table-free proof of `CH(q, r)` for all `q ≥ 2 * r - 2`.
  5. `CommonExitCycle`, `commonExitCycle_disjoint` (§2.2): disjointness of `W_cal`.
  6. `internal_ball_floor` (§2.4): `|P_a^{G'}| ≥ a * d` inside the single completion `G'`.
  7. `abel_nonincreasing_floor` (§2.4): Abel summation for nonincreasing layer weights.
  8. `simultaneous_layer_floor` (§§2.2–2.4, `(5)–(9)`): simultaneous floor
     `|S_j| ≥ r * j - c - D_j ≥ s * j` for `1 ≤ j ≤ J_*` across all ordinary roots and `W ∈ W_cal`.
  9. `CH_first_subdiagonal` (§2.5, `(10)–(11)`): global center repayment at half-depths
     `m = q / 2`, `l = q - m` closing `q * r < |V|`!
-/

namespace DATG.Turn16

open Finset BigOperators

/-! ### 0. Simple loopless digraphs, walks, girth, and `CH(q, r)` -/

section Core

/-- Finite simple loopless digraph via outgoing neighborhoods. -/
structure Digraph (V : Type*) [DecidableEq V] where
  out : V → Finset V
  loopless : ∀ v, v ∉ out v

/-- Directed walk of length `k` from `u` to `v`. -/
inductive Walk {V : Type*} [DecidableEq V] (D : Digraph V) : ℕ → V → V → Prop
  | nil (u : V) : Walk D 0 u u
  | cons {k : ℕ} {u w v : V} : w ∈ D.out u → Walk D k w v → Walk D (k + 1) u v

lemma Walk.append {V : Type*} [DecidableEq V] {D : Digraph V} {k₁ k₂ : ℕ} {u w v : V}
    (h₁ : Walk D k₁ u w) (h₂ : Walk D k₂ w v) : Walk D (k₁ + k₂) u v := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons hs _ ih => simpa [Nat.succ_add] using Walk.cons hs (ih h₂)

lemma Walk.snoc {V : Type*} [DecidableEq V] {D : Digraph V} {k : ℕ} {u w v : V}
    (h₁ : Walk D k u w) (hs : v ∈ D.out w) : Walk D (k + 1) u v :=
  h₁.append (Walk.cons hs (Walk.nil v))

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    (B \ A).card = B.card - A.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

private lemma card_inter_add_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B).card + (A \ B).card = A.card := by
  have hd : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

lemma Walk.exists_step {V : Type*} [DecidableEq V] {D : Digraph V} {k : ℕ} {u v : V}
    (h : Walk D (k + 1) u v) : ∃ w ∈ D.out u, Walk D k w v := by
  cases h with
  | cons hs hw => exact ⟨_, hs, hw⟩

lemma Walk.snoc_split {V : Type*} [DecidableEq V] {D : Digraph V} {k : ℕ} {u v : V}
    (h : Walk D (k + 1) u v) : ∃ w, Walk D k u w ∧ v ∈ D.out w := by
  induction k generalizing u with
  | zero =>
    obtain ⟨w, huw, hwv⟩ := h.exists_step
    cases hwv; exact ⟨u, Walk.nil u, huw⟩
  | succ k ih =>
    obtain ⟨w, huw, hwv⟩ := h.exists_step
    obtain ⟨x, hwx, hxv⟩ := ih hwv
    exact ⟨x, Walk.cons huw hwx, hxv⟩

/-- `q`-free digraph: no closed directed walk of length `1 ≤ k ≤ q`. -/
def QFree {V : Type*} [DecidableEq V] (q : ℕ) (D : Digraph V) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ u, ¬ Walk D k u u

private lemma cyc_uniq_of_no_sink {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {D : Digraph V} (hQF : QFree q D) {N : Finset V} (hN : N.card = q + 1)
    (hno : ∀ w ∈ N, (D.out w ∩ N).Nonempty) :
    ∀ w ∈ N, ∃ u ∈ N, D.out w ∩ N = {u} := by
  intro w hw
  have hne_w : (D.out w ∩ N).Nonempty := hno w hw
  by_contra hnot1
  have hge2 : 2 ≤ (D.out w ∩ N).card := by
    by_contra hlt2
    have hc1 : (D.out w ∩ N).card = 1 := by have := Finset.card_pos.mpr hne_w; omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
    exact hnot1 ⟨u, (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).2, hu⟩
  let nxtN : N → N := fun x =>
    ⟨(hno x.1 x.2).choose, (Finset.mem_inter.mp (hno x.1 x.2).choose_spec).2⟩
  have hnxt_out : ∀ x : N, (nxtN x).1 ∈ D.out x.1 := fun x =>
    (Finset.mem_inter.mp (hno x.1 x.2).choose_spec).1
  have hnxt_walk : ∀ t (x : N), Walk D t x.1 (nxtN^[t] x).1 := by
    intro t; induction t with
    | zero => intro x; exact Walk.nil x.1
    | succ t ih =>
      intro x; simp only [Function.iterate_succ_apply]
      exact Walk.cons (hnxt_out x) (ih (nxtN x))
  have hiter_sub : ∀ {a b : ℕ} (hab : a ≤ b) (x : N), nxtN^[b - a] (nxtN^[a] x) = nxtN^[b] x := by
    intro a b hab x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
  have hinj : Function.Injective (fun t : Fin (q + 1) => nxtN^[t.1] ⟨w, hw⟩) := by
    intro a b hab
    dsimp only at hab
    by_contra hne_ab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
    · have hw1 := hnxt_walk (b.1 - a.1) (nxtN^[a.1] ⟨w, hw⟩)
      rw [hiter_sub hlt.le, ← hab] at hw1
      exact hQF (b.1 - a.1) (by omega) (by omega) _ hw1
    · have hw1 := hnxt_walk (a.1 - b.1) (nxtN^[b.1] ⟨w, hw⟩)
      rw [hiter_sub hgt.le, hab] at hw1
      exact hQF (a.1 - b.1) (by omega) (by omega) _ hw1
  have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hN]⟩).2
  have hloop : nxtN^[q + 1] ⟨w, hw⟩ = ⟨w, hw⟩ := by
    obtain ⟨t', ht'⟩ := hsurj (nxtN^[q + 1] ⟨w, hw⟩)
    dsimp only at ht'
    by_cases h0 : t'.1 = 0
    · simp [h0] at ht'; exact ht'.symm
    · exfalso
      have hw_c := hnxt_walk (q + 1 - t'.1) (nxtN^[t'.1] ⟨w, hw⟩)
      rw [hiter_sub (by omega), ht'] at hw_c
      exact hQF (q + 1 - t'.1) (by omega) (by omega) _ hw_c
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp hge2
  have hbad : ∀ u ∈ D.out w ∩ N, u ≠ (nxtN ⟨w, hw⟩).1 → False := fun u hu hune => by
    obtain ⟨t, ht⟩ := hsurj ⟨u, (Finset.mem_inter.mp hu).2⟩
    dsimp only at ht
    have ht0 : t.1 ≠ 0 := fun h0 => by
      simp [h0] at ht; exact D.loopless w (ht ▸ (Finset.mem_inter.mp hu).1)
    have ht1 : t.1 ≠ 1 := fun h1 => by
      simp [h1] at ht; exact hune (congrArg Subtype.val ht.symm)
    have hback_w := hnxt_walk (q + 1 - t.1) (nxtN^[t.1] ⟨w, hw⟩)
    rw [hiter_sub (by omega), hloop, ht] at hback_w
    exact hQF (q + 1 - t.1 + 1) (by omega) (by omega) w
      (Walk.cons (Finset.mem_inter.mp hu).1 hback_w)
  by_cases h1 : u₁ = (nxtN ⟨w, hw⟩).1
  · exact hbad u₂ hu₂ (fun h2 => hu_ne (h1.trans h2.symm))
  · exact hbad u₁ hu₁ h1

/-- In a `q`-free digraph (`q ≥ 2`), `D` is oriented (no digons). -/
lemma QFree.oriented {V : Type*} [DecidableEq V] {q : ℕ} {D : Digraph V}
    (hq : 2 ≤ q) (hQF : QFree q D) {u v : V} (huv : v ∈ D.out u) : u ∉ D.out v := by
  intro hvu
  exact hQF 2 (by omega) hq u (Walk.cons huv (Walk.cons hvu (Walk.nil u)))

/-- Monotonicity of `QFree` in `q`. -/
lemma QFree.mono {V : Type*} [DecidableEq V] {q₁ q₂ : ℕ} {D : Digraph V}
    (h : q₁ ≤ q₂) (hQF : QFree q₂ D) : QFree q₁ D :=
  fun k h1 h2 => hQF k h1 (le_trans h2 h)

/-- `QFree` passes to subgraphs (fewer arcs). -/
lemma QFree.of_sub {V : Type*} [DecidableEq V] {q : ℕ} {D₁ D₂ : Digraph V}
    (hsub : ∀ v, D₁.out v ⊆ D₂.out v) (hQF : QFree q D₂) : QFree q D₁ := by
  have hwalk : ∀ k u v, Walk D₁ k u v → Walk D₂ k u v := by
    intro k u v hw
    induction hw with
    | nil a => exact Walk.nil a
    | cons hs _ ih => exact Walk.cons (hsub _ hs) ih
  exact fun k h1 h2 u hw => hQF k h1 h2 u (hwalk k u u hw)

/-- `QFree` restricts to induced subdigraph on `X : Finset V`. -/
def induced {V : Type*} [DecidableEq V] (D : Digraph V) (X : Finset V) : Digraph X where
  out v := Finset.univ.filter fun w : X => w.1 ∈ D.out v.1
  loopless v := by simp [D.loopless v.1]

lemma QFree.induced {V : Type*} [DecidableEq V] {q : ℕ} {D : Digraph V}
    (hQF : QFree q D) (X : Finset V) : QFree q (DATG.Turn16.induced D X) := by
  have hwalk : ∀ k (u v : X), Walk (DATG.Turn16.induced D X) k u v → Walk D k u.1 v.1 := by
    intro k u v hw
    induction hw with
    | nil a => exact Walk.nil a.1
    | cons hs _ ih => exact Walk.cons (Finset.mem_filter.mp hs).2 ih
  exact fun k h1 h2 u hw => hQF k h1 h2 u.1 (hwalk k u u hw)

/-- The Caccetta–Häggkvist assertion `CH(q, r)` (quantified over all finite vertex types). -/
def CH (q r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V),
    QFree q D → (∀ v, r ≤ (D.out v).card) → q * r < Fintype.card V

/-- Universe-polymorphic application of `CH q r` using `Fintype.equivFin`. -/
lemma CH.apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {q r : ℕ}
    (hCH : CH q r) (D : Digraph V) (hQF : QFree q D) (hdeg : ∀ v, r ≤ (D.out v).card) :
    q * r < Fintype.card V := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D' : Digraph (Fin (Fintype.card V)) := {
    out := fun i => (D.out (e.symm i)).image e
    loopless := fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨w, hw, hwe⟩
      have : w = e.symm i := e.injective (by simpa using hwe)
      subst this; exact D.loopless _ hw
  }
  have hwalk : ∀ k i j, Walk D' k i j → Walk D k (e.symm i) (e.symm j) := by
    intro k i j hw
    induction hw with
    | nil a => exact Walk.nil _
    | cons hs _ ih =>
      rcases Finset.mem_image.mp hs with ⟨w, hw, hwe⟩
      have : w = e.symm _ := e.injective (by simpa using hwe)
      subst this; exact Walk.cons hw ih
  have hQF' : QFree q D' := fun k h1 h2 i hw => hQF k h1 h2 (e.symm i) (hwalk k i i hw)
  have hdeg' : ∀ i, r ≤ (D'.out i).card := fun i => by
    rw [Finset.card_image_of_injective _ e.injective]; exact hdeg _
  have : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.arbitrary V)⟩
  simpa using hCH (Fin (Fintype.card V)) D' hQF' hdeg'

/-- Apply `CH q d` to a nonempty subset `X : Finset V` with internal out-degree `≥ d`. -/
lemma CH.apply_finset {V : Type*} [Fintype V] [DecidableEq V] {q d : ℕ}
    (hCH : CH q d) (D : Digraph V) (hQF : QFree q D) (X : Finset V) (hX : X.Nonempty)
    (hdeg : ∀ v ∈ X, d ≤ (D.out v ∩ X).card) :
    q * d < X.card := by
  have : Nonempty X := ⟨⟨hX.choose, hX.choose_spec⟩⟩
  have h := hCH.apply (induced D X) (hQF.induced X) fun v => by
    have heq : ((induced D X).out v).image Subtype.val = D.out v.1 ∩ X := by
      ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, induced]
      exact ⟨fun ⟨a, ha, haw⟩ => haw ▸ ⟨ha, a.2⟩, fun ⟨ho, hX'⟩ => ⟨⟨w, hX'⟩, ho, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, heq]
    exact hdeg v.1 v.2
  simpa using h

/-- Strong connectivity: every vertex reaches every other vertex in some number of steps. -/
def StronglyConn {V : Type*} [DecidableEq V] (D : Digraph V) : Prop :=
  ∀ u v, ∃ k, Walk D k u v

/-- A digraph is `r`-outregular if every vertex has out-degree exactly `r`. -/
def OutRegular {V : Type*} [DecidableEq V] (r : ℕ) (D : Digraph V) : Prop :=
  ∀ v, (D.out v).card = r

/-- Reachable punctured ball `P_j(v)`: vertices reachable from `v` in `1 ≤ k ≤ j` steps. -/
def puncBall {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) : ℕ → Finset V
  | 0 => ∅
  | j + 1 => puncBall D v j ∪ (D.out v ∪ (puncBall D v j).biUnion D.out)

lemma mem_puncBall_iff {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (v w : V) (j : ℕ) :
    w ∈ puncBall D v j ↔ ∃ k, 1 ≤ k ∧ k ≤ j ∧ Walk D k v w := by
  induction j generalizing w with
  | zero => simp [puncBall]
  | succ j ih =>
    simp only [puncBall, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (hj | h1 | ⟨x, hx, hxw⟩)
      · obtain ⟨k, h1, h2, hw⟩ := (ih w).mp hj
        exact ⟨k, h1, by omega, hw⟩
      · exact ⟨1, le_rfl, by omega, Walk.cons h1 (Walk.nil w)⟩
      · obtain ⟨k, h1, h2, hw⟩ := (ih x).mp hx
        exact ⟨k + 1, by omega, by omega, hw.snoc hxw⟩
    · rintro ⟨k, h1, h2, hw⟩
      by_cases hkj : k ≤ j
      · exact Or.inl ((ih w).mpr ⟨k, h1, hkj, hw⟩)
      · have hk : k = j + 1 := by omega
        subst hk
        cases j with
        | zero =>
          obtain ⟨x, hvx, hxw⟩ := hw.exists_step
          cases hxw; exact Or.inr (Or.inl hvx)
        | succ j' =>
          obtain ⟨x, hvx, hxw⟩ := hw.snoc_split
          exact Or.inr (Or.inr ⟨x, (ih x).mpr ⟨j' + 1, by omega, le_rfl, hvx⟩, hxw⟩)

lemma puncBall_one {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    puncBall D v 1 = D.out v := by
  ext w; simp [puncBall]

lemma puncBall_mono {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (v : V)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : puncBall D v j₁ ⊆ puncBall D v j₂ := by
  intro w hw
  obtain ⟨k, h1, h2, hwalk⟩ := (mem_puncBall_iff D v w j₁).mp hw
  exact (mem_puncBall_iff D v w j₂).mpr ⟨k, h1, le_trans h2 h, hwalk⟩

lemma puncBall_not_self {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D : Digraph V}
    (hQF : QFree q D) (v : V) {j : ℕ} (hj : j ≤ q) : v ∉ puncBall D v j := by
  intro hv
  obtain ⟨k, h1, h2, hw⟩ := (mem_puncBall_iff D v v j).mp hv
  exact hQF k h1 (le_trans h2 hj) v hw

lemma puncBall_out_subset {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (v : V)
    (j : ℕ) {w : V} (hw : w ∈ puncBall D v j) : D.out w ⊆ puncBall D v (j + 1) := by
  intro z hz
  obtain ⟨k, h1, h2, hwalk⟩ := (mem_puncBall_iff D v w j).mp hw
  exact (mem_puncBall_iff D v z (j + 1)).mpr ⟨k + 1, by omega, by omega, hwalk.snoc hz⟩

/-- Return exclusion `(1)`: `P_i(v)` and `{w | v ∈ P_j(w)}` are disjoint for `i + j ≤ q`. -/
lemma puncBall_disjoint_rev {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D : Digraph V}
    (hQF : QFree q D) {i j : ℕ} (hij : i + j ≤ q) (v w : V)
    (h1 : w ∈ puncBall D v i) (h2 : v ∈ puncBall D w j) : False := by
  obtain ⟨k₁, hk₁a, hk₁b, hw₁⟩ := (mem_puncBall_iff D v w i).mp h1
  obtain ⟨k₂, hk₂a, hk₂b, hw₂⟩ := (mem_puncBall_iff D w v j).mp h2
  exact hQF (k₁ + k₂) (by omega) (by omega) v (hw₁.append hw₂)

/-- Summing `(1)` at half-depths `m, l` (`m + l ≤ q`): `∑_v (|P_m(v)| + |P_l(v)|) ≤ n * (n - 1)`. -/
lemma sum_puncBall_pair_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D : Digraph V}
    (hQF : QFree q D) {m l : ℕ} (hml : m + l ≤ q) :
    ∑ v : V, ((puncBall D v m).card + (puncBall D v l).card) ≤
      Fintype.card V * (Fintype.card V - 1) := by
  have hrev : ∑ v : V, (puncBall D v l).card =
      ∑ v : V, (Finset.univ.filter fun w : V => v ∈ puncBall D w l).card := by
    have h1 : ∀ v : V, (puncBall D v l).card =
        ∑ w : V, if w ∈ puncBall D v l then 1 else 0 := fun v => by simp
    have h2 : ∀ v : V, (Finset.univ.filter fun w : V => v ∈ puncBall D w l).card =
        ∑ w : V, if v ∈ puncBall D w l then 1 else 0 := fun v => by simp
    simp_rw [h1, h2]; rw [Finset.sum_comm]
  rw [Finset.sum_add_distrib, hrev, ← Finset.sum_add_distrib]
  have hrow : ∀ v : V, (puncBall D v m).card +
      (Finset.univ.filter fun w : V => v ∈ puncBall D w l).card ≤ Fintype.card V - 1 := fun v => by
    have hd : Disjoint (puncBall D v m) (Finset.univ.filter fun w : V => v ∈ puncBall D w l) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact puncBall_disjoint_rev hQF hml v w h1 (Finset.mem_filter.mp h2).2
    have hsub : puncBall D v m ∪ (Finset.univ.filter fun w : V => v ∈ puncBall D w l) ⊆
        Finset.univ.erase v := by
      intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
      · exact Finset.mem_erase.mpr ⟨fun heq => puncBall_not_self hQF v (by omega) (heq ▸ h1), mem_univ w⟩
      · exact Finset.mem_erase.mpr
          ⟨fun heq => puncBall_not_self hQF v (by omega) (heq ▸ (Finset.mem_filter.mp h2).2), mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ] at hle
    exact hle
  calc ∑ v : V, ((puncBall D v m).card +
          (Finset.univ.filter fun w : V => v ∈ puncBall D w l).card)
      ≤ ∑ _v : V, (Fintype.card V - 1) := Finset.sum_le_sum fun v _ => hrow v
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

end Core

/-! ### 1. Terminal reduction, twin completion `(2)`, base cases, peeling `(3)`, and sparse wedge -/

section SparseWedge

/-- **§1.1 Terminal `r`-outregular strongly connected reduction.**
Any `q`-free digraph with minimum out-degree `≥ r` contains a nonempty subset `C` and an
`r`-outregular, `q`-free, strongly connected subdigraph on `C` of order `≤ |V|`. -/
theorem terminal_regular_reduction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q r : ℕ} (D : Digraph V) (hQF : QFree q D) (hdeg : ∀ v, r ≤ (D.out v).card) :
    ∃ (C : Finset V), C.Nonempty ∧ ∃ H : Digraph C,
      QFree q H ∧ OutRegular r H ∧ StronglyConn H ∧ C.card ≤ Fintype.card V := by
  classical
  have hex : ∀ v : V, ∃ S ⊆ D.out v, S.card = r := fun v => Finset.exists_subset_card_eq (hdeg v)
  let D₀ : Digraph V := {
    out := fun v => (hex v).choose
    loopless := fun v hv => D.loopless v ((hex v).choose_spec.1 hv)
  }
  have hD₀_QF : QFree q D₀ := hQF.of_sub fun v => (hex v).choose_spec.1
  have hD₀_reg : OutRegular r D₀ := fun v => (hex v).choose_spec.2
  let closedSets : Finset (Finset V) :=
    Finset.univ.filter fun C : Finset V => C.Nonempty ∧ ∀ u ∈ C, D₀.out u ⊆ C
  have huniv : Finset.univ ∈ closedSets :=
    Finset.mem_filter.mpr ⟨mem_univ _, Finset.univ_nonempty, fun _ _ _ _ => mem_univ _⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image closedSets Finset.card ⟨Finset.univ, huniv⟩
  obtain ⟨hCne, hCclosed⟩ := (Finset.mem_filter.mp hCmem).2
  let H : Digraph C := induced D₀ C
  refine ⟨C, hCne, H, hD₀_QF.induced C, ?_, ?_, Finset.card_le_univ C⟩
  · intro u
    have heq : (H.out u).image Subtype.val = D₀.out u.1 := by
      ext w; simp only [H, induced, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, haw⟩ => haw ▸ ha, fun hw => ⟨⟨w, hCclosed u.1 u.2 hw⟩, hw, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, heq]
    exact hD₀_reg u.1
  · intro u v
    let R : Finset V := C.filter fun w => ∃ k, Walk D₀ k u.1 w
    have hRne : R.Nonempty := ⟨u.1, Finset.mem_filter.mpr ⟨u.2, 0, Walk.nil u.1⟩⟩
    have hRcl : ∀ a ∈ R, D₀.out a ⊆ R := fun a ha b hb => by
      obtain ⟨haC, k, hw⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hCclosed a haC hb, k + 1, hw.snoc hb⟩
    have hRmem : R ∈ closedSets := Finset.mem_filter.mpr ⟨mem_univ _, hRne, hRcl⟩
    have hRsub : R ⊆ C := Finset.filter_subset _ _
    have hReq : R = C := by
      by_contra hne
      have hlt : R.card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hRsub, hne⟩)
      exact not_lt_of_ge (hCmin R hRmem) hlt
    have hvR : v.1 ∈ R := by rw [hReq]; exact v.2
    obtain ⟨_, k, hw⟩ := Finset.mem_filter.mp hvR
    have hlift : ∀ k (a b : V) (ha : a ∈ C) (hb : b ∈ C), Walk D₀ k a b →
        Walk H k ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro k'
      induction k' with
      | zero =>
        intro a b ha hb h
        have hab : a = b := by cases h; rfl
        have heq : (⟨a, ha⟩ : C) = ⟨b, hb⟩ := Subtype.ext hab
        rw [heq]; exact Walk.nil _
      | succ k' ih =>
        intro a b ha hb h
        obtain ⟨w, haw, hwb⟩ := h.exists_step
        have hwC : w ∈ C := hCclosed a ha haw
        exact Walk.cons (Finset.mem_filter.mpr ⟨mem_univ ⟨w, hwC⟩, haw⟩) (ih w b hwC hb hwb)
    exact ⟨k, hlift k u.1 v.1 u.2 v.2 hw⟩

/-- In a strongly connected digraph, every nonempty proper subset `S` has an exit arc. -/
lemma StronglyConn.exists_exit {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hSC : StronglyConn D) {S : Finset V} (hSne : S.Nonempty) (hSprop : S ≠ Finset.univ) :
    ∃ u ∈ S, ∃ w ∉ S, w ∈ D.out u := by
  have hcompl : ∃ v, v ∉ S := by
    by_contra hall; push Not at hall
    exact hSprop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨u₀, hu₀⟩ := hSne
  obtain ⟨v₀, hv₀⟩ := hcompl
  obtain ⟨k, hw⟩ := hSC u₀ v₀
  clear hSC hSprop
  induction k generalizing u₀ with
  | zero => cases hw; exact absurd hu₀ hv₀
  | succ k ih =>
    obtain ⟨w, hwout, hrest⟩ := hw.exists_step
    by_cases hwS : w ∈ S
    · exact ih w hwS hrest
    · exact ⟨u₀, hu₀, w, hwS, hwout⟩

/-- **§1.1 Independent-twin completion (structural form, `(2)`):**
Given a nonempty `X : Finset V` where every vertex has at least one out-neighbor in `X`,
and any deficit bound `b : V → ℕ` with `∀ i ∈ X, d ≤ (D.out i ∩ X).card + b i`,
there exists a `q`-free digraph `G'` on a finite type `V'` of cardinality
`|X| + ∑_{i ∈ X} b i`, minimum out-degree `≥ d`, and an injection `emb : X ↪ V'`
such that walks in `G'` project to walks in `D` of the same length via `proj : V' → X`. -/
theorem twin_completion {V : Type*} [Fintype V] [DecidableEq V] {q d : ℕ}
    (D : Digraph V) (hQF : QFree q D) (X : Finset V) (hX : X.Nonempty)
    (hsucc : ∀ i ∈ X, (D.out i ∩ X).Nonempty)
    (b : V → ℕ) (hb : ∀ i ∈ X, d ≤ (D.out i ∩ X).card + b i) :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (_ : Nonempty V')
      (G' : Digraph V') (proj : V' → V) (emb : V → V'),
      QFree q G' ∧
      (∀ v, d ≤ (G'.out v).card) ∧
      Fintype.card V' = X.card + ∑ i ∈ X, b i ∧
      (∀ v, proj v ∈ X) ∧
      (∀ x ∈ X, proj (emb x) = x) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → emb x ≠ emb y) ∧
      (∀ k u v, Walk G' k u v → Walk D k (proj u) (proj v)) := by
  classical
  -- Map each `x ∈ X` to a chosen internal successor `σ x ∈ D.out x ∩ X`.
  let σ : X → X := fun x =>
    let w := (hsucc x.1 x.2).choose
    ⟨w, (Finset.mem_inter.mp (hsucc x.1 x.2).choose_spec).2⟩
  have hσ_out : ∀ x : X, (σ x).1 ∈ D.out x.1 := fun x =>
    (Finset.mem_inter.mp (hsucc x.1 x.2).choose_spec).1
  let copies : X → ℕ := fun u => 1 + ∑ i : X, if σ i = u then b i.1 else 0
  have hcopies_pos : ∀ u : X, 1 ≤ copies u := fun u => by dsimp only [copies]; omega
  let V' := Σ u : X, Fin (copies u)
  let eFin : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let V'' : Type := Fin (Fintype.card V')
  let G0 : Digraph V' := {
    out := fun p => Finset.univ.filter fun q : V' => q.1.1 ∈ D.out p.1.1
    loopless := fun p hp => D.loopless p.1.1 (Finset.mem_filter.mp hp).2
  }
  let G' : Digraph V'' := {
    out := fun i => (G0.out (eFin.symm i)).image eFin
    loopless := fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨p, hp, hpe⟩
      have : p = eFin.symm i := eFin.injective (by simpa using hpe)
      subst this; exact G0.loopless _ hp
  }
  let proj : V'' → V := fun i => (eFin.symm i).1.1
  let x0 : X := ⟨hX.choose, hX.choose_spec⟩
  let emb : V → V'' := fun x =>
    if h : x ∈ X then eFin ⟨⟨x, h⟩, ⟨0, hcopies_pos ⟨x, h⟩⟩⟩
    else eFin ⟨x0, ⟨0, hcopies_pos x0⟩⟩
  have hwalk0 : ∀ k (p q : V'), Walk G0 k p q → Walk D k p.1.1 q.1.1 := by
    intro k p q hw
    induction hw with
    | nil a => exact Walk.nil a.1.1
    | cons hs _ ih => exact Walk.cons (Finset.mem_filter.mp hs).2 ih
  have hwalk : ∀ k i j, Walk G' k i j → Walk D k (proj i) (proj j) := by
    intro k i j hw
    induction hw with
    | nil a => exact Walk.nil _
    | cons hs _ ih =>
      rcases Finset.mem_image.mp hs with ⟨p, hp, hpe⟩
      have : p = eFin.symm _ := eFin.injective (by simpa using hpe)
      subst this
      exact Walk.cons (Finset.mem_filter.mp hp).2 ih
  have hcard : Fintype.card V'' = X.card + ∑ i ∈ X, b i := by
    rw [Fintype.card_fin]
    change Fintype.card (Σ u : X, Fin (copies u)) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, copies, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
    congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ i : X, ∑ u : X, (if σ i = u then b i.1 else 0) = b i.1 := fun i => by simp
    simp_rw [hinner]
    exact Finset.sum_coe_sort X b
  refine ⟨V'', inferInstance, inferInstance, ⟨emb hX.choose⟩, G', proj, emb, ?_, ?_, hcard,
    fun i => (eFin.symm i).1.2, ?_, ?_, hwalk⟩
  · intro k h1 h2 i hw
    exact hQF k h1 h2 (proj i) (hwalk k i i hw)
  · intro i
    rw [Finset.card_image_of_injective _ eFin.injective]
    let p : V' := eFin.symm i
    have hsum_out : (G0.out p).card = ∑ u : X, if u.1 ∈ D.out p.1.1 then copies u else 0 := by
      have : (G0.out p).card = ∑ q : V', if q.1.1 ∈ D.out p.1.1 then 1 else 0 := by
        simp [G0, Finset.sum_boole]
      rw [this, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u.1 ∈ D.out p.1.1 <;> simp [hu]
    rw [hsum_out]
    have hge_base : (D.out p.1.1 ∩ X).card = ∑ u : X, if u.1 ∈ D.out p.1.1 then 1 else 0 := by
      have : (D.out p.1.1 ∩ X).card = ∑ u ∈ X, if u ∈ D.out p.1.1 then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u; simp [and_comm]
      rw [this, ← Finset.sum_coe_sort X]
    have hge_extra : b p.1.1 ≤ ∑ u : X, if u.1 ∈ D.out p.1.1 then (∑ j : X, if σ j = u then b j.1 else 0) else 0 := by
      calc b p.1.1
          ≤ ∑ j : X, if σ j = σ p.1 then b j.1 else 0 := by
            have := Finset.single_le_sum (f := fun j : X => if σ j = σ p.1 then b j.1 else 0)
              (fun _ _ => Nat.zero_le _) (mem_univ p.1)
            simpa using this
        _ = (if (σ p.1).1 ∈ D.out p.1.1 then ∑ j : X, if σ j = σ p.1 then b j.1 else 0 else 0) := by
            simp [hσ_out p.1]
        _ ≤ _ := Finset.single_le_sum
            (f := fun u : X => if u.1 ∈ D.out p.1.1 then ∑ j : X, if σ j = u then b j.1 else 0 else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ (σ p.1))
    have hsum_split : ∑ u : X, (if u.1 ∈ D.out p.1.1 then copies u else 0) =
        (∑ u : X, if u.1 ∈ D.out p.1.1 then 1 else 0) +
        (∑ u : X, if u.1 ∈ D.out p.1.1 then ∑ j : X, if σ j = u then b j.1 else 0 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u.1 ∈ D.out p.1.1 <;> simp [hu, copies]
    rw [hsum_split, ← hge_base]
    exact le_trans (hb p.1.1 p.1.2) (Nat.add_le_add_left hge_extra _)
  · intro x hx; dsimp only [proj, emb]; simp [hx]
  · intro x hx y hy hxy heq
    dsimp only [emb] at heq; simp only [hx, hy, ↓reduceDIte] at heq
    have := congrArg (fun p : V' => p.1.1) (eFin.injective heq)
    exact hxy this

/-- **§1.1 eq. `(2)`:** Independent-twin completion numerical bound. -/
theorem twin_completion_bound {V : Type*} [Fintype V] [DecidableEq V] {q d : ℕ}
    (hCH : CH q d) (D : Digraph V) (hQF : QFree q D) (X : Finset V) (hX : X.Nonempty)
    (hsucc : ∀ i ∈ X, (D.out i ∩ X).Nonempty) :
    q * d < X.card + ∑ i ∈ X, (d - (D.out i ∩ X).card) := by
  obtain ⟨V', _, _, _, G', _, _, hQF', hdeg', hcard', _, _, _, _⟩ :=
    twin_completion (d := d) D hQF X hX hsucc (fun i => d - (D.out i ∩ X).card)
      (fun i _ => by omega)
  have h0 := hCH.apply G' hQF' hdeg'
  rw [hcard'] at h0; exact h0

/-- Base case `r = 1`: `CH(q, 1)` for all `q`. -/
theorem CH_deg_one (q : ℕ) : CH q 1 := by
  intro V _ _ _ D hQF hdeg
  by_contra hle; push Not at hle
  have hnext : ∀ v : V, ∃ w, w ∈ D.out v := fun v => Finset.card_pos.mp (by have := hdeg v; omega)
  let nxt : V → V := fun v => (hnext v).choose
  have hnxt_mem : ∀ v, nxt v ∈ D.out v := fun v => (hnext v).choose_spec
  let seq : ℕ → V := fun k => nxt^[k] (Classical.arbitrary V)
  have hwalk : ∀ i j, i ≤ j → Walk D (j - i) (seq i) (seq j) := by
    intro i j hij
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact Walk.nil _
    | succ j ih =>
      by_cases hij' : i ≤ j
      · have hstep : seq (j + 1) ∈ D.out (seq j) := by
          simp only [seq, Function.iterate_succ_apply']; exact hnxt_mem _
        simpa [show j + 1 - i = (j - i) + 1 by omega] using (ih hij').snoc hstep
      · have hij_eq : i = j + 1 := by omega
        rw [hij_eq, Nat.sub_self]; exact Walk.nil _
  have hcard : Fintype.card V < Fintype.card (Fin (q + 1)) := by simp; omega
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (q + 1) => seq i.1) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · have hw := hwalk a.1 b.1 hlt.le
    rw [← heq] at hw
    exact hQF (b.1 - a.1) (by omega) (by omega) (seq a.1) hw
  · have hw := hwalk b.1 a.1 hgt.le
    rw [heq] at hw
    exact hQF (a.1 - b.1) (by omega) (by omega) (seq b.1) hw

/-- In a digraph on a nonempty finite set `X` with `QFree q D` and `|X| ≤ q`,
some vertex has no out-neighbor in `X`. -/
lemma exists_sink_of_card_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (D : Digraph V) (hQF : QFree q D) (X : Finset V) (hX : X.Nonempty) (hcard : X.card ≤ q) :
    ∃ z ∈ X, D.out z ∩ X = ∅ := by
  by_contra hall; push Not at hall
  have h1 := CH.apply_finset (CH_deg_one q) D hQF X hX fun v hv =>
    Finset.card_pos.mpr (hall v hv)
  omega

/-- Base case `r = 2` for all `q ≥ 3` (§1.1). -/
theorem CH_deg_two {q : ℕ} (hq : 3 ≤ q) : CH q 2 := by
  intro V _ _ _ D hQF hdeg
  by_contra hle; push Not at hle
  obtain ⟨C, hCne, H, hHQF, hHreg, hHSC, hCcard⟩ := terminal_regular_reduction D hQF hdeg
  have : Nonempty C := ⟨⟨hCne.choose, hCne.choose_spec⟩⟩
  let m : ℕ := q / 2
  let l : ℕ := q - m
  have hml : m + l = q := by omega
  have h2l : 2 * (l - 1) ≤ q := by omega
  have hfloor : ∀ j, 1 ≤ j → j ≤ l → ∀ v : C, 2 * j ≤ (puncBall H v j).card := by
    intro j hj1 hjl
    induction j with
    | zero => omega
    | succ j ih =>
      intro v
      cases j with
      | zero => rw [puncBall_one, hHreg v]
      | succ j' =>
        have hprev := ih (by omega) (by omega) v
        set P := puncBall H v (j' + 1)
        set Q := puncBall H v (j' + 2)
        have hPsub : P ⊆ Q := puncBall_mono H v (by omega)
        have hPnot : v ∉ P := puncBall_not_self hHQF v (by omega)
        have hPprop : P ≠ Finset.univ := fun heq => hPnot (heq ▸ mem_univ v)
        have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u, huP, w, hwP, huw⟩ := hHSC.exists_exit hPne hPprop
        have hwQ : w ∈ Q := puncBall_out_subset H v (j' + 1) huP huw
        have hL_ne : 1 ≤ (Q \ P).card := Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwQ, hwP⟩⟩
        have hQ_eq : Q.card = P.card + (Q \ P).card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hPsub]
        by_contra hlt; push Not at hlt
        have hP_eq : P.card = 2 * (j' + 1) := by omega
        have hL_eq : (Q \ P).card = 1 := by omega
        have hsub_s : Q \ P = {w} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hL_eq
          have hw_in : w ∈ Q \ P := Finset.mem_sdiff.mpr ⟨hwQ, hwP⟩
          rw [ha, Finset.mem_singleton] at hw_in; rw [ha, hw_in]
        have hsucc : ∀ z ∈ P, (H.out z ∩ P).Nonempty := fun z hz => by
          have hout_sub : H.out z ⊆ P ∪ {w} := fun x hx => by
            have hxQ : x ∈ Q := puncBall_out_subset H v (j' + 1) hz hx
            by_cases hxP : x ∈ P
            · exact Finset.mem_union_left _ hxP
            · exact Finset.mem_union_right _ (hsub_s ▸ Finset.mem_sdiff.mpr ⟨hxQ, hxP⟩)
          have hcard_le : (H.out z).card ≤ (H.out z ∩ P).card + 1 := by
            have hs : H.out z ⊆ (H.out z ∩ P) ∪ {w} := fun x hx => by
              rcases Finset.mem_union.mp (hout_sub hx) with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h1⟩)
              · exact Finset.mem_union_right _ h2
            exact le_trans (Finset.card_le_card hs) (le_trans (Finset.card_union_le _ _) (by simp))
          have hdz := hHreg z
          exact Finset.card_pos.mp (by omega)
        have h1 := CH.apply_finset (CH_deg_one q) H hHQF P hPne fun z hz =>
          Finset.card_pos.mpr (hsucc z hz)
        omega
  have hsum := sum_puncBall_pair_le hHQF (by omega : m + l ≤ q)
  have hlow : Fintype.card C * (2 * q) ≤
      ∑ v : C, ((puncBall H v m).card + (puncBall H v l).card) := by
    calc Fintype.card C * (2 * q)
        = ∑ _v : C, (2 * m + 2 * l) := by simp; omega
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
          Nat.add_le_add (hfloor m (by omega) (by omega) v) (hfloor l (by omega) le_rfl v)
  have hpos : 0 < Fintype.card C := Fintype.card_pos
  have hgt : 2 * q < Fintype.card C := by
    have hmul : Fintype.card C * (2 * q) ≤ Fintype.card C * (Fintype.card C - 1) := le_trans hlow hsum
    have hle1 : 2 * q ≤ Fintype.card C - 1 := Nat.le_of_mul_le_mul_left hmul hpos
    omega
  have hC_le : Fintype.card C ≤ 2 * q := by
    have : Fintype.card C = C.card := Fintype.card_coe C
    omega
  omega

/-- **§1.1 eq. `(3)` (Shell peeling lemma):**
Given `CH(q, 2)` and a set `N` with `|N| ≤ 2 * q`, for every `h₀ ≤ |N|` there exists
a retained subset `S ⊆ N` of size `h₀` such that every `z ∈ S` has `|O_z ∩ (N \ S)| ≤ 1`
and `∑_{z ∈ S} |O_z ∩ (N \ S)| ≤ |N| - q`. -/
lemma shell_peeling {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hCH2 : CH q 2) (D : Digraph V) (hQF : QFree q D) (N : Finset V) (hN : N.card ≤ 2 * q)
    {h₀ : ℕ} (hh₀ : h₀ ≤ N.card) :
    ∃ S ⊆ N, S.card = h₀ ∧
      (∀ z ∈ S, (D.out z ∩ (N \ S)).card ≤ 1) ∧
      (∑ z ∈ S, (D.out z ∩ (N \ S)).card) ≤ N.card - q := by
  have hstrong : ∀ h ≤ N.card, ∃ S ⊆ N, S.card = h ∧
      (∀ z ∈ S, (D.out z ∩ (N \ S)).card ≤ 1) ∧
      (∑ z ∈ S, (D.out z ∩ (N \ S)).card) + ((N \ S).card - q) ≤ N.card - q := by
    intro h
    induction h with
    | zero =>
      intro _; exact ⟨∅, Finset.empty_subset N, rfl, by simp, by simp⟩
    | succ h ih =>
      intro hh
      obtain ⟨S, hSN, hScard, hdeg1, hsum⟩ := ih (by omega)
      set Z := N \ S
      have hZcard : Z.card = N.card - h := by rw [card_sdiff_sub hSN, hScard]
      have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
      have hex_z : ∃ z ∈ Z, (D.out z ∩ Z).card ≤ (if Z.card > q then 1 else 0) := by
        by_cases hgt : Z.card > q
        · rw [ite_eq_left hgt]
          by_contra hall; push Not at hall
          have h2 := hCH2.apply_finset D hQF Z hZne fun z hz => hall z hz
          omega
        · rw [ite_eq_right hgt]
          obtain ⟨z, hz, hemp⟩ := exists_sink_of_card_le D hQF Z hZne (by omega)
          exact ⟨z, hz, by simp [hemp]⟩
      obtain ⟨z, hzZ, hzdeg⟩ := hex_z
      have hzN : z ∈ N := (Finset.mem_sdiff.mp hzZ).1
      have hzS : z ∉ S := (Finset.mem_sdiff.mp hzZ).2
      let S' := insert z S
      have hS'N : S' ⊆ N := Finset.insert_subset hzN hSN
      have hS'card : S'.card = h + 1 := by rw [Finset.card_insert_of_notMem hzS, hScard]
      have hZ'_card : (N \ S').card = N.card - (h + 1) := by rw [card_sdiff_sub hS'N, hS'card]
      have hZ'_sub : N \ S' ⊆ Z := Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert z S)
      have hdeg_z : (D.out z ∩ (N \ S')).card ≤ (if Z.card > q then 1 else 0) :=
        le_trans (Finset.card_le_card (Finset.inter_subset_inter Subset.rfl hZ'_sub)) hzdeg
      have hdeg1' : ∀ w ∈ S', (D.out w ∩ (N \ S')).card ≤ 1 := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · by_cases hgt : Z.card > q
          · simp only [hgt, ↓reduceIte] at hdeg_z; exact hdeg_z
          · simp only [hgt, ↓reduceIte] at hdeg_z; omega
        · exact le_trans (Finset.card_le_card (Finset.inter_subset_inter Subset.rfl hZ'_sub)) (hdeg1 w hwS)
      have hsum_prev : ∑ w ∈ S, (D.out w ∩ (N \ S')).card ≤ ∑ w ∈ S, (D.out w ∩ Z).card :=
        Finset.sum_le_sum fun w _ => Finset.card_le_card (Finset.inter_subset_inter Subset.rfl hZ'_sub)
      have hsum_S' : ∑ w ∈ S', (D.out w ∩ (N \ S')).card =
          (D.out z ∩ (N \ S')).card + ∑ w ∈ S, (D.out w ∩ (N \ S')).card :=
        Finset.sum_insert hzS
      refine ⟨S', hS'N, hS'card, hdeg1', ?_⟩
      by_cases hgt : Z.card > q
      · simp only [hgt, ↓reduceIte] at hdeg_z; omega
      · simp only [hgt, ↓reduceIte] at hdeg_z; omega
  obtain ⟨S, hSN, hScard, hdeg1, hsum⟩ := hstrong h₀ hh₀
  exact ⟨S, hSN, hScard, hdeg1, by omega⟩

/-- Sink peeling: if `|N| ≤ q`, for every `h₀ ≤ |N|` there exists `S ⊆ N` of size `h₀`
with NO arcs from `S` into `N \ S` (`O_z ∩ (N \ S) = ∅` for all `z ∈ S`). -/
lemma sink_peeling {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (D : Digraph V) (hQF : QFree q D) (N : Finset V) (hN : N.card ≤ q)
    {h₀ : ℕ} (hh₀ : h₀ ≤ N.card) :
    ∃ S ⊆ N, S.card = h₀ ∧ ∀ z ∈ S, D.out z ∩ (N \ S) = ∅ := by
  induction h₀ with
  | zero => exact ⟨∅, Finset.empty_subset N, rfl, by simp⟩
  | succ h ih =>
    obtain ⟨S, hSN, hScard, hzero⟩ := ih (by omega)
    set Z := N \ S
    have hZcard : Z.card = N.card - h := by rw [card_sdiff_sub hSN, hScard]
    have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hzZ, hzempty⟩ := exists_sink_of_card_le D hQF Z hZne (by omega)
    have hzN : z ∈ N := (Finset.mem_sdiff.mp hzZ).1
    have hzS : z ∉ S := (Finset.mem_sdiff.mp hzZ).2
    let S' := insert z S
    have hZ'_sub : N \ S' ⊆ Z := Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert z S)
    refine ⟨S', Finset.insert_subset hzN hSN, by rw [Finset.card_insert_of_notMem hzS, hScard], ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · exact Finset.subset_empty.mp (hzempty ▸ Finset.inter_subset_inter Subset.rfl hZ'_sub)
    · exact Finset.subset_empty.mp (hzero w hwS ▸ Finset.inter_subset_inter Subset.rfl hZ'_sub)

/-- **§1.2 Table-Free Sparse Wedge Theorem (`CH(q, r)` for all `q ≥ 2 * r - 2`).** -/
theorem CH_sparse_wedge {q r : ℕ} (hr1 : 1 ≤ r) (hq : 2 * r - 2 ≤ q) : CH q r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr_le1 : r = 1
    · subst hr_le1; exact CH_deg_one q
    by_cases hr_le2 : r = 2
    · subst hr_le2
      by_cases hq3 : 3 ≤ q
      · exact CH_deg_two hq3
      · have hq2 : q = 2 := by omega
        subst hq2
        intro V _ _ _ D hQF hdeg
        by_contra hle; push Not at hle
        have hn : Fintype.card V ≤ 4 := by omega
        have harcs : 2 * Fintype.card V ≤ ∑ v : V, (D.out v).card := by
          calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun v _ => hdeg v
        have hsum_pair : ∑ v : V, (D.out v).card ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
          have hdisj : 2 * ∑ v : V, (D.out v).card ≤ Fintype.card V * (Fintype.card V - 1) := by
            have := sum_puncBall_pair_le hQF (m := 1) (l := 1) (by omega)
            rw [Finset.sum_add_distrib] at this
            simpa [puncBall_one, two_mul] using this
          omega
        have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
        have h2 : 2 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) / 2 :=
          le_trans harcs hsum_pair
        interval_cases hcardV : Fintype.card V <;> simp_all
    have hr3 : 3 ≤ r := by omega
    have hq4 : 4 ≤ q := by omega
    let d : ℕ := r - 1
    have hCHd : CH q d := ih d (by omega) (by omega) (by omega)
    intro V _ _ _ D hQF hdeg
    by_contra hle; push Not at hle
    obtain ⟨C, hCne, H, hHQF, hHreg, hHSC, hCcard⟩ := terminal_regular_reduction D hQF hdeg
    have : Nonempty C := ⟨⟨hCne.choose, hCne.choose_spec⟩⟩
    let m : ℕ := q / 2
    let l : ℕ := q - m
    have hml : m + l = q := by omega
    have h2l : 2 * (l - 2) ≤ q - 3 := by omega
    have hfloor : ∀ j, 1 ≤ j → j ≤ l → ∀ v : C, r * j ≤ (puncBall H v j).card := by
      intro j hj1 hjl
      induction j using Nat.strong_induction_on with
      | h j ihj =>
        intro v
        cases j with
        | zero => omega
        | succ j'0 =>
          cases j'0 with
          | zero => rw [puncBall_one, hHreg v, Nat.zero_add, mul_one]
          | succ j' =>
            have hP1 : r * (j' + 1) ≤ (puncBall H v (j' + 1)).card :=
              ihj (j' + 1) (by omega) (by omega) (by omega) v
            set k := j'
            set U := puncBall H v k
            set P1 := puncBall H v (k + 1)
            set P2 := puncBall H v (k + 2)
            set N := P1 \ U
            set T := P2 \ P1
            have hU_sub_P1 : U ⊆ P1 := puncBall_mono H v (by omega)
            have hP1_sub_P2 : P1 ⊆ P2 := puncBall_mono H v (by omega)
            have hP1_eq : P1.card = U.card + N.card := by
              rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
                Finset.union_sdiff_of_subset hU_sub_P1]
            have hP2_eq : P2.card = P1.card + T.card := by
              rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
                Finset.union_sdiff_of_subset hP1_sub_P2]
            have hU_floor : r * k ≤ U.card := by
              by_cases hk0 : k = 0
              · simp [hk0]
              · exact ihj k (by omega) (by omega) (by omega) v
            have hP1_not : v ∉ P1 := puncBall_not_self hHQF v (by omega)
            have hP1_prop : P1 ≠ Finset.univ := fun heq => hP1_not (heq ▸ mem_univ v)
            have hP1_ne : P1.Nonempty := Finset.card_pos.mp (by nlinarith only [hP1, hr3])
            obtain ⟨u_ex, huP1, w_ex, hwP1, huw⟩ := hHSC.exists_exit hP1_ne hP1_prop
            have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr
              ⟨w_ex, Finset.mem_sdiff.mpr ⟨puncBall_out_subset H v (k + 1) huP1 huw, hwP1⟩⟩
            by_contra hlt; push Not at hlt
            set x : ℕ := U.card - r * k
            set e : ℕ := P1.card - r * (k + 1)
            have hUx : U.card = r * k + x := by omega
            have hP1e : P1.card = r * (k + 1) + e := by omega
            have hTe : T.card + e < r := by
              have : r * (k + 1 + 1) = r * (k + 1) + r := by ring
              omega
            have he_le : e ≤ r - 2 := by omega
            have hN_eq : N.card + x = r + e := by
              have : r * (k + 1) = r * k + r := by ring
              omega
            have hN_le_q : N.card ≤ q := by omega
            have hN_pos : 1 ≤ N.card := by
              by_cases hk0 : k = 0
              · have : U = ∅ := by simp [U, hk0, puncBall]
                have hP1c : P1.card = r := by
                  change (puncBall H v (k + 1)).card = r
                  rw [hk0, puncBall_one, hHreg v]
                have : N.card = r := by rw [hP1_eq, this, Finset.card_empty, zero_add] at hP1c; exact hP1c
                omega
              · have hU_not : v ∉ U := puncBall_not_self hHQF v (by omega)
                have hU_ne : U.Nonempty := Finset.card_pos.mp
                  (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hU_floor)
                obtain ⟨a, haU, b, hbU, hab⟩ := hHSC.exists_exit hU_ne (fun heq => hU_not (heq ▸ mem_univ v))
                exact Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨puncBall_out_subset H v k haU hab, hbU⟩⟩
            set h₀ : ℕ := max 1 (N.card - 1)
            have hh₀_le : h₀ ≤ N.card := by omega
            obtain ⟨S, hSN, hScard, hSzero⟩ := sink_peeling H hHQF N hN_le_q hh₀_le
            set X := U ∪ S
            have hUS_disj : Disjoint U S :=
              Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hSN h2)).2 h1
            have hXcard : X.card = U.card + h₀ := by rw [Finset.card_union_of_disjoint hUS_disj, hScard]
            have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
            have hU_deg : ∀ u ∈ U, d ≤ (H.out u ∩ X).card := fun u hu => by
              have hout_P1 : H.out u ⊆ P1 := by
                by_cases hk0 : k = 0
                · simp [U, hk0, puncBall] at hu
                · exact puncBall_out_subset H v k hu
              have hsub : H.out u ⊆ (H.out u ∩ X) ∪ (N \ S) := fun z hz => by
                have hzP1 : z ∈ P1 := hout_P1 hz
                by_cases hzU : z ∈ U
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_union_left _ hzU⟩)
                · have hzN : z ∈ N := Finset.mem_sdiff.mpr ⟨hzP1, hzU⟩
                  by_cases hzS : z ∈ S
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_union_right _ hzS⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzN, hzS⟩)
              have hNS : (N \ S).card ≤ 1 := by rw [card_sdiff_sub hSN, hScard]; omega
              have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
              have := hHreg u; omega
            have hS_deg : ∀ z ∈ S, e + 1 ≤ (H.out z ∩ X).card := fun z hz => by
              have hzP1 : z ∈ P1 := (Finset.mem_sdiff.mp (hSN hz)).1
              have hout_P2 : H.out z ⊆ P2 := puncBall_out_subset H v (k + 1) hzP1
              have hsub : H.out z ⊆ (H.out z ∩ X) ∪ T := fun y hy => by
                have hyP2 : y ∈ P2 := hout_P2 hy
                by_cases hyP1 : y ∈ P1
                · by_cases hyU : y ∈ U
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, Finset.mem_union_left _ hyU⟩)
                  · have hyN : y ∈ N := Finset.mem_sdiff.mpr ⟨hyP1, hyU⟩
                    by_cases hyS : y ∈ S
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, Finset.mem_union_right _ hyS⟩)
                    · exfalso
                      have : y ∈ H.out z ∩ (N \ S) := Finset.mem_inter.mpr ⟨hy, Finset.mem_sdiff.mpr ⟨hyN, hyS⟩⟩
                      rw [hSzero z hz] at this; exact Finset.notMem_empty y this
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyP2, hyP1⟩)
              have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
              have := hHreg z; omega
            have hsucc : ∀ z ∈ X, (H.out z ∩ X).Nonempty := fun z hz => by
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact Finset.card_pos.mp (by have := hU_deg z h1; omega)
              · exact Finset.card_pos.mp (by have := hS_deg z h2; omega)
            have hbd := twin_completion_bound hCHd H hHQF X hXne hsucc
            have hsum_def : h₀ + ∑ z ∈ X, (d - (H.out z ∩ X).card) ≤ h₀ * (d - e) := by
              rw [Finset.sum_union hUS_disj]
              have h0U : ∑ u ∈ U, (d - (H.out u ∩ X).card) = 0 :=
                Finset.sum_eq_zero fun u hu => by have := hU_deg u hu; omega
              have hleS : ∑ z ∈ S, (d - (H.out z ∩ X).card) ≤ ∑ _z ∈ S, (d - e - 1) :=
                Finset.sum_le_sum fun z hz => by have := hS_deg z hz; omega
              rw [h0U, zero_add]
              have hS_sum : ∑ _z ∈ S, (d - e - 1) = h₀ * (d - e - 1) := by simp [hScard]
              have hcomb : h₀ + h₀ * (d - e - 1) = h₀ * (d - e) := by
                have : 1 + (d - e - 1) = d - e := by omega
                calc h₀ + h₀ * (d - e - 1) = h₀ * (1 + (d - e - 1)) := by ring
                  _ = h₀ * (d - e) := by rw [this]
              omega
            have htot_d2 : x + h₀ * (d - e) ≤ d * d := by
              by_cases hN2 : 2 ≤ N.card
              · have hh : h₀ = d + e - x := by omega
                rw [hh]
                zify [show e ≤ d by omega, show x ≤ d + e by omega]
                have hx_nn : (0 : ℤ) ≤ x := Int.natCast_nonneg x
                have hde : (e : ℤ) ≤ d - 1 := by omega
                have hid : (d : ℤ) * d - (x + (d + e - x) * (d - e)) =
                    (e : ℤ) * e + x * (d - 1 - e) := by ring
                have ht1 : (0 : ℤ) ≤ (e : ℤ) * e := mul_self_nonneg _
                have ht2 : (0 : ℤ) ≤ (x : ℤ) * (d - 1 - e) := mul_nonneg hx_nn (by linarith only [hde])
                linarith only [hid, ht1, ht2]
              · have hN1 : N.card = 1 := by omega
                have hh : h₀ = 1 := by omega
                rw [hh, one_mul]
                have hx_eq : x = r + e - 1 := by omega
                zify [show e ≤ d by omega]
                have hd_z : (d : ℤ) = r - 1 := by omega
                have hx_z : (x : ℤ) = d + e := by omega
                have hid : (d : ℤ) * d - (x + (d - e)) = (d : ℤ) * (d - 2) := by
                  rw [hx_z]; ring
                have ht : (0 : ℤ) ≤ (d : ℤ) * (d - 2) :=
                  mul_nonneg (by omega) (by omega)
                linarith only [hid, ht]
            have hkey : r * k + d * d ≤ q * d := by
              have hk_le : 2 * k ≤ q - 3 := by omega
              have h2 : 2 * (r * k + d * d) ≤ 2 * (q * d) := by
                have hmul1 : r * (2 * k) ≤ r * (q - 3) := Nat.mul_le_mul_left r hk_le
                have hrk : 2 * (r * k) = r * (2 * k) := by ring
                zify [show 1 ≤ r by omega, show 3 ≤ q by omega, show 2 ≤ 2 * r by omega] at hmul1 hrk hq ⊢
                have hd_z : (d : ℤ) = r - 1 := by omega
                have hid : 2 * (q : ℤ) * d - ((d + 1) * (q - 3) + 2 * d * d) =
                    (d - 1) * (q - 2 * d) + d + 3 := by ring
                have hq2d : (0 : ℤ) ≤ q - 2 * d := by linarith only [hq, hd_z]
                have ht1 : (0 : ℤ) ≤ ((d : ℤ) - 1) * (q - 2 * d) := mul_nonneg (by omega) hq2d
                have hsub : ((d : ℤ) + 1) * (q - 3) = (r : ℤ) * (q - 3) := by rw [hd_z]; ring
                linarith only [hid, ht1, hmul1, hrk, hsub, show (2 : ℤ) ≤ d by omega]
              omega
            omega
    have hsum := sum_puncBall_pair_le hHQF (by omega : m + l ≤ q)
    have hlow : Fintype.card C * (q * r) ≤
        ∑ v : C, ((puncBall H v m).card + (puncBall H v l).card) := by
      calc Fintype.card C * (q * r)
          = ∑ _v : C, (r * m + r * l) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_add, hml, mul_comm q r]
        _ ≤ _ := Finset.sum_le_sum fun v _ =>
            Nat.add_le_add (hfloor m (by omega) (by omega) v) (hfloor l (by omega) le_rfl v)
    have hpos : 0 < Fintype.card C := Fintype.card_pos
    have hle1 : q * r ≤ Fintype.card C - 1 := Nat.le_of_mul_le_mul_left (le_trans hlow hsum) hpos
    have hC_le : Fintype.card C ≤ q * r := by
      have : Fintype.card C = C.card := Fintype.card_coe C
      omega
    omega

end SparseWedge

/-! ### 2. Crossing `q = r`: common-exit cycles, simultaneous floor `(5)–(9)`, repayment `(10)–(11)` -/

section SubdiagonalCrossing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **§2.2 Cycle with common exits `W ∈ W_cal` (only for `r = q + 1`):**
An induced directed cycle of size `q + 1` whose vertices all share the exact same `q`
external out-neighbors. -/
structure CommonExitCycle (q : ℕ) (D : Digraph V) (W : Finset V) : Prop where
  card_eq : W.card = q + 1
  cyc_unique : ∀ v ∈ W, ∃ u ∈ W, D.out v ∩ W = {u}
  common_ext : ∃ E : Finset V, E.card = q ∧ Disjoint E W ∧ ∀ v ∈ W, D.out v \ W = E

/-- The common external exit set `E(W)` of a `CommonExitCycle`. -/
noncomputable def CommonExitCycle.extSet {q : ℕ} {D : Digraph V} {W : Finset V}
    (hW : CommonExitCycle q D W) : Finset V :=
  hW.common_ext.choose

omit [Fintype V] in
lemma CommonExitCycle.extSet_card {q : ℕ} {D : Digraph V} {W : Finset V}
    (hW : CommonExitCycle q D W) : hW.extSet.card = q :=
  hW.common_ext.choose_spec.1

omit [Fintype V] in
lemma CommonExitCycle.extSet_disjoint {q : ℕ} {D : Digraph V} {W : Finset V}
    (hW : CommonExitCycle q D W) : Disjoint hW.extSet W :=
  hW.common_ext.choose_spec.2.1

omit [Fintype V] in
lemma CommonExitCycle.extSet_eq {q : ℕ} {D : Digraph V} {W : Finset V}
    (hW : CommonExitCycle q D W) {v : V} (hv : v ∈ W) : D.out v \ W = hW.extSet :=
  hW.common_ext.choose_spec.2.2 v hv

omit [Fintype V] in
/-- In a `q`-free digraph (`q ≥ 2`), distinct `CommonExitCycle`s are **pairwise disjoint**! -/
theorem commonExitCycle_disjoint {q : ℕ} (hq : 2 ≤ q) {D : Digraph V} (hQF : QFree q D)
    {W₁ W₂ : Finset V} (h₁ : CommonExitCycle q D W₁) (h₂ : CommonExitCycle q D W₂)
    (hne : W₁ ≠ W₂) : Disjoint W₁ W₂ := by
  have hstep : ∀ v, v ∈ W₁ → v ∈ W₂ →
      ∀ u₁ u₂, D.out v ∩ W₁ = {u₁} → D.out v ∩ W₂ = {u₂} → u₁ = u₂ := by
    intro v hv₁ hv₂ u₁ u₂ hu₁ hu₂
    by_contra hu_ne
    have hvu₁ : u₁ ∈ D.out v := (Finset.mem_inter.mp (hu₁ ▸ Finset.mem_singleton_self u₁)).1
    have hvu₂ : u₂ ∈ D.out v := (Finset.mem_inter.mp (hu₂ ▸ Finset.mem_singleton_self u₂)).1
    have hu₁W₁ : u₁ ∈ W₁ := (Finset.mem_inter.mp (hu₁ ▸ Finset.mem_singleton_self u₁)).2
    have hu₂W₂ : u₂ ∈ W₂ := (Finset.mem_inter.mp (hu₂ ▸ Finset.mem_singleton_self u₂)).2
    have hu₁_not2 : u₁ ∉ W₂ := fun h => hu_ne (Finset.mem_singleton.mp (hu₂ ▸ Finset.mem_inter.mpr ⟨hvu₁, h⟩))
    have hu₂_not1 : u₂ ∉ W₁ := fun h => hu_ne (Finset.mem_singleton.mp (hu₁ ▸ Finset.mem_inter.mpr ⟨hvu₂, h⟩)).symm
    have hu₁_ext : u₁ ∈ h₂.extSet := h₂.extSet_eq hv₂ ▸ Finset.mem_sdiff.mpr ⟨hvu₁, hu₁_not2⟩
    have hu₂_ext : u₂ ∈ h₁.extSet := h₁.extSet_eq hv₁ ▸ Finset.mem_sdiff.mpr ⟨hvu₂, hu₂_not1⟩
    have h12 : u₂ ∈ D.out u₁ := (Finset.mem_sdiff.mp (h₁.extSet_eq hu₁W₁ ▸ hu₂_ext)).1
    have h21 : u₁ ∈ D.out u₂ := (Finset.mem_sdiff.mp (h₂.extSet_eq hu₂W₂ ▸ hu₁_ext)).1
    exact hQF.oriented hq h12 h21
  have hcyc_reach : ∀ {W : Finset V}, CommonExitCycle q D W →
      ∀ v (hv : v ∈ W) w (hw : w ∈ W), ∃ k, k ≤ q ∧ Walk (induced D W) k ⟨v, hv⟩ ⟨w, hw⟩ := by
    intro W hW v hv w hw
    have hnext : ∀ x : W, ∃ y : W, y.1 ∈ D.out x.1 ∧ D.out x.1 ∩ W = {y.1} := fun x => by
      obtain ⟨u, huW, huEq⟩ := hW.cyc_unique x.1 x.2
      exact ⟨⟨u, huW⟩, (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).1, huEq⟩
    let nxt : W → W := fun x => (hnext x).choose
    have hnxt_out : ∀ x : W, (nxt x).1 ∈ D.out x.1 := fun x => (hnext x).choose_spec.1
    have hnxt_walk : ∀ t (x : W), Walk D t x.1 (nxt^[t] x).1 := by
      intro t; induction t with
      | zero => intro x; exact Walk.nil x.1
      | succ t ih =>
        intro x; simp only [Function.iterate_succ_apply]
        exact Walk.cons (hnxt_out x) (ih (nxt x))
    have hinj : Function.Injective (fun t : Fin (q + 1) => nxt^[t.1] ⟨v, hv⟩) := by
      intro a b hab
      by_contra hne_ab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
      · have hw1 : Walk D (b.1 - a.1) (nxt^[a.1] ⟨v, hv⟩).1 (nxt^[b.1] ⟨v, hv⟩).1 := by
          have := hnxt_walk (b.1 - a.1) (nxt^[a.1] ⟨v, hv⟩)
          rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le] at this
        change nxt^[a.1] ⟨v, hv⟩ = nxt^[b.1] ⟨v, hv⟩ at hab
        rw [← hab] at hw1
        exact hQF (b.1 - a.1) (by omega) (by omega) _ hw1
      · have hw1 : Walk D (a.1 - b.1) (nxt^[b.1] ⟨v, hv⟩).1 (nxt^[a.1] ⟨v, hv⟩).1 := by
          have := hnxt_walk (a.1 - b.1) (nxt^[b.1] ⟨v, hv⟩)
          rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le] at this
        change nxt^[a.1] ⟨v, hv⟩ = nxt^[b.1] ⟨v, hv⟩ at hab
        rw [hab] at hw1
        exact hQF (a.1 - b.1) (by omega) (by omega) _ hw1
    have hsurj : Function.Surjective (fun t : Fin (q + 1) => nxt^[t.1] ⟨v, hv⟩) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hW.card_eq]⟩ |>.2
    obtain ⟨t, ht⟩ := hsurj ⟨w, hw⟩
    refine ⟨t.1, by omega, ?_⟩
    have hwalk_ind : ∀ m (x : W), Walk (induced D W) m x (nxt^[m] x) := by
      intro m; induction m with
      | zero => intro x; exact Walk.nil x
      | succ m ih =>
        intro x; simp only [Function.iterate_succ_apply]
        exact Walk.cons (Finset.mem_filter.mpr ⟨mem_univ (nxt x), hnxt_out x⟩) (ih (nxt x))
    exact ht ▸ hwalk_ind t.1 ⟨v, hv⟩
  by_contra hndisj
  obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hndisj
  have hsub : W₁ ⊆ W₂ := fun w hw => by
    obtain ⟨k, _, hwalk⟩ := hcyc_reach h₁ v hv₁ w hw
    clear hcyc_reach
    have hwalk_ind : ∀ k' (a b : W₁), Walk (induced D W₁) k' a b → a.1 ∈ W₂ → b.1 ∈ W₂ := by
      intro k'; induction k' with
      | zero => intro a b hw' ha2; cases hw'; exact ha2
      | succ k' ih =>
        intro a b hw' ha2
        obtain ⟨mid, ham, hmb⟩ := hw'.exists_step
        obtain ⟨u₁, hu₁W, hu₁Eq⟩ := h₁.cyc_unique a.1 a.2
        obtain ⟨u₂, hu₂W, hu₂Eq⟩ := h₂.cyc_unique a.1 ha2
        have hmid_eq : mid.1 = u₁ := Finset.mem_singleton.mp
          (hu₁Eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ham).2, mid.2⟩)
        have hu_eq : u₁ = u₂ := hstep a.1 a.2 ha2 u₁ u₂ hu₁Eq hu₂Eq
        exact ih mid b hmb (hmid_eq ▸ hu_eq ▸ hu₂W)
    exact hwalk_ind k ⟨v, hv₁⟩ ⟨w, hw⟩ hwalk hv₂
  have heq : W₁ = W₂ := Finset.eq_of_subset_of_card_le hsub (by rw [h₁.card_eq, h₂.card_eq])
  exact hne heq

/-- Any `CommonExitCycle` in a `q`-free digraph (`q ≥ 2`) is an induced chordless `(q+1)`-cycle:
every vertex `v` reaches `j` distinct vertices inside `W` in `1 ≤ k ≤ j` steps for `j ≤ q`. -/
lemma CommonExitCycle.internal_reach_card {q : ℕ} (_hq : 2 ≤ q) {D : Digraph V} (hQF : QFree q D)
    {W : Finset V} (hW : CommonExitCycle q D W) {v : V} (hv : v ∈ W) {j : ℕ} (hj : j ≤ q) :
    j ≤ (puncBall D v j ∩ W).card := by
  have hnext : ∀ x : W, ∃ y : W, y.1 ∈ D.out x.1 ∧ D.out x.1 ∩ W = {y.1} := fun x => by
    obtain ⟨u, huW, huEq⟩ := hW.cyc_unique x.1 x.2
    exact ⟨⟨u, huW⟩, (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).1, huEq⟩
  let nxt : W → W := fun x => (hnext x).choose
  have hnxt_out : ∀ x : W, (nxt x).1 ∈ D.out x.1 := fun x => (hnext x).choose_spec.1
  have hnxt_walk : ∀ t (x : W), Walk D t x.1 (nxt^[t] x).1 := by
    intro t; induction t with
    | zero => intro x; exact Walk.nil x.1
    | succ t ih =>
      intro x; simp only [Function.iterate_succ_apply]
      exact Walk.cons (hnxt_out x) (ih (nxt x))
  let f : Fin j → V := fun t => (nxt^[t.1 + 1] ⟨v, hv⟩).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hw := hnxt_walk (b.1 - a.1) (nxt^[a.1 + 1] ⟨v, hv⟩)
      rw [← Function.iterate_add_apply, show b.1 - a.1 + (a.1 + 1) = b.1 + 1 by omega] at hw
      rw [show (nxt^[b.1 + 1] ⟨v, hv⟩).1 = (nxt^[a.1 + 1] ⟨v, hv⟩).1 from hab.symm] at hw
      exact hQF (b.1 - a.1) (by omega) (by omega) _ hw
    · have hw := hnxt_walk (a.1 - b.1) (nxt^[b.1 + 1] ⟨v, hv⟩)
      rw [← Function.iterate_add_apply, show a.1 - b.1 + (b.1 + 1) = a.1 + 1 by omega] at hw
      rw [show (nxt^[a.1 + 1] ⟨v, hv⟩).1 = (nxt^[b.1 + 1] ⟨v, hv⟩).1 from hab] at hw
      exact hQF (a.1 - b.1) (by omega) (by omega) _ hw
  have hsub : (Finset.univ : Finset (Fin j)).image f ⊆ puncBall D v j ∩ W := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
    exact Finset.mem_inter.mpr
      ⟨(mem_puncBall_iff D v (f t) j).mpr ⟨t.1 + 1, by omega, by omega, hnxt_walk (t.1 + 1) ⟨v, hv⟩⟩,
       (nxt^[t.1 + 1] ⟨v, hv⟩).2⟩
  calc j = (Finset.univ : Finset (Fin j)).card := by simp
    _ = ((Finset.univ : Finset (Fin j)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (puncBall D v j ∩ W).card := Finset.card_le_card hsub

/-- Exterior ball `S_j^W` for a `CommonExitCycle` `W`: vertices outside `W` reachable from `W`
in `1 ≤ k ≤ j` steps. -/
def extBall (D : Digraph V) (W : Finset V) : ℕ → Finset V
  | 0 => ∅
  | j + 1 => extBall D W j ∪ ((W.biUnion D.out \ W) ∪ ((extBall D W j).biUnion D.out \ W))

omit [Fintype V] in
lemma mem_extBall_iff {q : ℕ} {D : Digraph V} (_hQF : QFree q D)
    {W : Finset V} (_hW : CommonExitCycle q D W) {j : ℕ} (hj : j ≤ q) (w : V) :
    w ∈ extBall D W j ↔ w ∉ W ∧ ∃ v ∈ W, ∃ k, 1 ≤ k ∧ k ≤ j ∧ Walk D k v w := by
  induction j generalizing w with
  | zero => simp [extBall]
  | succ j ih =>
    simp only [extBall, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, ih (by omega)]
    constructor
    · rintro (⟨hwW, v, hv, k, h1, h2, hwalk⟩ | ⟨⟨v, hv, hvw⟩, hwW⟩ | ⟨⟨x, ⟨_, v, hv, k, h1, h2, hwalk⟩, hxw⟩, hwW⟩)
      · exact ⟨hwW, v, hv, k, h1, by omega, hwalk⟩
      · exact ⟨hwW, v, hv, 1, le_rfl, by omega, Walk.cons hvw (Walk.nil w)⟩
      · exact ⟨hwW, v, hv, k + 1, by omega, by omega, hwalk.snoc hxw⟩
    · rintro ⟨hwW, v, hv, k, h1, h2, hwalk⟩
      by_cases hkj : k ≤ j
      · exact Or.inl ⟨hwW, v, hv, k, h1, hkj, hwalk⟩
      · have hk : k = j + 1 := by omega
        subst hk
        cases j with
        | zero =>
          obtain ⟨x, hvx, hxw⟩ := hwalk.exists_step
          cases hxw
          exact Or.inr (Or.inl ⟨⟨v, hv, hvx⟩, hwW⟩)
        | succ j' =>
          obtain ⟨x, hvx, hxw⟩ := hwalk.snoc_split
          by_cases hxW : x ∈ W
          · exact Or.inr (Or.inl ⟨⟨x, hxW, hxw⟩, hwW⟩)
          · exact Or.inr (Or.inr ⟨⟨x, ⟨hxW, v, hv, j' + 1, by omega, le_rfl, hvx⟩, hxw⟩, hwW⟩)

omit [Fintype V] in
/-- **Key common-exit property (§2.2):** any vertex `w ∈ extBall D W j` (`j ≤ q`) is reachable
from **every** `v ∈ W` in `1 ≤ k ≤ j` steps! -/
lemma extBall_reach_from_any {q : ℕ} {D : Digraph V} (hQF : QFree q D)
    {W : Finset V} (hW : CommonExitCycle q D W) {j : ℕ} (hj : j ≤ q)
    {w : V} (hw : w ∈ extBall D W j) {v : V} (hv : v ∈ W) :
    ∃ k, 1 ≤ k ∧ k ≤ j ∧ Walk D k v w := by
  obtain ⟨hwW, u, huW, k, hk1, hkj, hwalk⟩ := (mem_extBall_iff hQF hW hj w).mp hw
  -- Walk from `u ∈ W` to `w ∉ W` leaves `W` for the last time at some `u' ∈ W` into `e ∈ extSet`.
  have hlast : ∃ u' ∈ W, ∃ e ∈ hW.extSet, ∃ k', k' + 1 ≤ k ∧ Walk D k' e w := by
    induction k generalizing u with
    | zero => omega
    | succ k ih =>
      obtain ⟨x, hux, hxw⟩ := hwalk.exists_step
      by_cases hxW : x ∈ W
      · have hk1' : 1 ≤ k := by
          cases k with
          | zero => cases hxw; exact absurd hxW hwW
          | succ _ => omega
        obtain ⟨u', hu'W, e, he, k', hk', hrest⟩ := ih x hxW hk1' (by omega) hxw
        exact ⟨u', hu'W, e, he, k', by omega, hrest⟩
      · have hxE : x ∈ hW.extSet := hW.extSet_eq huW ▸ Finset.mem_sdiff.mpr ⟨hux, hxW⟩
        exact ⟨u, huW, x, hxE, k, by omega, hxw⟩
  obtain ⟨_, _, e, heE, k', hk', hrest⟩ := hlast
  have hve : e ∈ D.out v := (Finset.mem_sdiff.mp (hW.extSet_eq hv ▸ heE)).1
  exact ⟨k' + 1, by omega, by omega, Walk.cons hve hrest⟩

omit [Fintype V] in
/-- No vertex in `extBall D W j` (`j + 1 ≤ q`) has an arc back into `W`! -/
lemma extBall_no_return {q : ℕ} {D : Digraph V} (hQF : QFree q D)
    {W : Finset V} (hW : CommonExitCycle q D W) {j : ℕ} (hj : j + 1 ≤ q)
    {w : V} (hw : w ∈ extBall D W j) {v : V} (hv : v ∈ W) : v ∉ D.out w := by
  intro hwv
  obtain ⟨k, hk1, hkj, hwalk⟩ := extBall_reach_from_any hQF hW (by omega) hw hv
  exact hQF (k + 1) (by omega) (by omega) v (hwalk.snoc hwv)

omit [Fintype V] in
lemma extBall_one {q : ℕ} {D : Digraph V} {W : Finset V} (hW : CommonExitCycle q D W)
    (hWne : W.Nonempty) : extBall D W 1 = hW.extSet := by
  ext w; simp only [extBall, Finset.empty_union, Finset.biUnion_empty, Finset.empty_sdiff,
    Finset.union_empty, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v, hv, hvw⟩, hwW⟩
    exact hW.extSet_eq hv ▸ Finset.mem_sdiff.mpr ⟨hvw, hwW⟩
  · intro hwE
    obtain ⟨v, hv⟩ := hWne
    exact ⟨⟨v, hv, (Finset.mem_sdiff.mp (hW.extSet_eq hv ▸ hwE)).1⟩,
      Finset.disjoint_left.mp hW.extSet_disjoint hwE⟩

omit [Fintype V] in
lemma extBall_mono {D : Digraph V} (W : Finset V) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    extBall D W j₁ ⊆ extBall D W j₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

omit [Fintype V] in
lemma extBall_out_subset {q : ℕ} {D : Digraph V} (hQF : QFree q D)
    {W : Finset V} (hW : CommonExitCycle q D W) {j : ℕ} (hj : j + 1 ≤ q)
    {w : V} (hw : w ∈ extBall D W j) : D.out w ⊆ extBall D W (j + 1) := by
  intro z hz
  have hzW : z ∉ W := fun h => extBall_no_return hQF hW hj hw h hz
  exact Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨w, hw, hz⟩, hzW⟩))

omit [Fintype V] in
lemma extBall_disjoint_W {q : ℕ} {D : Digraph V} (hQF : QFree q D)
    {W : Finset V} (hW : CommonExitCycle q D W) {j : ℕ} (hj : j ≤ q) :
    Disjoint (extBall D W j) W := by
  rw [Finset.disjoint_left]; intro w hw hwW
  exact ((mem_extBall_iff hQF hW hj w).mp hw).1 hwW

/-- For `v ∈ W ∈ W_cal` and `j ≤ q`, `|P_j(v)| ≥ j + |extBall D W j|`! -/
lemma CommonExitCycle.puncBall_card_ge {q : ℕ} (hq : 2 ≤ q) {D : Digraph V} (hQF : QFree q D)
    {W : Finset V} (hW : CommonExitCycle q D W) {v : V} (hv : v ∈ W) {j : ℕ} (hj : j ≤ q) :
    j + (extBall D W j).card ≤ (puncBall D v j).card := by
  have h1 := hW.internal_reach_card hq hQF hv hj
  have hsub : (puncBall D v j ∩ W) ∪ extBall D W j ⊆ puncBall D v j := by
    intro w hw; rcases Finset.mem_union.mp hw with hA | hB
    · exact (Finset.mem_inter.mp hA).1
    · obtain ⟨k, hk1, hkj, hwalk⟩ := extBall_reach_from_any hQF hW hj hB hv
      exact (mem_puncBall_iff D v w j).mpr ⟨k, hk1, hkj, hwalk⟩
  have hdisj : Disjoint (puncBall D v j ∩ W) (extBall D W j) :=
    Finset.disjoint_left.mpr fun w hA hB =>
      Finset.disjoint_left.mp (extBall_disjoint_W hQF hW hj) hB (Finset.mem_inter.mp hA).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

/-- Unified layer sequence `S_j` for both ordinary roots (`c = 0`) and `W ∈ W_cal` (`c = 1`). -/
inductive RootKind (q : ℕ) (D : Digraph V) where
  | single (v : V)
  | cycle (W : Finset V) (hW : CommonExitCycle q D W)

def RootKind.c {q : ℕ} {D : Digraph V} : RootKind q D → ℕ
  | .single _ => 0
  | .cycle _ _ => 1

def RootKind.ball {q : ℕ} {D : Digraph V} : RootKind q D → ℕ → Finset V
  | .single v, j => puncBall D v j
  | .cycle W _, j => extBall D W j

def RootKind.layer {q : ℕ} {D : Digraph V} (rk : RootKind q D) (j : ℕ) : Finset V :=
  rk.ball j \ rk.ball (j - 1)

def RootKind.isWLayer {q : ℕ} {D : Digraph V} (rk : RootKind q D) (i : ℕ) : Prop :=
  CommonExitCycle q D (rk.layer i)

noncomputable def RootKind.debit {q : ℕ} {D : Digraph V} (rk : RootKind q D) (j : ℕ) : ℕ :=
  letI := Classical.decPred rk.isWLayer
  ((Finset.Ico 1 j).filter rk.isWLayer).card

lemma RootKind.debit_mono {q : ℕ} {D : Digraph V} (rk : RootKind q D) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    rk.debit j₁ ≤ rk.debit j₂ := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right h))

lemma RootKind.debit_le {q : ℕ} {D : Digraph V} (rk : RootKind q D) {j : ℕ} (_hj : 1 ≤ j) :
    rk.debit j ≤ j - 1 := by
  classical
  calc rk.debit j ≤ (Finset.Ico 1 j).card := Finset.card_filter_le _ _
    _ = j - 1 := by simp

lemma RootKind.debit_succ {q : ℕ} {D : Digraph V} (rk : RootKind q D) {j : ℕ} (hj : 1 ≤ j)
    [Decidable (rk.isWLayer j)] :
    rk.debit (j + 1) = rk.debit j + (if rk.isWLayer j then 1 else 0) := by
  classical
  have hI : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  unfold RootKind.debit
  have hsub : ∀ p : ℕ → Prop, ∀ (dp : DecidablePred p),
      (@Finset.filter _ p dp (Finset.Ico 1 (j + 1))).card =
      (@Finset.filter _ p dp (Finset.Ico 1 j)).card + (@ite _ (p j) (dp j) 1 0) := fun p dp => by
    let _ := dp
    rw [hI, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rw [add_zero]
  convert hsub rk.isWLayer (Classical.decPred rk.isWLayer) using 2
  by_cases h : rk.isWLayer j <;> simp [h]

lemma RootKind.ball_mono {q : ℕ} {D : Digraph V} (rk : RootKind q D) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    rk.ball j₁ ⊆ rk.ball j₂ := by
  cases rk with
  | single v => exact puncBall_mono D v h
  | cycle W _ => exact extBall_mono W h

lemma RootKind.ball_out_subset {q : ℕ} {D : Digraph V} (hQF : QFree q D) (rk : RootKind q D)
    {j : ℕ} (hj : j + 1 ≤ q) {w : V} (hw : w ∈ rk.ball j) : D.out w ⊆ rk.ball (j + 1) := by
  cases rk with
  | single v => exact puncBall_out_subset D v j hw
  | cycle W hW => exact extBall_out_subset hQF hW hj hw

lemma RootKind.ball_proper {q : ℕ} {D : Digraph V} (hQF : QFree q D) (rk : RootKind q D)
    {j : ℕ} (hj : j ≤ q) : rk.ball j ≠ Finset.univ := by
  cases rk with
  | single v =>
    exact fun h => by
      change puncBall D v j = Finset.univ at h
      exact puncBall_not_self hQF v hj (h ▸ mem_univ v)
  | cycle W hW =>
    have hne : W.Nonempty := Finset.card_pos.mp (by rw [hW.card_eq]; omega)
    obtain ⟨w, hw⟩ := hne
    exact fun h => by
      change extBall D W j = Finset.univ at h
      exact Finset.disjoint_left.mp (extBall_disjoint_W hQF hW hj) (h ▸ mem_univ w) hw

lemma RootKind.ball_one_card {q r : ℕ} {D : Digraph V} (hreg : OutRegular r D)
    (hrq : r = q + 1 ∨ ∀ rk : RootKind q D, rk.c = 0) (rk : RootKind q D) :
    (rk.ball 1).card + rk.c = r := by
  cases rk with
  | single v => simp [RootKind.ball, RootKind.c, puncBall_one, hreg v]
  | cycle W hW =>
    have hne : W.Nonempty := Finset.card_pos.mp (by rw [hW.card_eq]; omega)
    rw [RootKind.ball, extBall_one hW hne, hW.extSet_card, RootKind.c]
    rcases hrq with rfl | h0
    · rfl
    · exfalso; have := h0 (.cycle W hW); simp [RootKind.c] at this

lemma RootKind.ball_eq_union_layers {q : ℕ} {D : Digraph V} (rk : RootKind q D) (k : ℕ) :
    rk.ball k = (Finset.Icc 1 k).biUnion rk.layer := by
  induction k with
  | zero =>
    cases rk <;> simp [RootKind.ball, puncBall, extBall]
  | succ k ih =>
    have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.biUnion_insert, ← ih]
    simp only [RootKind.layer, Nat.add_sub_cancel]
    ext w; simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hw => by by_cases h : w ∈ rk.ball k <;> [exact Or.inr h; exact Or.inl ⟨hw, h⟩],
      fun h => h.elim And.left (fun h => rk.ball_mono (by omega) h)⟩

lemma RootKind.layers_disjoint {q : ℕ} {D : Digraph V} (rk : RootKind q D) :
    ∀ {i₁ i₂ : ℕ}, i₁ ≠ i₂ → Disjoint (rk.layer i₁) (rk.layer i₂) := by
  intro i₁ i₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (rk.ball_mono (by omega) (Finset.mem_sdiff.mp h1).1)
  · rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (rk.ball_mono (by omega) (Finset.mem_sdiff.mp h2).1)

lemma RootKind.ball_card_eq_sum_layers {q : ℕ} {D : Digraph V} (rk : RootKind q D) (k : ℕ) :
    (rk.ball k).card = ∑ i ∈ Finset.Icc 1 k, (rk.layer i).card := by
  rw [rk.ball_eq_union_layers k, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne; exact rk.layers_disjoint hne

/-- **§2.4 Internal ball floor in `G'`:**
For any `q`-free digraph `G'` with minimum out-degree `≥ d` and `a + d - 2 ≤ q` (`a ≤ q`),
every vertex satisfies `|P_a^{G'}(v)| ≥ a * d`! -/
lemma internal_ball_floor {V' : Type*} [Fintype V'] [DecidableEq V'] {q d a : ℕ}
    (hCHd : CH q d) (hq : 2 ≤ q) (hd : 1 ≤ d) (had : a + d - 2 ≤ q) (_haq : a ≤ q)
    (G' : Digraph V') (hQF : QFree q G') (hdeg : ∀ v, d ≤ (G'.out v).card) :
    ∀ j ≤ a, ∀ v : V', j * d ≤ (puncBall G' v j).card := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro v
    cases j with
    | zero => simp
    | succ j'0 =>
      cases j'0 with
      | zero => rw [puncBall_one, Nat.zero_add, one_mul]; exact hdeg v
      | succ j' =>
        set i := j' + 1
        have hPi_ge : i * d ≤ (puncBall G' v i).card := ih i (by omega) (by omega) v
        set P := puncBall G' v i
        set Q := puncBall G' v (i + 1)
        set P0 := puncBall G' v (i - 1)
        set L := P \ P0
        set T := Q \ P
        have hP0_sub : P0 ⊆ P := puncBall_mono G' v (by omega)
        have hP_sub : P ⊆ Q := puncBall_mono G' v (by omega)
        have hP_card : P.card = P0.card + L.card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hP0_sub]
        have hQ_card : Q.card = P.card + T.card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hP_sub]
        have hP0_ge : (i - 1) * d ≤ P0.card := ih (i - 1) (by omega) (by omega) v
        by_contra hlt; push Not at hlt
        set x : ℕ := P.card - i * d
        have hPx : P.card = i * d + x := by omega
        have hTx : T.card + x < d := by nlinarith
        have hx_lt : x ≤ d - 1 := by omega
        have hL_le : L.card ≤ d + x := by
          have hid : i * d = (i - 1) * d + d := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ i)]
            rw [Nat.add_mul, one_mul]
          omega
        have hP_ne : P.Nonempty := Finset.card_pos.mp
          (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hd) hPi_ge)
        have hP_deg : ∀ w ∈ P, d - T.card ≤ (G'.out w ∩ P).card := fun w hw => by
          have hout_Q : G'.out w ⊆ Q := puncBall_out_subset G' v i hw
          have hsub : G'.out w ⊆ (G'.out w ∩ P) ∪ T := fun z hz => by
            by_cases hzP : z ∈ P
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzP⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hout_Q hz, hzP⟩)
          have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          have := hdeg w; omega
        have hP0_deg : ∀ w ∈ P0, d ≤ (G'.out w ∩ P).card := fun w hw => by
          have hout_P : G'.out w ⊆ P := by
            cases j' with
            | zero => simp [P0, i, puncBall] at hw
            | succ j'' => exact puncBall_out_subset G' v (j'' + 1) hw
          have : G'.out w ∩ P = G'.out w := Finset.inter_eq_left.mpr hout_P
          rw [this]; exact hdeg w
        have hsucc : ∀ w ∈ P, (G'.out w ∩ P).Nonempty := fun w hw =>
          Finset.card_pos.mp (by have := hP_deg w hw; omega)
        have hbd := twin_completion_bound hCHd G' hQF P hP_ne hsucc
        have hsum_def : ∑ w ∈ P, (d - (G'.out w ∩ P).card) ≤ L.card * (d - 1 - x) := by
          have hP_split : P = P0 ∪ L := (Finset.union_sdiff_of_subset hP0_sub).symm
          have hsum_u : ∑ w ∈ P, (d - (G'.out w ∩ P).card) =
              ∑ w ∈ P0, (d - (G'.out w ∩ P).card) + ∑ w ∈ L, (d - (G'.out w ∩ P).card) := by
            rw [← Finset.sum_union disjoint_sdiff_self_right, ← hP_split]
          have h0 : ∑ w ∈ P0, (d - (G'.out w ∩ P).card) = 0 :=
            Finset.sum_eq_zero fun w hw => by have := hP0_deg w hw; omega
          have hleL : ∑ w ∈ L, (d - (G'.out w ∩ P).card) ≤ ∑ _w ∈ L, (d - 1 - x) :=
            Finset.sum_le_sum fun w hw => by
              have := hP_deg w (Finset.mem_sdiff.mp hw).1; omega
          rw [hsum_u, h0, zero_add]; simpa using hleL
        have hpoly : i * d + x + (d + x) * (d - 1 - x) ≤ q * d := by
          have h1 : x + (d + x) * (d - 1 - x) ≤ d * (d - 1) := by
            zify [show 1 ≤ d by omega, show x ≤ d - 1 by omega]
            nlinarith [sq_nonneg (x : ℤ)]
          have h2 : i + d - 1 ≤ q := by omega
          calc i * d + x + (d + x) * (d - 1 - x)
              ≤ i * d + d * (d - 1) := by omega
            _ = (i + d - 1) * d := by
                zify [show 1 ≤ d by omega, show 1 ≤ i + d by omega]; ring
            _ ≤ q * d := Nat.mul_le_mul_right d h2
        have hmul : L.card * (d - 1 - x) ≤ (d + x) * (d - 1 - x) := Nat.mul_le_mul_right _ hL_le
        omega

/-- **§2.4 Abel summation for nonincreasing weights:**
If `G : ℕ → ℕ` is nondecreasing (`G t ≤ G (t + 1)`), `M : ℕ → ℕ` has prefix sums
`S i = ∑_{j ∈ Icc 1 i} M j ≥ s * i` for `1 ≤ i ≤ k`, then
`s * ∑_{t ∈ range k} G t ≤ ∑_{i ∈ Icc 1 k} M i * G (k - i)`. -/
lemma abel_nonincreasing_floor (s : ℕ) (M G : ℕ → ℕ)
    (hG_mono : ∀ t, G t ≤ G (t + 1)) (k : ℕ)
    (hS_ge : ∀ i, 1 ≤ i → i ≤ k → s * i ≤ ∑ j ∈ Finset.Icc 1 i, M j) :
    s * (∑ t ∈ Finset.range k, G t) ≤ ∑ i ∈ Finset.Icc 1 k, M i * G (k - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum_eq : ∑ i ∈ Finset.Icc 1 (k + 1), M i * G (k + 1 - i) =
        (∑ i ∈ Finset.Icc 1 k, M i * G (k - i)) +
        (∑ i ∈ Finset.Icc 1 k, M i * (G (k + 1 - i) - G (k - i))) + M (k + 1) * G 0 := by
      have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), Nat.sub_self]
      have hstep : ∀ i ∈ Finset.Icc 1 k,
          M i * G (k + 1 - i) = M i * G (k - i) + M i * (G (k + 1 - i) - G (k - i)) := by
        intro i hi; have hle := hG_mono (k - i)
        rw [show k - i + 1 = k + 1 - i by have := (Finset.mem_Icc.mp hi).2; omega] at hle
        rw [← Nat.mul_add, Nat.add_sub_of_le hle]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]; ring
    have hprefix : ∀ (f : ℕ → ℕ) (m : ℕ),
        (∀ i, 1 ≤ i → i ≤ m → s * i ≤ ∑ j ∈ Finset.Icc 1 i, M j) →
        s * (∑ i ∈ Finset.Icc 1 m, f i) ≤ ∑ i ∈ Finset.Icc 1 m, M i * (∑ j ∈ Finset.Icc i m, f j) := by
      intro f m hSm
      have hsw : ∑ i ∈ Finset.Icc 1 m, M i * (∑ j ∈ Finset.Icc i m, f j) =
          ∑ j ∈ Finset.Icc 1 m, (∑ i ∈ Finset.Icc 1 j, M i) * f j := by
        calc ∑ i ∈ Finset.Icc 1 m, M i * (∑ j ∈ Finset.Icc i m, f j)
            = ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 m, if i ≤ j then M i * f j else 0 :=
              Finset.sum_congr rfl fun i hi => by
                rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j
                simp only [Finset.mem_Icc, Finset.mem_filter]
                have := (Finset.mem_Icc.mp hi).1; omega
          _ = ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 m, if i ≤ j then M i * f j else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j hj => by
              rw [Finset.sum_mul, ← Finset.sum_filter]; congr 1; ext i
              simp only [Finset.mem_Icc, Finset.mem_filter]
              have := (Finset.mem_Icc.mp hj).2; omega
      rw [hsw, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
      have h1 := hSm j hj1 hj2
      calc s * f j ≤ s * j * f j := by
            have := Nat.mul_le_mul_left s hj1
            exact Nat.mul_le_mul_right (f j) (by nlinarith)
        _ ≤ _ := Nat.mul_le_mul_right (f j) h1
    -- Even simpler direct Abel identity using `∑_{j=1}^i M_j ≥ s*i`!
    clear hsum_eq hprefix
    have habel : ∀ (m : ℕ),
        (∑ i ∈ Finset.Icc 1 m, M i * G (m - i)) =
        (∑ i ∈ Finset.Icc 1 m, M i) * G 0 +
        ∑ j ∈ Finset.Icc 1 (m - 1), (∑ i ∈ Finset.Icc 1 j, M i) * (G (m - j) - G (m - j - 1)) := by
      intro m
      have htel : ∀ i ∈ Finset.Icc 1 m,
          G (m - i) = G 0 + ∑ j ∈ Finset.Icc i (m - 1), (G (m - j) - G (m - j - 1)) := by
        intro i hi
        have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
        have hsum_t : ∀ t : ℕ, G t = G 0 + ∑ r ∈ Finset.range t, (G (r + 1) - G r) := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            rw [Finset.sum_range_succ, ← add_assoc, ← iht]
            exact (Nat.add_sub_of_le (hG_mono t)).symm
        rw [hsum_t (m - i)]; congr 1
        refine Finset.sum_bij (fun r _ => m - 1 - r) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega
        · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_range] at hr₁ hr₂; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨m - 1 - j, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro r hr; simp only [Finset.mem_range] at hr
          congr 1 <;> congr 1 <;> omega
      rw [Finset.sum_congr rfl fun i hi => by rw [htel i hi, Nat.mul_add], Finset.sum_add_distrib,
          ← Finset.sum_mul]
      congr 1
      calc ∑ i ∈ Finset.Icc 1 m, M i * ∑ j ∈ Finset.Icc i (m - 1), (G (m - j) - G (m - j - 1))
          = ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (m - 1),
              if i ≤ j then M i * (G (m - j) - G (m - j - 1)) else 0 :=
            Finset.sum_congr rfl fun i hi => by
              rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j
              simp only [Finset.mem_Icc, Finset.mem_filter]
              have := (Finset.mem_Icc.mp hi).1; omega
        _ = ∑ j ∈ Finset.Icc 1 (m - 1), ∑ i ∈ Finset.Icc 1 m,
              if i ≤ j then M i * (G (m - j) - G (m - j - 1)) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j hj => by
            rw [Finset.sum_mul, ← Finset.sum_filter]; congr 1; ext i
            simp only [Finset.mem_Icc, Finset.mem_filter]
            have := (Finset.mem_Icc.mp hj).2; omega
    have habel_s : ∀ (m : ℕ),
        (∑ t ∈ Finset.range m, s * G t) =
        (s * m) * G 0 +
        ∑ j ∈ Finset.Icc 1 (m - 1), (s * j) * (G (m - j) - G (m - j - 1)) := by
      intro m
      rw [← Finset.mul_sum]
      have htel : ∀ i ∈ Finset.Icc 1 m,
          G (m - i) = G 0 + ∑ j ∈ Finset.Icc i (m - 1), (G (m - j) - G (m - j - 1)) := by
        intro i hi
        have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
        have hsum_t : ∀ t : ℕ, G t = G 0 + ∑ r ∈ Finset.range t, (G (r + 1) - G r) := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            rw [Finset.sum_range_succ, ← add_assoc, ← iht]
            exact (Nat.add_sub_of_le (hG_mono t)).symm
        rw [hsum_t (m - i)]; congr 1
        refine Finset.sum_bij (fun r _ => m - 1 - r) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega
        · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_range] at hr₁ hr₂; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨m - 1 - j, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro r hr; simp only [Finset.mem_range] at hr
          congr 1 <;> congr 1 <;> omega
      have hbij : ∑ t ∈ Finset.range m, G t = ∑ i ∈ Finset.Icc 1 m, G (m - i) :=
        Finset.sum_bij (fun t _ => m - t)
          (fun t ht => by simp only [Finset.mem_range] at ht; simp only [Finset.mem_Icc]; omega)
          (fun t₁ ht₁ t₂ ht₂ heq => by simp only [Finset.mem_range] at ht₁ ht₂; omega)
          (fun i hi => by simp only [Finset.mem_Icc] at hi; exact ⟨m - i, by simp only [Finset.mem_range]; omega, by omega⟩)
          (fun t ht => by simp only [Finset.mem_range] at ht; congr 1; omega)
      rw [hbij, Finset.sum_congr rfl fun i hi => htel i hi, Finset.sum_add_distrib, Nat.mul_add]
      congr 1
      · simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]; ring
      · rw [Finset.mul_sum]
        calc ∑ i ∈ Finset.Icc 1 m, s * ∑ j ∈ Finset.Icc i (m - 1), (G (m - j) - G (m - j - 1))
            = ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (m - 1),
                if i ≤ j then s * (G (m - j) - G (m - j - 1)) else 0 :=
              Finset.sum_congr rfl fun i hi => by
                rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j
                simp only [Finset.mem_Icc, Finset.mem_filter]
                have := (Finset.mem_Icc.mp hi).1; omega
          _ = ∑ j ∈ Finset.Icc 1 (m - 1), ∑ i ∈ Finset.Icc 1 m,
                if i ≤ j then s * (G (m - j) - G (m - j - 1)) else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j hj => by
              rw [← Finset.sum_filter]
              have hf : (Finset.Icc 1 m).filter (fun i => i ≤ j) = Finset.Icc 1 j := by
                ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
                have := (Finset.mem_Icc.mp hj).2; omega
              rw [hf, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]; ring
    have hsum_s : s * (∑ t ∈ Finset.range (k + 1), G t) = ∑ t ∈ Finset.range (k + 1), s * G t :=
      Finset.mul_sum _ _ _
    rw [hsum_s, habel_s (k + 1), habel (k + 1)]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (hS_ge (k + 1) (by omega) le_rfl)) ?_
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
    exact Nat.mul_le_mul_right _ (hS_ge j hj1 (by omega))

private lemma q_L_big {q : ℕ} (hq : 4096 ≤ q) :
    let L : ℕ := q / 20
    10 * (q : ℤ) ^ 2 ≤ (q : ℤ) * ((L : ℤ) * ((L : ℤ) + 1)) := by
  intro L
  have hL_lo : (q : ℤ) - 19 ≤ 20 * L := by omega
  have hq_z : (4096 : ℤ) ≤ q := by omega
  have hmulL : ((q : ℤ) - 19) * ((q : ℤ) + 1) ≤ (20 * (L : ℤ)) * (20 * (L : ℤ) + 20) :=
    mul_le_mul hL_lo (by linarith only [hL_lo]) (by linarith only [hq_z]) (by linarith only [hL_lo, hq_z])
  have hmulL' : ((q : ℤ) - 19) * ((q : ℤ) + 1) ≤ 400 * ((L : ℤ) * ((L : ℤ) + 1)) := by
    linarith only [hmulL, show (20 * (L : ℤ)) * (20 * (L : ℤ) + 20) = 400 * ((L : ℤ) * ((L : ℤ) + 1)) by ring]
  have hqmul : (q : ℤ) * (((q : ℤ) - 19) * ((q : ℤ) + 1)) ≤ 400 * ((q : ℤ) * ((L : ℤ) * ((L : ℤ) + 1))) := by
    have := mul_le_mul_of_nonneg_left hmulL' (show (0 : ℤ) ≤ q by linarith only [hq_z])
    linarith only [this]
  have hquad : 4000 * (q : ℤ) ^ 2 ≤ (q : ℤ) * (((q : ℤ) - 19) * ((q : ℤ) + 1)) := by
    have hid : (q : ℤ) * (((q : ℤ) - 19) * ((q : ℤ) + 1)) - 4000 * (q : ℤ) ^ 2 =
        q * (q * (q - 4018) - 19) := by ring
    have ht1 : (19 : ℤ) ≤ q * (q - 4018) :=
      calc (19 : ℤ) ≤ q * 1 := by linarith only [hq_z]
        _ ≤ q * (q - 4018) := mul_le_mul_of_nonneg_left (by linarith only [hq_z]) (by linarith only [hq_z])
    have ht2 : (0 : ℤ) ≤ q * (q * (q - 4018) - 19) := mul_nonneg (by linarith only [hq_z]) (by linarith only [ht1])
    linarith only [hid, ht2]
  linarith only [hqmul, hquad]

/-- **§2.2–2.4 Simultaneous Layer Floor (`(5)`):**
In a strongly connected `r`-outregular `q`-free host with `q ≥ 4096` and `q/2 + 1 < r ≤ q + 1`,
every root sequence `rk : RootKind q D` (ordinary root with `c = 0` or `CommonExitCycle` with
`c = 1`) satisfies `|S_j| ≥ r * j - c - D_j ≥ s * j` for all `1 ≤ j ≤ J_* = ⌈q/2⌉ + 1`! -/
theorem simultaneous_layer_floor {q r : ℕ} (hq : 4096 ≤ q)
    (hr_lo : q / 2 + 1 < r) (hr_hi : r ≤ q + 1)
    (D : Digraph V) (hQF : QFree q D) (hreg : OutRegular r D) (hSC : StronglyConn D)
    (hW_only : r ≤ q → ∀ W : Finset V, ¬ CommonExitCycle q D W) :
    ∀ j, 1 ≤ j → j ≤ (q + 1) / 2 + 1 → ∀ rk : RootKind q D,
      r * j ≤ (rk.ball j).card + rk.c + rk.debit j := by
  let s : ℕ := r - 1
  let a : ℕ := q / 2
  let d : ℕ := q / 4
  let Jstar : ℕ := (q + 1) / 2 + 1
  have hCHd : CH q d := CH_sparse_wedge (by omega) (by omega)
  have hCH2 : CH q 2 := CH_sparse_wedge (by omega) (by omega)
  have hC_bound : d * d + q ≤ d * d + q := le_rfl
  intro j hj1 hjJ
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro rk
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero =>
        -- Base case `j = 1`.
        have hdeb : rk.debit 1 = 0 := by simp [RootKind.debit]
        rw [hdeb, add_zero, Nat.zero_add, mul_one]
        have h1 : (rk.ball 1).card + rk.c = r := rk.ball_one_card hreg (by
          by_cases heq : r = q + 1
          · exact Or.inl heq
          · right; intro rk'
            cases rk' with
            | single _ => rfl
            | cycle W hW => exact absurd hW (hW_only (by omega) W))
        omega
      | succ k =>
        -- First-failure argument at `j = k + 2 ≤ J_*`.
        by_contra hlt; push Not at hlt
        have hP1 : r * (k + 1) ≤ (rk.ball (k + 1)).card + rk.c + rk.debit (k + 1) :=
          ih (k + 1) (by omega) (by omega) (by omega) rk
        have h_earlier : ∀ j', 1 ≤ j' → j' ≤ k + 1 → ∀ rk' : RootKind q D,
            s * j' ≤ (rk'.ball j').card := fun j' h1 h2 rk' => by
          have h5 := ih j' (by omega) h1 (by omega) rk'
          have hdeb := rk'.debit_le h1
          have hc : rk'.c ≤ 1 := by cases rk' <;> simp [RootKind.c]
          have hsr : s * j' + j' = r * j' := by
            calc s * j' + j' = (s + 1) * j' := by ring
              _ = r * j' := by rw [show s + 1 = r by omega]
          omega
        set U := rk.ball k
        set P1 := rk.ball (k + 1)
        set P2 := rk.ball (k + 2)
        set N := rk.layer (k + 1)
        set T := rk.layer (k + 2)
        have hU_sub_P1 : U ⊆ P1 := rk.ball_mono (by omega)
        have hP1_sub_P2 : P1 ⊆ P2 := rk.ball_mono (by omega)
        have hP1_card : P1.card = U.card + N.card := by
          have h1 := card_sdiff_sub hU_sub_P1
          have h2 := Finset.card_le_card hU_sub_P1
          change N.card = P1.card - U.card at h1; omega
        have hP2_card : P2.card = P1.card + T.card := by
          have h1 := card_sdiff_sub hP1_sub_P2
          have h2 := Finset.card_le_card hP1_sub_P2
          change T.card = P2.card - P1.card at h1; omega
        classical
        have hdeb_succ : rk.debit (k + 2) = rk.debit (k + 1) + (if rk.isWLayer (k + 1) then 1 else 0) :=
          rk.debit_succ (by omega)
        set e : ℕ := P1.card + rk.c + rk.debit (k + 1) - r * (k + 1)
        have hP1_eq : P1.card + rk.c + rk.debit (k + 1) = r * (k + 1) + e := by omega
        set b : ℕ := if rk.isWLayer (k + 1) then 1 else 0
        have hTb : T.card + e + b < r := by
          have h1 : r * (k + 1 + 1) = r * (k + 1) + r := by ring
          have h2 : rk.debit (k + 1 + 1) = rk.debit (k + 1) + b := hdeb_succ
          omega
        -- `T` is nonempty by strong connectivity and properness.
        have hP1_ne : P1.Nonempty := Finset.card_pos.mp
          (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (h_earlier (k + 1) (by omega) le_rfl rk))
        have hP1_prop : P1 ≠ Finset.univ := rk.ball_proper hQF (by omega)
        obtain ⟨u_ex, huP1, w_ex, hwP1, huw⟩ := hSC.exists_exit hP1_ne hP1_prop
        have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr
          ⟨w_ex, Finset.mem_sdiff.mpr ⟨rk.ball_out_subset hQF (by omega) huP1 huw, hwP1⟩⟩
        have he_le : e ≤ r - 2 := by omega
        -- `1 ≤ |N| ≤ r + e ≤ 2 * s ≤ 2 * q`.
        have hN_le : N.card ≤ r + e := by
          cases k with
          | zero =>
            have h1 := rk.ball_one_card hreg (by
              by_cases heq : r = q + 1
              · exact Or.inl heq
              · right; intro rk'
                cases rk' with
                | single _ => rfl
                | cycle W hW => exact absurd hW (hW_only (by omega) W))
            have hU0 : U.card = 0 := by cases rk <;> simp [U, RootKind.ball, puncBall, extBall]
            have hc : rk.c ≤ 1 := by cases rk <;> simp [RootKind.c]
            omega
          | succ k' =>
            have hUk := ih (k' + 1) (by omega) (by omega) (by omega) rk
            have hdm := rk.debit_mono (show k' + 1 ≤ k' + 2 by omega)
            have h1 : r * (k' + 1 + 1) = r * (k' + 1) + r := by ring
            change r * (k' + 1) ≤ U.card + rk.c + rk.debit (k' + 1) at hUk
            change rk.debit (k' + 1) ≤ rk.debit (k' + 1 + 1) at hdm
            have h2 : r * (k' + 1 + 1) + e = P1.card + rk.c + rk.debit (k' + 1 + 1) := hP1_eq.symm
            omega
        have hN_le_2q : N.card ≤ 2 * q := by omega
        have hN_pos : 1 ≤ N.card := by
          cases k with
          | zero =>
            have h1 := rk.ball_one_card hreg (by
              by_cases heq : r = q + 1
              · exact Or.inl heq
              · right; intro rk'
                cases rk' with
                | single _ => rfl
                | cycle W hW => exact absurd hW (hW_only (by omega) W))
            have hU0 : U.card = 0 := by cases rk <;> simp [U, RootKind.ball, puncBall, extBall]
            have hc : rk.c ≤ 1 := by cases rk <;> simp [RootKind.c]
            change (rk.ball 1).card + rk.c = r at h1
            have hP11 : P1 = rk.ball 1 := rfl
            rw [hP11, hU0, zero_add] at hP1_card
            omega
          | succ k' =>
            have hU_ne : U.Nonempty := Finset.card_pos.mp
              (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (h_earlier (k' + 1) (by omega) (by omega) rk))
            obtain ⟨a0, haU, b0, hbU, hab⟩ := hSC.exists_exit hU_ne (rk.ball_proper hQF (by omega))
            exact Finset.card_pos.mpr ⟨b0, Finset.mem_sdiff.mpr ⟨rk.ball_out_subset hQF (by omega) haU hab, hbU⟩⟩
        have hU_le : U.card ≤ r * (k + 2) := by
          have : r * (k + 2) = r * (k + 1) + r := by ring
          omega
        -- §2.3 One completion on `X = U ∪ S` works at every failed depth!
        set h₀ : ℕ := max 1 (N.card + d - r)
        have hh₀_le_N : h₀ ≤ N.card := by omega
        have hh₀_le_de : h₀ ≤ d + e := by omega
        -- Find retained set `S ⊆ N` of size `h₀` such that:
        --   (i) every `z ∈ S` has `(D.out z ∩ (U ∪ S)).Nonempty`
        --   (ii) `h₀ + ∑_{z ∈ S} (d - |O_z ∩ (U ∪ S)|) ≤ h₀ * max 1 (d - e) + (N.card - q)`
        have hretain : ∃ S ⊆ N, S.card = h₀ ∧
            (∀ z ∈ S, (D.out z ∩ (U ∪ S)).Nonempty) ∧
            h₀ + ∑ z ∈ S, (d - (D.out z ∩ (U ∪ S)).card) ≤ h₀ * max 1 (d - e) + (N.card - q) := by
          have hdeg_z_lb : ∀ (S : Finset V) (z : V), z ∈ N →
              r ≤ (D.out z ∩ (U ∪ S)).card + (D.out z ∩ (N \ S)).card + T.card := fun S z hzN => by
            have hzP1 : z ∈ P1 := (Finset.mem_sdiff.mp hzN).1
            have hout_P2 : D.out z ⊆ P2 := rk.ball_out_subset hQF (by omega) hzP1
            have hsub : D.out z ⊆ (D.out z ∩ (U ∪ S)) ∪ (D.out z ∩ (N \ S)) ∪ T := fun y hy => by
              have hyP2 : y ∈ P2 := hout_P2 hy
              by_cases hyP1 : y ∈ P1
              · by_cases hyU : y ∈ U
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_inter.mpr ⟨hy, Finset.mem_union_left _ hyU⟩))
                · have hyN : y ∈ N := Finset.mem_sdiff.mpr ⟨hyP1, hyU⟩
                  by_cases hyS : y ∈ S
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_inter.mpr ⟨hy, Finset.mem_union_right _ hyS⟩))
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨hy, Finset.mem_sdiff.mpr ⟨hyN, hyS⟩⟩))
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyP2, hyP1⟩)
            have hc := le_trans (Finset.card_le_card hsub)
              (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
            have := hreg z; omega
          by_cases he1 : 1 ≤ e
          · -- Case `e ≥ 1`: use `shell_peeling` `(3)`.
            obtain ⟨S, hSN, hScard, hSdeg1, hSsum⟩ := shell_peeling hCH2 D hQF N hN_le_2q hh₀_le_N
            refine ⟨S, hSN, hScard, ?_, ?_⟩
            · intro z hz
              have := hdeg_z_lb S z (hSN hz)
              have := hSdeg1 z hz
              exact Finset.card_pos.mp (by omega)
            · by_cases hed : e < d
              · have hmax : max 1 (d - e) = d - e := by omega
                rw [hmax]
                have hpt : ∀ z ∈ S, 1 + (d - (D.out z ∩ (U ∪ S)).card) ≤
                    (d - e) + (D.out z ∩ (N \ S)).card := fun z hz => by
                  have := hdeg_z_lb S z (hSN hz)
                  have := hSdeg1 z hz
                  omega
                have hsum_pt := Finset.sum_le_sum hpt
                simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hScard] at hsum_pt
                omega
              · have hmax : max 1 (d - e) = 1 := by omega
                rw [hmax, mul_one]
                have h0 : ∑ z ∈ S, (d - (D.out z ∩ (U ∪ S)).card) = 0 :=
                  Finset.sum_eq_zero fun z hz => by
                    have := hdeg_z_lb S z (hSN hz); have := hSdeg1 z hz; omega
                omega
          · -- Case `e = 0`.
            have he0 : e = 0 := by omega
            by_cases hN_le_q : N.card ≤ q
            · -- Subcase `|N| ≤ q`: pure `sink_peeling`!
              obtain ⟨S, hSN, hScard, hSzero⟩ := sink_peeling D hQF N hN_le_q hh₀_le_N
              refine ⟨S, hSN, hScard, ?_, ?_⟩
              · intro z hz
                have := hdeg_z_lb S z (hSN hz); rw [hSzero z hz] at this
                exact Finset.card_pos.mp (by simp at this; omega)
              · have hmax : max 1 (d - e) = d := by omega
                rw [hmax]
                have hpt : ∀ z ∈ S, 1 + (d - (D.out z ∩ (U ∪ S)).card) ≤ d := fun z hz => by
                  have := hdeg_z_lb S z (hSN hz); rw [hSzero z hz] at this
                  simp at this; omega
                have hsum_pt := Finset.sum_le_sum hpt
                simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hScard] at hsum_pt
                omega
            · -- Subcase `e = 0` and `|N| = r = q + 1`: `N` is a chordless directed `(q+1)`-cycle!
              have hN_eq_r : N.card = r := by omega
              have hr_eq_q1 : r = q + 1 := by omega
              have hN_eq_q1 : N.card = q + 1 := by omega
              by_cases hback : ∃ z₀ ∈ N, (D.out z₀ ∩ U).Nonempty
              · -- Start with `z₀`, then take consecutive cyclic predecessors!
                obtain ⟨z₀, hz₀N, hz₀U⟩ := hback
                -- If `N` has a sink, we can still peel! Better: check whether `D[N]` is `1`-outregular.
                by_cases hsink : ∃ w ∈ N, D.out w ∩ N = ∅
                · -- Actually we need a clean ordering `S` where only `z₀` loses at most 1 exit in `N \ S`
                  -- and all other `z ∈ S` have `d^+_{N \ S}(z) = 0`.
                  -- Case split: either `∀ w ∈ N, (D.out w ∩ N).Nonempty` (so `N` is a directed `(q+1)`-cycle),
                  -- or we peel sinks first!
                  have hpeel : ∃ S ⊆ N, S.card = h₀ ∧
                      (∀ z ∈ S, (D.out z ∩ (U ∪ S)).Nonempty) ∧
                      ∑ z ∈ S, (D.out z ∩ (N \ S)).card ≤ 1 := by
                    -- Peel sinks until either `|S| = h₀` or the remainder `Z` has min internal out-degree ≥ 1.
                    -- In the latter case `|Z| = q + 1 = |N|` (since `QFree q` forbids any smaller 1-outregular set!),
                    -- contradicting `hsink`!
                    obtain ⟨w₀, hw₀N, hw₀e⟩ := hsink
                    have hrest_le : (N \ {w₀}).card ≤ q := by
                      rw [card_sdiff_sub (Finset.singleton_subset_iff.mpr hw₀N), Finset.card_singleton]
                      omega
                    obtain ⟨S0, hS0sub, hS0card, hS0zero⟩ :=
                      sink_peeling D hQF (N \ {w₀}) hrest_le
                        (by rw [card_sdiff_sub (Finset.singleton_subset_iff.mpr hw₀N), Finset.card_singleton]; omega : h₀ - 1 ≤ (N \ {w₀}).card)
                    let S := insert w₀ S0
                    have hw₀_not : w₀ ∉ S0 := fun h => (Finset.mem_sdiff.mp (hS0sub h)).2 (Finset.mem_singleton_self w₀)
                    have hSN : S ⊆ N := Finset.insert_subset hw₀N (hS0sub.trans Finset.sdiff_subset)
                    have hScard : S.card = h₀ := by rw [Finset.card_insert_of_notMem hw₀_not, hS0card]; omega
                    have hzero_all : ∀ z ∈ S, D.out z ∩ (N \ S) = ∅ := fun z hz => by
                      rcases Finset.mem_insert.mp hz with rfl | hzS0
                      · exact Finset.subset_empty.mp (hw₀e ▸ Finset.inter_subset_inter Subset.rfl Finset.sdiff_subset)
                      · have heq : N \ S = (N \ {w₀}) \ S0 := by
                          ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
                        rw [heq]; exact hS0zero z hzS0
                    refine ⟨S, hSN, hScard, fun z hz => ?_,
                      by rw [Finset.sum_eq_zero fun z hz => by rw [hzero_all z hz, Finset.card_empty]]; exact Nat.zero_le 1⟩
                    have := hdeg_z_lb S z (hSN hz); rw [hzero_all z hz, Finset.card_empty] at this
                    exact Finset.card_pos.mp (by omega)
                  obtain ⟨S, hSN, hScard, hSne, hSsum⟩ := hpeel
                  refine ⟨S, hSN, hScard, hSne, ?_⟩
                  have hmax : max 1 (d - e) = d := by omega
                  rw [hmax]
                  have hpt : ∀ z ∈ S, 1 + (d - (D.out z ∩ (U ∪ S)).card) ≤
                      d + (D.out z ∩ (N \ S)).card := fun z hz => by
                    have := hdeg_z_lb S z (hSN hz); have := Finset.card_pos.mpr (hSne z hz); omega
                  have hsum_pt := Finset.sum_le_sum hpt
                  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hScard] at hsum_pt
                  omega
                · -- Every `w ∈ N` has an internal out-neighbor in `N`!
                  push Not at hsink
                  -- By `QFree q` and `|N| = q + 1`, `N` is a single directed `(q+1)`-cycle!
                  have hcyc_uniq : ∀ w ∈ N, ∃ u ∈ N, D.out w ∩ N = {u} :=
                    cyc_uniq_of_no_sink hQF hN_eq_q1 hsink
                  -- Now build `S = {z₀, z_{q}, z_{q-1}, ..., z_{q+2-h₀}}` along the cycle!
                  let nxtN : N → N := fun x =>
                    ⟨(hcyc_uniq x.1 x.2).choose, (hcyc_uniq x.1 x.2).choose_spec.1⟩
                  have hnxt_eq : ∀ x : N, D.out x.1 ∩ N = {(nxtN x).1} := fun x =>
                    (hcyc_uniq x.1 x.2).choose_spec.2
                  have hnxt_out : ∀ x : N, (nxtN x).1 ∈ D.out x.1 := fun x =>
                    (Finset.mem_inter.mp (hnxt_eq x ▸ Finset.mem_singleton_self _)).1
                  have hnxt_walk : ∀ t (x : N), Walk D t x.1 (nxtN^[t] x).1 := by
                    intro t; induction t with
                    | zero => intro x; exact Walk.nil x.1
                    | succ t ih =>
                      intro x; simp only [Function.iterate_succ_apply]
                      exact Walk.cons (hnxt_out x) (ih (nxtN x))
                  have hinj : Function.Injective (fun t : Fin (q + 1) => nxtN^[t.1] ⟨z₀, hz₀N⟩) := by
                    intro a b hab
                    by_contra hne_ab
                    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
                    · have hw1 := hnxt_walk (b.1 - a.1) (nxtN^[a.1] ⟨z₀, hz₀N⟩)
                      rw [← Function.iterate_add_apply, show b.1 - a.1 + a.1 = b.1 by omega] at hw1
                      rw [show (nxtN^[b.1] ⟨z₀, hz₀N⟩).1 = (nxtN^[a.1] ⟨z₀, hz₀N⟩).1 from congrArg Subtype.val hab.symm] at hw1
                      exact hQF (b.1 - a.1) (by omega) (by omega) _ hw1
                    · have hw1 := hnxt_walk (a.1 - b.1) (nxtN^[b.1] ⟨z₀, hz₀N⟩)
                      rw [← Function.iterate_add_apply, show a.1 - b.1 + b.1 = a.1 by omega] at hw1
                      rw [show (nxtN^[a.1] ⟨z₀, hz₀N⟩).1 = (nxtN^[b.1] ⟨z₀, hz₀N⟩).1 from congrArg Subtype.val hab] at hw1
                      exact hQF (a.1 - b.1) (by omega) (by omega) _ hw1
                  have hloop_q1 : nxtN^[q + 1] ⟨z₀, hz₀N⟩ = ⟨z₀, hz₀N⟩ := by
                    have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hN_eq_q1]⟩).2
                    obtain ⟨t', ht'⟩ := hsurj (nxtN^[q + 1] ⟨z₀, hz₀N⟩)
                    by_cases h0 : t'.1 = 0
                    · simp [h0] at ht'; exact ht'.symm
                    · exfalso
                      have hw_c := hnxt_walk (q + 1 - t'.1) (nxtN^[t'.1] ⟨z₀, hz₀N⟩)
                      rw [← Function.iterate_add_apply, show q + 1 - t'.1 + t'.1 = q + 1 by omega] at hw_c
                      rw [show (nxtN^[q + 1] ⟨z₀, hz₀N⟩).1 = (nxtN^[t'.1] ⟨z₀, hz₀N⟩).1 from congrArg Subtype.val ht'.symm] at hw_c
                      exact hQF (q + 1 - t'.1) (by omega) (by omega) _ hw_c
                  let fcyc : Fin h₀ → V := fun t =>
                    (nxtN^[(q + 1 - t.1) % (q + 1)] ⟨z₀, hz₀N⟩).1
                  have hf_inj : Function.Injective fcyc := by
                    intro t₁ t₂ ht
                    have hm : (q + 1 - t₁.1) % (q + 1) = (q + 1 - t₂.1) % (q + 1) := by
                      have := hinj (a₁ := ⟨(q + 1 - t₁.1) % (q + 1), Nat.mod_lt _ (by omega)⟩)
                        (a₂ := ⟨(q + 1 - t₂.1) % (q + 1), Nat.mod_lt _ (by omega)⟩)
                        (show nxtN^[(q + 1 - t₁.1) % (q + 1)] ⟨z₀, hz₀N⟩ =
                          nxtN^[(q + 1 - t₂.1) % (q + 1)] ⟨z₀, hz₀N⟩ from Subtype.ext ht)
                      exact congrArg Fin.val this
                    ext
                    by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
                    · omega
                    · simp [h1, Nat.mod_eq_of_lt (show q + 1 - t₂.1 < q + 1 by omega)] at hm; omega
                    · simp [h2, Nat.mod_eq_of_lt (show q + 1 - t₁.1 < q + 1 by omega)] at hm; omega
                    · simp [Nat.mod_eq_of_lt (show q + 1 - t₁.1 < q + 1 by omega),
                        Nat.mod_eq_of_lt (show q + 1 - t₂.1 < q + 1 by omega)] at hm; omega
                  let S : Finset V := (Finset.univ : Finset (Fin h₀)).image fcyc
                  have hSN : S ⊆ N := fun w hw => by
                    rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
                    exact (nxtN^[(q + 1 - t.1) % (q + 1)] ⟨z₀, hz₀N⟩).2
                  have hScard : S.card = h₀ := by
                    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
                  have hz₀S : z₀ ∈ S := Finset.mem_image.mpr
                    ⟨⟨0, by omega⟩, mem_univ _, by simp [fcyc]⟩
                  have hzero_other : ∀ z ∈ S, z ≠ z₀ → D.out z ∩ (N \ S) = ∅ := fun z hz hzne => by
                    rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
                    have ht0 : t.1 ≠ 0 := fun h0 => hzne (by simp [fcyc, h0])
                    have hpred_mem : (nxtN (nxtN^[(q + 1 - t.1) % (q + 1)] ⟨z₀, hz₀N⟩)).1 ∈ S := by
                      refine Finset.mem_image.mpr ⟨⟨t.1 - 1, by omega⟩, mem_univ _, ?_⟩
                      dsimp only [fcyc]; congr 1
                      rw [← Function.iterate_succ_apply' nxtN]
                      have hmod1 : (q + 1 - t.1) % (q + 1) = q + 1 - t.1 :=
                        Nat.mod_eq_of_lt (by omega)
                      rw [hmod1]
                      by_cases ht1 : t.1 = 1
                      · simp [ht1, hloop_q1]
                      · rw [show (q + 1 - (t.1 - 1)) % (q + 1) = q + 1 - t.1 + 1 by
                          rw [Nat.mod_eq_of_lt (by omega)]; omega]
                    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
                    obtain ⟨hwo, hwnS⟩ := Finset.mem_inter.mp hw
                    obtain ⟨hwN, hwnS'⟩ := Finset.mem_sdiff.mp hwnS
                    have hwEq := Finset.mem_singleton.mp
                      (hnxt_eq (nxtN^[(q + 1 - t.1) % (q + 1)] ⟨z₀, hz₀N⟩) ▸ Finset.mem_inter.mpr ⟨hwo, hwN⟩)
                    exact hwnS' (hwEq ▸ hpred_mem)
                  have hdeg_z0 : (D.out z₀ ∩ (N \ S)).card ≤ 1 := by
                    calc (D.out z₀ ∩ (N \ S)).card
                        ≤ (D.out z₀ ∩ N).card := Finset.card_le_card (Finset.inter_subset_inter Subset.rfl Finset.sdiff_subset)
                      _ = 1 := by rw [hnxt_eq ⟨z₀, hz₀N⟩, Finset.card_singleton]
                  have hsum_loss : ∑ z ∈ S, (D.out z ∩ (N \ S)).card ≤ 1 := by
                    rw [← Finset.add_sum_erase S _ hz₀S]
                    have hrest : ∑ z ∈ S.erase z₀, (D.out z ∩ (N \ S)).card = 0 :=
                      Finset.sum_eq_zero fun z hz => by
                        simp [hzero_other z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)]
                    rw [hrest, add_zero]; exact hdeg_z0
                  have hne_all : ∀ z ∈ S, (D.out z ∩ (U ∪ S)).Nonempty := fun z hz => by
                    by_cases hzz : z = z₀
                    · subst hzz
                      obtain ⟨u, hu⟩ := hz₀U
                      exact ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
                        Finset.mem_union_left _ (Finset.mem_inter.mp hu).2⟩⟩
                    · have := hdeg_z_lb S z (hSN hz)
                      rw [hzero_other z hz hzz] at this
                      exact Finset.card_pos.mp (by simp at this; omega)
                  refine ⟨S, hSN, hScard, hne_all, ?_⟩
                  have hmax : max 1 (d - e) = d := by omega
                  rw [hmax]
                  have hpt : ∀ z ∈ S, 1 + (d - (D.out z ∩ (U ∪ S)).card) ≤
                      d + (D.out z ∩ (N \ S)).card := fun z hz => by
                    have := hdeg_z_lb S z (hSN hz); have := Finset.card_pos.mpr (hne_all z hz); omega
                  have hsum_pt := Finset.sum_le_sum hpt
                  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hScard] at hsum_pt
                  omega
              · -- NO vertex of `N` has an arc back into `U`: forces `N ∈ W_cal`, contradicting `(6)`!
                exfalso
                push Not at hback
                have hno_sink : ∀ w ∈ N, (D.out w ∩ N).Nonempty := fun w hw => by
                  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  have := hdeg_z_lb ∅ w hw
                  have hU_e : D.out w ∩ (U ∪ ∅) = ∅ := by simpa using hback w hw
                  rw [hU_e, Finset.sdiff_empty, hemp] at this
                  simp at this; omega
                have hcyc_uniq : ∀ w ∈ N, ∃ u ∈ N, D.out w ∩ N = {u} :=
                  cyc_uniq_of_no_sink hQF hN_eq_q1 hno_sink
                have hsub_T : ∀ w ∈ N, D.out w \ N ⊆ T := fun w hw z hz => by
                  obtain ⟨hwz, hznN⟩ := Finset.mem_sdiff.mp hz
                  have hzP2 : z ∈ P2 := rk.ball_out_subset hQF (by omega) (Finset.mem_sdiff.mp hw).1 hwz
                  refine Finset.mem_sdiff.mpr ⟨hzP2, fun hzP1 => ?_⟩
                  by_cases hzU : z ∈ U
                  · exact Finset.notMem_empty z (hback w hw ▸ Finset.mem_inter.mpr ⟨hwz, hzU⟩)
                  · exact hznN (Finset.mem_sdiff.mpr ⟨hzP1, hzU⟩)
                have hT_eq_q : T.card = q := by
                  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
                  obtain ⟨u, _, huEq⟩ := hcyc_uniq w0 hw0
                  have hsplit : (D.out w0).card = (D.out w0 ∩ N).card + (D.out w0 \ N).card :=
                    (card_inter_add_sdiff (D.out w0) N).symm
                  have := Finset.card_le_card (hsub_T w0 hw0)
                  rw [hreg w0, huEq, Finset.card_singleton] at hsplit
                  omega
                have hNW : CommonExitCycle q D N := {
                  card_eq := hN_eq_q1
                  cyc_unique := hcyc_uniq
                  common_ext := ⟨T, hT_eq_q,
                    Finset.disjoint_left.mpr fun z h1 h2 =>
                      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1,
                    fun w hw => Finset.eq_of_subset_of_card_le (hsub_T w hw) (by
                      obtain ⟨u, _, huEq⟩ := hcyc_uniq w hw
                      have hsplit : (D.out w).card = (D.out w ∩ N).card + (D.out w \ N).card :=
                        (card_inter_add_sdiff (D.out w) N).symm
                      rw [hreg w, huEq, Finset.card_singleton] at hsplit
                      omega)⟩
                }
                have hb1 : b = 1 := by simp [b, RootKind.isWLayer, N, hNW]
                omega
        obtain ⟨S, hSN, hScard, hSsucc, hC_le⟩ := hretain
        let X : Finset V := U ∪ S
        have hUS_disj : Disjoint U S :=
          Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hSN h2)).2 h1
        have hXcard : X.card = U.card + h₀ := by rw [Finset.card_union_of_disjoint hUS_disj, hScard]
        have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
        have hU_deg : ∀ u ∈ U, d ≤ (D.out u ∩ X).card := fun u hu => by
          have hout_P1 : D.out u ⊆ P1 := by
            cases k with
            | zero => cases rk <;> simp [U, RootKind.ball, puncBall, extBall] at hu
            | succ k' => exact rk.ball_out_subset hQF (by omega) hu
          have hsub : D.out u ⊆ (D.out u ∩ X) ∪ (N \ S) := fun z hz => by
            have hzP1 : z ∈ P1 := hout_P1 hz
            by_cases hzU : z ∈ U
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_union_left _ hzU⟩)
            · have hzN : z ∈ N := Finset.mem_sdiff.mpr ⟨hzP1, hzU⟩
              by_cases hzS : z ∈ S
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_union_right _ hzS⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzN, hzS⟩)
          have hNS : (N \ S).card ≤ r - d := by rw [card_sdiff_sub hSN, hScard]; omega
          have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          have := hreg u; omega
        have hXsucc : ∀ z ∈ X, (D.out z ∩ X).Nonempty := fun z hz => by
          rcases Finset.mem_union.mp hz with h1 | h2
          · exact Finset.card_pos.mp (by have := hU_deg z h1; omega)
          · exact hSsucc z h2
        let bdef : V → ℕ := fun z => d - (D.out z ∩ X).card
        obtain ⟨V', _, _, _, G', proj, emb, hG'QF, hG'deg, hG'card, hprojX, hproj_emb, hemb_inj, hG'walk⟩ :=
          twin_completion (d := d) D hQF X hXne hXsucc bdef (fun _ _ => by dsimp only [bdef]; omega)
        let C_add : ℕ := h₀ + ∑ z ∈ S, bdef z
        have hG'card_eq : Fintype.card V' = U.card + C_add := by
          rw [hG'card, hXcard, Finset.sum_union hUS_disj]
          have h0U : ∑ u ∈ U, bdef u = 0 :=
            Finset.sum_eq_zero fun u hu => by have := hU_deg u hu; dsimp only [bdef]; omega
          rw [h0U, zero_add]; dsimp only [C_add]; omega
        -- Eq. `(7)`: `C_add ≤ d^2 + q`.
        have hC_d2q : C_add ≤ d * d + q := by
          have h1 : C_add ≤ h₀ * max 1 (d - e) + (N.card - q) := hC_le
          have hNq : N.card - q ≤ q := by omega
          have hprod : h₀ * max 1 (d - e) ≤ d * d := by
            by_cases hed : e < d
            · rw [show max 1 (d - e) = d - e by omega]
              have hmul := Nat.mul_le_mul_right (d - e) hh₀_le_de
              have hsq_le : (d + e) * (d - e) ≤ d * d := by
                have hz : ((d + e : ℤ) * (d - e : ℤ)) = (d : ℤ) ^ 2 - (e : ℤ) ^ 2 := by ring
                have : (d + e) * (d - e) + e * e = d * d := by
                  zify [hed.le]; ring
                omega
              exact le_trans hmul hsq_le
            · rw [show max 1 (d - e) = 1 by omega, mul_one]
              have hd_ge : 1024 ≤ d := by omega
              have hde : d + e ≤ 5 * d + 4 := by omega
              have h5 : 5 * d + 4 ≤ d * d := by
                calc 5 * d + 4 ≤ 6 * d := by omega
                  _ ≤ d * d := Nat.mul_le_mul_right d (by omega)
              omega
          omega
        -- Section 1.2 gives `q * d < |V'| = |U| + C_add`, hence `q / 8 < k`!
        have hCH_G' : q * d < U.card + C_add := by
          have := hCHd.apply G' hG'QF hG'deg; omega
        have hk_gt : q / 8 < k := by
          by_contra hkle; push Not at hkle
          have h1 : r * (k + 2) ≤ (q + 1) * (q / 8 + 2) :=
            Nat.mul_le_mul hr_hi (by omega)
          have h2 : (q + 1) * (q / 8 + 2) + d * d + q ≤ q * d := by
            have hd_lo : q - 3 ≤ 4 * d := by omega
            have hd_hi : 4 * d ≤ q := by omega
            have hq8 : 8 * (q / 8) ≤ q := by omega
            have h16 : 16 * ((q + 1) * (q / 8 + 2) + d * d + q) ≤ 16 * (q * d) := by
              zify [show 3 ≤ q by omega] at hd_lo hd_hi hq8 hq ⊢
              have h16qd : 16 * ((q : ℤ) * (d : ℤ)) = 4 * q * (4 * d) := by ring
              have h4q : 4 * (q : ℤ) * (q - 3) ≤ 4 * q * (4 * d) :=
                mul_le_mul_of_nonneg_left hd_lo (by omega)
              have h16dd : 16 * ((d : ℤ) * d) = (4 * d) * (4 * d) := by ring
              have h4dd : (4 * (d : ℤ)) * (4 * d) ≤ q * q := mul_le_mul hd_hi hd_hi (by omega) (by omega)
              have h8q : 8 * ((q : ℤ) + 1) * (↑(q / 8) + 2) ≤ (q + 1) * (q + 16) := by
                calc 8 * ((q : ℤ) + 1) * (↑(q / 8) + 2)
                    = (q + 1) * (8 * ↑(q / 8) + 16) := by ring
                  _ ≤ (q + 1) * (q + 16) :=
                      mul_le_mul_of_nonneg_left (show 8 * ((q / 8 : ℕ) : ℤ) + 16 ≤ q + 16 by omega)
                        (show (0 : ℤ) ≤ q + 1 by omega)
              have hquad : 2 * ((q : ℤ) + 1) * (q + 16) + q * q + 16 * q ≤ 4 * q * (q - 3) := by
                have hid : 4 * (q : ℤ) * (q - 3) - (2 * (q + 1) * (q + 16) + q * q + 16 * q) =
                    q * (q - 62) - 32 := by ring
                have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q - 62 by omega) (show (0 : ℤ) ≤ q by omega)
                linarith only [this, hid, hq]
              calc 16 * (((q : ℤ) + 1) * (↑(q / 8) + 2) + (d : ℤ) * d + q)
                  = 2 * (8 * ((q : ℤ) + 1) * (↑(q / 8) + 2)) + 16 * ((d : ℤ) * d) + 16 * q := by ring
                _ ≤ 2 * ((q + 1) * (q + 16)) + q * q + 16 * q := by linarith only [h8q, h16dd, h4dd]
                _ ≤ 4 * q * (q - 3) := by linarith only [hquad]
                _ ≤ 16 * ((q : ℤ) * d) := by linarith only [h16qd, h4q]
            omega
          omega
        -- §2.4 Internal ball floor in `G'`: `|P_a^{G'}(z)| ≥ a * d`!
        have hGa_floor : ∀ z : V', a * d ≤ (puncBall G' z a).card :=
          internal_ball_floor hCHd (by omega) (by omega) (by omega) (by omega) G' hG'QF hG'deg a le_rfl
        -- Host reach `R_k[U, U]`.
        let u_fn : ℕ → ℕ := fun t => s * (t - 1)
        let H₀ : ℕ := a * d - (d * d + q)
        have hH₀_lb : q * q / 20 ≤ H₀ := by
          have hd_lo : q - 3 ≤ 4 * d := by omega
          have hd_hi : 4 * d ≤ q := by omega
          have ha_lo : q - 1 ≤ 2 * a := by omega
          have h16_ad : 2 * (q - 1) * (q - 3) ≤ 16 * (a * d) := by
            have h1 : (q - 1) * (q - 3) ≤ (2 * a) * (4 * d) := Nat.mul_le_mul ha_lo hd_lo
            calc 2 * (q - 1) * (q - 3) = 2 * ((q - 1) * (q - 3)) := by ring
              _ ≤ 2 * ((2 * a) * (4 * d)) := Nat.mul_le_mul_left 2 h1
              _ = 16 * (a * d) := by ring
          have h16_dq : 16 * (d * d + q) ≤ q * q + 16 * q := by
            have h1 : (4 * d) * (4 * d) ≤ q * q := Nat.mul_le_mul hd_hi hd_hi
            have h2 : (4 * d) * (4 * d) = 16 * (d * d) := by ring
            omega
          have hgap : q * q + 16 * q + 16 * (q * q / 20) ≤ 2 * (q - 1) * (q - 3) := by
            have h20 : 20 * (q * q / 20) ≤ q * q := by omega
            zify [show 1 ≤ q by omega, show 3 ≤ q by omega] at hq h20 ⊢
            have hid : 20 * (2 * ((q : ℤ) - 1) * (q - 3) - (q * q + 16 * q)) - 16 * (q * q) =
                4 * q * (q - 120) + 120 := by ring
            have ht : (0 : ℤ) ≤ 4 * q * (q - 120) := mul_nonneg (by omega) (by omega)
            linarith only [hid, ht, h20]
          have hdiff : 16 * (d * d + q) + 16 * (q * q / 20) ≤ 16 * (a * d) := by omega
          omega
        have ho_lb : ∀ i ∈ Finset.Icc 1 k, ∀ z ∈ rk.layer i,
            u_fn (k - i) ≤ (puncBall D z k ∩ U).card := fun i hi z hz => by
          have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
          set t := k - i
          have hsub : puncBall D z (t + 1) ⊆ (puncBall D z k ∩ U) ∪ N := fun w hw => by
            obtain ⟨len, hlen1, hlen2, hwalk⟩ := (mem_puncBall_iff D z w (t + 1)).mp hw
            have hz_ball : z ∈ rk.ball i := (Finset.mem_sdiff.mp hz).1
            have hwalk_ball : ∀ l' i' (x y : V), x ∈ rk.ball i' → i' + l' ≤ q →
                Walk D l' x y → y ∈ rk.ball (i' + l') := by
              intro l'; induction l' with
              | zero => intro i' x y hx _ hw'; cases hw'; simpa using hx
              | succ l' ihl =>
                intro i' x y hx hle hw'
                obtain ⟨mid, hxm, hmy⟩ := hw'.exists_step
                have hmid : mid ∈ rk.ball (i' + 1) := rk.ball_out_subset hQF (by omega) hx hxm
                have hres := ihl (i' + 1) mid y hmid (by omega) hmy
                rwa [show i' + 1 + l' = i' + (l' + 1) by omega] at hres
            have hwP1 : w ∈ P1 :=
              rk.ball_mono (by omega : i + len ≤ k + 1) (hwalk_ball len i z w hz_ball (by omega) hwalk)
            by_cases hwU : w ∈ U
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                ⟨puncBall_mono D z (by omega : t + 1 ≤ k) hw, hwU⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwP1, hwU⟩)
          have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          have hfloor_z := h_earlier (t + 1) (by omega) (by omega) (.single z)
          change s * (t + 1) ≤ (puncBall D z (t + 1)).card at hfloor_z
          dsimp only [u_fn]
          cases ht_eq : t with
          | zero => simp
          | succ t' =>
            have hmul_eq : s * (t' + 1 + 1) = s * t' + 2 * s := by ring
            have hsimp : t' + 1 - 1 = t' := by omega
            have hN2s : N.card ≤ 2 * s := by omega
            rw [ht_eq] at hfloor_z hc
            rw [hsimp]; omega
        let G_fn : ℕ → ℕ := fun t => u_fn t + max (u_fn t) H₀
        have hG_mono : ∀ t, G_fn t ≤ G_fn (t + 1) := fun t => by
          have hu : u_fn t ≤ u_fn (t + 1) := Nat.mul_le_mul_left s (by omega)
          exact Nat.add_le_add hu (max_le_max hu le_rfl)
        -- Row + column sum bound `(8)`.
        have h8 : ∑ i ∈ Finset.Icc 1 k, (rk.layer i).card * G_fn (k - i) ≤ U.card * (U.card - 1) := by
          let outU : V → ℕ := fun z => (puncBall D z k ∩ U).card
          let inU : V → ℕ := fun z => (U.filter fun w => z ∈ puncBall D w k).card
          have hrev : ∑ z ∈ U, inU z = ∑ z ∈ U, outU z := by
            have h1 : ∀ z ∈ U, inU z = ∑ w ∈ U, if z ∈ puncBall D w k then 1 else 0 := fun z _ => by
              simp [inU, Finset.sum_boole]
            have h2 : ∀ w ∈ U, outU w = ∑ z ∈ U, if z ∈ puncBall D w k then 1 else 0 := fun w _ => by
              dsimp only [outU]; rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext z; simp [and_comm]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
          have hrow_out : ∀ z ∈ U, inU z + 1 + outU z ≤ U.card := fun z hz => by
            have hd : Disjoint (puncBall D z k ∩ U) (U.filter fun w => z ∈ puncBall D w k) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              exact puncBall_disjoint_rev hQF (by omega : k + k ≤ q) z w
                (Finset.mem_inter.mp h1).1 (Finset.mem_filter.mp h2).2
            have hsub : (puncBall D z k ∩ U) ∪ (U.filter fun w => z ∈ puncBall D w k) ⊆ U.erase z := by
              intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
              · exact Finset.mem_erase.mpr
                  ⟨fun heq => puncBall_not_self hQF z (by omega) (heq ▸ (Finset.mem_inter.mp h1).1),
                   (Finset.mem_inter.mp h1).2⟩
              · exact Finset.mem_erase.mpr
                  ⟨fun heq => puncBall_not_self hQF z (by omega) (heq ▸ (Finset.mem_filter.mp h2).2),
                   (Finset.mem_filter.mp h2).1⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hz] at hc
            change outU z + inU z ≤ U.card - 1 at hc
            have := Finset.card_pos.mpr ⟨z, hz⟩
            omega
          have hrow_H0 : ∀ z ∈ U, inU z + 1 + H₀ ≤ U.card := fun z hz => by
            have hzX : z ∈ X := Finset.mem_union_left _ hz
            let inEmb : Finset V' := (U.filter fun w => z ∈ puncBall D w k).image emb
            have hin_card : inEmb.card = inU z :=
              Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq => by
                by_contra hne
                exact hemb_inj w₁ (Finset.mem_union_left _ (Finset.mem_filter.mp hw₁).1)
                  w₂ (Finset.mem_union_left _ (Finset.mem_filter.mp hw₂).1) hne heq
            have hdisj1 : Disjoint inEmb (puncBall G' (emb z) a) := by
              rw [Finset.disjoint_left]; intro y hy1 hy2
              rcases Finset.mem_image.mp hy1 with ⟨w, hw, rfl⟩
              have hwU : w ∈ U := (Finset.mem_filter.mp hw).1
              have hwk : z ∈ puncBall D w k := (Finset.mem_filter.mp hw).2
              obtain ⟨len1, hl1a, hl1b, hwalk1⟩ := (mem_puncBall_iff G' (emb z) (emb w) a).mp hy2
              obtain ⟨len2, hl2a, hl2b, hwalk2⟩ := (mem_puncBall_iff D w z k).mp hwk
              have hp1 := hG'walk len1 (emb z) (emb w) hwalk1
              rw [hproj_emb z hzX, hproj_emb w (Finset.mem_union_left _ hwU)] at hp1
              exact hQF (len1 + len2) (by omega) (by omega) z (hp1.append hwalk2)
            have hnot_in : emb z ∉ inEmb := fun h => by
              rcases Finset.mem_image.mp h with ⟨w, hw, heq⟩
              have hweq : w = z := by
                by_contra hne
                exact hemb_inj w (Finset.mem_union_left _ (Finset.mem_filter.mp hw).1) z hzX hne heq
              subst hweq
              exact puncBall_not_self hQF w (by omega) (Finset.mem_filter.mp hw).2
            have hnot_p : emb z ∉ puncBall G' (emb z) a := puncBall_not_self hG'QF (emb z) (by omega)
            have hsub : insert (emb z) (inEmb ∪ puncBall G' (emb z) a) ⊆ Finset.univ := Finset.subset_univ _
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hnot_in, hnot_p]),
                Finset.card_union_of_disjoint hdisj1, hin_card, Finset.card_univ, hG'card_eq] at hc
            have hpa := hGa_floor (emb z)
            have hstep : inU z + 1 + a * d ≤ U.card + (d * d + q) := by
              have h1 : inU z + 1 + (puncBall G' (emb z) a).card ≤ U.card + C_add := by
                linarith only [hc]
              exact le_trans (Nat.add_le_add_left hpa _) (le_trans h1 (Nat.add_le_add_left hC_d2q _))
            by_cases hle : d * d + q ≤ a * d
            · dsimp only [H₀]; omega
            · have h0 : H₀ = 0 := by dsimp only [H₀]; omega
              have := hrow_out z hz; rw [h0]; omega
          have hsum_U : ∑ z ∈ U, (outU z + max (outU z) H₀) ≤ U.card * (U.card - 1) := by
            have hpt : ∀ z ∈ U, inU z + max (outU z) H₀ ≤ U.card - 1 := fun z hz => by
              have h1 := hrow_out z hz; have h2 := hrow_H0 z hz; omega
            have hsum_pt := Finset.sum_le_sum hpt
            rw [Finset.sum_add_distrib, hrev, ← Finset.sum_add_distrib] at hsum_pt
            simpa using hsum_pt
          have hU_eq : U = (Finset.Icc 1 k).biUnion rk.layer := rk.ball_eq_union_layers k
          calc ∑ i ∈ Finset.Icc 1 k, (rk.layer i).card * G_fn (k - i)
              = ∑ i ∈ Finset.Icc 1 k, ∑ _z ∈ rk.layer i, G_fn (k - i) :=
                Finset.sum_congr rfl fun _ _ => by simp
            _ ≤ ∑ i ∈ Finset.Icc 1 k, ∑ z ∈ rk.layer i, (outU z + max (outU z) H₀) :=
                Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun z hz =>
                  Nat.add_le_add (ho_lb i hi z hz) (max_le_max (ho_lb i hi z hz) le_rfl)
            _ = ∑ z ∈ U, (outU z + max (outU z) H₀) := by
                rw [hU_eq, Finset.sum_biUnion]
                intro i₁ _ i₂ _ hne; exact rk.layers_disjoint hne
            _ ≤ U.card * (U.card - 1) := hsum_U
        -- Apply Abel summation!
        have habel := abel_nonincreasing_floor s (fun i => (rk.layer i).card) G_fn hG_mono k
          (fun i hi1 hi2 => by
            rw [← rk.ball_card_eq_sum_layers i]
            exact h_earlier i hi1 (by omega) rk)
        -- Lower bound on `∑_{t=0}^{k-1} G_fn t` in `ℤ` for clean arithmetic!
        have hcomb : (s : ℤ) * (∑ t ∈ Finset.range k, (G_fn t : ℤ)) ≤ (U.card : ℤ) ^ 2 := by
          have h1 : s * (∑ t ∈ Finset.range k, G_fn t) ≤ U.card * U.card :=
            le_trans habel (le_trans h8 (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
          exact_mod_cast (by simpa [sq] using h1)
        have hG_lb : ∀ t : ℕ, 2 * (s : ℤ) * ((t : ℤ) - 1) + max 0 ((H₀ : ℤ) - (s : ℤ) * t) ≤ G_fn t := fun t => by
          cases t with
          | zero =>
            simp only [G_fn, u_fn, Nat.zero_sub, mul_zero, zero_add, Nat.cast_zero, sub_zero]
            have : max (0 : ℕ) H₀ = H₀ := by omega
            rw [this]
            have hs_nn : (0 : ℤ) ≤ s := by omega
            have hH_nn : (0 : ℤ) ≤ H₀ := by omega
            rw [max_eq_right hH_nn]; linarith
          | succ t' =>
            have hu_eq : (u_fn (t' + 1) : ℤ) = (s : ℤ) * (t' : ℤ) := by
              simp [u_fn]
            have hmax_le : (H₀ : ℤ) - (s : ℤ) * (t' + 1) ≤ (H₀ : ℤ) - u_fn (t' + 1) := by
              rw [hu_eq]; linarith
            have hm_ge : (u_fn (t' + 1) : ℤ) + max 0 ((H₀ : ℤ) - u_fn (t' + 1)) = max (u_fn (t' + 1) : ℤ) (H₀ : ℤ) := by
              by_cases h : (u_fn (t' + 1) : ℤ) ≤ H₀
              · rw [max_eq_right (by linarith only [h]), max_eq_right h]; ring
              · rw [max_eq_left (by linarith only [h]), max_eq_left (by linarith only [h])]; ring
            have : (G_fn (t' + 1) : ℤ) = 2 * (u_fn (t' + 1) : ℤ) + max 0 ((H₀ : ℤ) - u_fn (t' + 1)) := by
              dsimp only [G_fn]; push_cast [Nat.cast_max]; linarith only [hm_ge]
            rw [this, hu_eq]; push_cast
            have := max_le_max_left (0 : ℤ) (show (H₀ : ℤ) - (s : ℤ) * (t' + 1) ≤ (H₀ : ℤ) - (s : ℤ) * t' by linarith)
            linarith
        have hsum_G : (s : ℤ) * (k : ℤ) * ((k : ℤ) - 3) +
            ∑ t ∈ Finset.range k, max 0 ((H₀ : ℤ) - (s : ℤ) * t) ≤
            ∑ t ∈ Finset.range k, (G_fn t : ℤ) := by
          have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range k) => hG_lb t
          rw [Finset.sum_add_distrib] at h1
          have hlin : ∀ m : ℕ, ∑ t ∈ Finset.range m, 2 * (s : ℤ) * ((t : ℤ) - 1) =
              (s : ℤ) * (m : ℤ) * ((m : ℤ) - 3) := fun m => by
            induction m with
            | zero => simp
            | succ k' ihk => rw [Finset.sum_range_succ, ihk]; push_cast; ring
          linarith only [h1, hlin k]
        -- Eq. `(9)`: upper bound `∑ (H₀ - s*t)_+ < 5 * q^2`.
        have hupper : (s : ℤ) * (∑ t ∈ Finset.range k, max 0 ((H₀ : ℤ) - (s : ℤ) * t)) <
            (s : ℤ) * (5 * (q : ℤ) ^ 2) := by
          have hU_z : (U.card : ℤ) ≤ ((s : ℤ) + 1) * ((k : ℤ) + 2) := by
            have : U.card ≤ (s + 1) * (k + 2) := by
              rw [show s + 1 = r by omega]; exact hU_le
            exact_mod_cast this
          have hsq : (U.card : ℤ) ^ 2 ≤ ((s : ℤ) + 1) ^ 2 * ((k : ℤ) + 2) ^ 2 := by
            have h1 := pow_le_pow_left₀ (Int.natCast_nonneg U.card) hU_z 2
            linarith only [h1, show (((s : ℤ) + 1) * ((k : ℤ) + 2)) ^ 2 = ((s : ℤ) + 1) ^ 2 * ((k : ℤ) + 2) ^ 2 by ring]
          have hdiff : ((s : ℤ) + 1) ^ 2 * ((k : ℤ) + 2) ^ 2 - (s : ℤ) ^ 2 * (k : ℤ) * ((k : ℤ) - 3) =
              (s : ℤ) ^ 2 * (7 * (k : ℤ) + 4) + (2 * (s : ℤ) + 1) * ((k : ℤ) + 2) ^ 2 := by ring
          have hbound_5 : (s : ℤ) ^ 2 * (7 * (k : ℤ) + 4) + (2 * (s : ℤ) + 1) * ((k : ℤ) + 2) ^ 2 <
              (s : ℤ) * (5 * (q : ℤ) ^ 2) := by
            have hs_pos : (0 : ℤ) < s := by omega
            have hs_hi : (s : ℤ) ≤ q := by omega
            have hk_hi : 2 * (k : ℤ) ≤ q := by omega
            have hq_z : (4096 : ℤ) ≤ q := by omega
            have hterm1 : (s : ℤ) ^ 2 * (7 * (k : ℤ) + 4) ≤ (s : ℤ) * (q * (4 * q)) := by
              have h1 : 7 * (k : ℤ) + 4 ≤ 4 * q := by linarith only [hk_hi, hq_z]
              calc (s : ℤ) ^ 2 * (7 * (k : ℤ) + 4)
                  = (s : ℤ) * ((s : ℤ) * (7 * (k : ℤ) + 4)) := by ring
                _ ≤ (s : ℤ) * ((q : ℤ) * (4 * q)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul hs_hi h1 (by omega) (by omega)) hs_pos.le
            have hterm2 : (2 * (s : ℤ) + 1) * ((k : ℤ) + 2) ^ 2 < (s : ℤ) * (q ^ 2) := by
              have h2s : 2 * (s : ℤ) + 1 ≤ 3 * s := by omega
              have hk2 : 2 * ((k : ℤ) + 2) ≤ q + 4 := by linarith only [hk_hi]
              have hk2_sq : 4 * ((k : ℤ) + 2) ^ 2 ≤ (q + 4) ^ 2 := by
                have := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ 2 * (k + 2)) hk2 2
                linarith only [this, show (2 * ((k : ℤ) + 2)) ^ 2 = 4 * ((k : ℤ) + 2) ^ 2 by ring]
              have h3q : 3 * ((q : ℤ) + 4) ^ 2 < 4 * q ^ 2 := by
                have hid : 4 * (q : ℤ) ^ 2 - 3 * (q + 4) ^ 2 = q * (q - 24) - 48 := by ring
                have ht : (100 : ℤ) ≤ q * (q - 24) := by
                  calc (100 : ℤ) ≤ q * 1 := by linarith only [hq_z]
                    _ ≤ q * (q - 24) := mul_le_mul_of_nonneg_left (by omega) (by omega)
                linarith only [hid, ht]
              have h4lt : 3 * ((k : ℤ) + 2) ^ 2 < q ^ 2 := by linarith only [hk2_sq, h3q]
              calc (2 * (s : ℤ) + 1) * ((k : ℤ) + 2) ^ 2
                  ≤ (3 * (s : ℤ)) * ((k : ℤ) + 2) ^ 2 :=
                    mul_le_mul_of_nonneg_right h2s (sq_nonneg _)
                _ = (s : ℤ) * (3 * ((k : ℤ) + 2) ^ 2) := by ring
                _ < (s : ℤ) * q ^ 2 := mul_lt_mul_of_pos_left h4lt hs_pos
            linarith only [hterm1, hterm2]
          have hs_nn : (0 : ℤ) ≤ s := by omega
          have hm := mul_le_mul_of_nonneg_left hsum_G hs_nn
          have hmul_id : (s : ℤ) * ((s : ℤ) * (k : ℤ) * ((k : ℤ) - 3)) = (s : ℤ) ^ 2 * (k : ℤ) * ((k : ℤ) - 3) := by ring
          linarith only [hm, hcomb, hsq, hdiff, hbound_5, hmul_id]
        -- Lower bound: `∑_{t=0}^{L-1} (H₀ - s*t)_+ ≥ 5 * q^2` at `L = q / 20`!
        let L : ℕ := q / 20
        have hLk : L ≤ k := by omega
        have hlower : 5 * (q : ℤ) ^ 2 ≤ ∑ t ∈ Finset.range k, max 0 ((H₀ : ℤ) - (s : ℤ) * t) := by
          have hsub : ∑ t ∈ Finset.range L, max 0 ((H₀ : ℤ) - (s : ℤ) * t) ≤
              ∑ t ∈ Finset.range k, max 0 ((H₀ : ℤ) - (s : ℤ) * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hLk) fun _ _ _ => le_max_left _ _
          have hpt : ∀ t ∈ Finset.range L, (q : ℤ) * ((L : ℤ) - t) ≤ max 0 ((H₀ : ℤ) - (s : ℤ) * t) := by
            intro t ht
            have htL : t < L := Finset.mem_range.mp ht
            have hH_z : (q : ℤ) * (L : ℤ) ≤ H₀ := by
              have : q * L ≤ q * q / 20 := by
                have h20 : 20 * L ≤ q := by omega
                have hmul : 20 * (q * L) ≤ q * q :=
                  calc 20 * (q * L) = q * (20 * L) := by ring
                    _ ≤ q * q := Nat.mul_le_mul_left q h20
                omega
              exact_mod_cast le_trans this hH₀_lb
            have hs_z : (s : ℤ) ≤ q := by omega
            refine le_trans ?_ (le_max_right _ _)
            have hst : (s : ℤ) * t ≤ (q : ℤ) * t := mul_le_mul_of_nonneg_right hs_z (Int.natCast_nonneg t)
            linarith only [hH_z, hst]
          have hsum_L2 : 2 * ∑ t ∈ Finset.range L, (q : ℤ) * ((L : ℤ) - t) =
              (q : ℤ) * ((L : ℤ) * ((L : ℤ) + 1)) := by
            have htri : ∀ m : ℕ, 2 * ∑ t ∈ Finset.range m, ((m : ℤ) - t) = (m : ℤ) * ((m : ℤ) + 1) := by
              intro m; induction m with
              | zero => simp
              | succ m ihm =>
                have hshift : ∑ t ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℤ) - t) =
                    ((m : ℤ) + 1) + ∑ t ∈ Finset.range m, ((m : ℤ) - t) := by
                  rw [Finset.sum_range_succ']
                  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
                  rw [add_comm]; congr 1
                  exact Finset.sum_congr rfl fun t _ => by ring
                rw [hshift]; push_cast; linarith only [ihm]
            rw [← Finset.mul_sum]
            calc 2 * ((q : ℤ) * ∑ t ∈ Finset.range L, ((L : ℤ) - t))
                = (q : ℤ) * (2 * ∑ t ∈ Finset.range L, ((L : ℤ) - t)) := by ring
              _ = (q : ℤ) * ((L : ℤ) * ((L : ℤ) + 1)) := by rw [htri L]
          have hbig : 10 * (q : ℤ) ^ 2 ≤ (q : ℤ) * ((L : ℤ) * ((L : ℤ) + 1)) := q_L_big hq
          have h5L : 5 * (q : ℤ) ^ 2 ≤ ∑ t ∈ Finset.range L, (q : ℤ) * ((L : ℤ) - t) := by
            linarith only [hbig, hsum_L2]
          exact le_trans h5L ((Finset.sum_le_sum hpt).trans hsub)
        have hs_pos : (0 : ℤ) < s := by omega
        linarith only [hupper, mul_le_mul_of_nonneg_left hlower hs_pos.le]

/-- **MAIN HEADLINE THEOREM (Turn 16 §§1–2, table-free!):**
For EVERY integer `q ≥ 4096` and `1 ≤ r ≤ q + 1`, every nonempty finite simple loopless
digraph `D` with girth `> q` (`QFree q D`) and minimum out-degree `≥ r` satisfies
`q * r < Fintype.card V`! -/
theorem CH_first_subdiagonal {q r : ℕ} (hq : 4096 ≤ q) (hr1 : 1 ≤ r) (hr_hi : r ≤ q + 1) :
    CH q r := by
  by_cases hsparse : q / 2 + 1 ≥ r
  · exact CH_sparse_wedge hr1 (by omega)
  have hr_lo : q / 2 + 1 < r := by omega
  intro V _ _ _ D hQF hdeg
  by_contra hle; push Not at hle
  obtain ⟨C, hCne, H, hHQF, hHreg, hHSC, hCcard⟩ := terminal_regular_reduction D hQF hdeg
  have : Nonempty C := ⟨⟨hCne.choose, hCne.choose_spec⟩⟩
  have hW_only : r ≤ q → ∀ W : Finset C, ¬ CommonExitCycle q H W := fun hrq W hW => by
    -- If `r ≤ q`, a vertex in `W` has out-degree `r ≤ q`, whereas `W` requires `1 + q = q + 1` exits!
    have hne : W.Nonempty := Finset.card_pos.mp (by rw [hW.card_eq]; omega)
    obtain ⟨v, hv⟩ := hne
    obtain ⟨u, _, huEq⟩ := hW.cyc_unique v hv
    have hsplit : (H.out v).card = (H.out v ∩ W).card + (H.out v \ W).card :=
      (card_inter_add_sdiff (H.out v) W).symm
    rw [hHreg v, huEq, Finset.card_singleton, hW.extSet_eq hv, hW.extSet_card] at hsplit
    omega
  have hfloor := simultaneous_layer_floor hq hr_lo hr_hi H hHQF hHreg hHSC hW_only
  -- §2.5 Global center repayment at half-depths `m = q / 2`, `l = q - m`!
  let m : ℕ := q / 2
  let l : ℕ := q - m
  have hml : m + l = q := by omega
  have hC_le : Fintype.card C ≤ q * r := by
    have : Fintype.card C = C.card := Fintype.card_coe C
    omega
  -- Collect the family `W_cal` of all `CommonExitCycle`s in `H` (pairwise disjoint!).
  classical
  let Wcal : Finset (Finset C) := Finset.univ.filter fun W => CommonExitCycle q H W
  have hWcal_disj : (Wcal : Set (Finset C)).PairwiseDisjoint id := fun W₁ h₁ W₂ h₂ hne =>
    commonExitCycle_disjoint (by omega) hHQF
      (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2 hne
  let U_W : Finset C := Wcal.biUnion id
  -- Canonical root sequence for each center `v : C`:
  --   if `v ∈ W ∈ Wcal`, use `RootKind.cycle W`; else use `RootKind.single v`.
  let rootOf : C → RootKind q H := fun v =>
    if h : ∃ W ∈ Wcal, v ∈ W then
      .cycle h.choose (Finset.mem_filter.mp h.choose_spec.1).2
    else .single v
  -- Eq. `(10)` for any half-depth `j ∈ {m, l}`:
  --   `|P_j(v)| + debit_j(rootOf v) ≥ r * j + (if v ∈ U_W then j - 1 else 0)`
  have h10 : ∀ j, 1 ≤ j → j ≤ (q + 1) / 2 → ∀ v : C,
      r * j + (if v ∈ U_W then j - 1 else 0) ≤ (puncBall H v j).card + (rootOf v).debit j := by
    intro j hj1 hjl v
    have hfl := hfloor j hj1 (by omega) (rootOf v)
    by_cases hv : ∃ W ∈ Wcal, v ∈ W
    · have hvU : v ∈ U_W := Finset.mem_biUnion.mpr ⟨hv.choose, hv.choose_spec.1, hv.choose_spec.2⟩
      rw [ite_eq_left hvU]
      have hW_mem := hv.choose_spec.1
      have hvW := hv.choose_spec.2
      have hW : CommonExitCycle q H hv.choose := (Finset.mem_filter.mp hW_mem).2
      have hroot : rootOf v = .cycle hv.choose hW := by dsimp only [rootOf]; rw [dite_eq_left hv]
      rw [hroot] at hfl ⊢
      have hp := hW.puncBall_card_ge (j := j) (by omega) hHQF hvW (by omega)
      simp only [RootKind.ball, RootKind.c] at hfl
      omega
    · have hvU : v ∉ U_W := fun h => by
        rcases Finset.mem_biUnion.mp h with ⟨W, hWm, hvW⟩
        exact hv ⟨W, hWm, hvW⟩
      rw [ite_eq_right hvU, add_zero]
      have hroot : rootOf v = .single v := by dsimp only [rootOf]; rw [dite_eq_right hv]
      rw [hroot] at hfl ⊢
      simpa [RootKind.ball, RootKind.c] using hfl
  -- Eq. `(11)`: total debit over all centers is at most `∑_{v ∈ U_W} (j - 1)`!
  have h11 : ∀ j, q / 2 ≤ j → j ≤ (q + 1) / 2 →
      ∑ v : C, (rootOf v).debit j ≤ ∑ v : C, if v ∈ U_W then j - 1 else 0 := by
    intro j hjm hjl
    have hj1 : 1 ≤ j := by omega
    -- Rewrite LHS by counting `(v, W)` with `W ∈ Wcal` appearing as a layer `1 ≤ i < j` of `rootOf v`.
    have hlhs_le : ∑ v : C, (rootOf v).debit j ≤
        ∑ W ∈ Wcal, (Finset.univ.filter fun v : C =>
          ∃ i, 1 ≤ i ∧ i < j ∧ (rootOf v).layer i = W).card := by
      have hpt : ∀ v : C, (rootOf v).debit j ≤
          ∑ W ∈ Wcal, if ∃ i, 1 ≤ i ∧ i < j ∧ (rootOf v).layer i = W then 1 else 0 := fun v => by
        classical
        unfold RootKind.debit
        have hsub : ((Finset.Ico 1 j).filter (rootOf v).isWLayer).image (rootOf v).layer ⊆
            Wcal.filter fun W => ∃ i, 1 ≤ i ∧ i < j ∧ (rootOf v).layer i = W := by
          intro W hW
          rcases Finset.mem_image.mp hW with ⟨i, hi, rfl⟩
          obtain ⟨hI, hWL⟩ := Finset.mem_filter.mp hi
          obtain ⟨hi1, hij⟩ := Finset.mem_Ico.mp hI
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, hWL⟩, i, hi1, hij, rfl⟩
        have hinj : Set.InjOn (rootOf v).layer ↑((Finset.Ico 1 j).filter (rootOf v).isWLayer) := by
          intro i₁ hi₁ i₂ hi₂ heq
          by_contra hne
          have hdisj := (rootOf v).layers_disjoint hne
          rw [heq] at hdisj
          have hW : CommonExitCycle q H ((rootOf v).layer i₂) := (Finset.mem_filter.mp hi₂).2
          have hne_W : ((rootOf v).layer i₂).Nonempty :=
            Finset.card_pos.mp (by rw [hW.card_eq]; omega)
          obtain ⟨x, hx⟩ := hne_W
          exact Finset.disjoint_left.mp hdisj hx hx
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj] at hc
        simpa [Finset.sum_boole] using hc
      calc ∑ v : C, (rootOf v).debit j
          ≤ ∑ v : C, ∑ W ∈ Wcal,
              if ∃ i, 1 ≤ i ∧ i < j ∧ (rootOf v).layer i = W then 1 else 0 :=
            Finset.sum_le_sum fun v _ => hpt v
        _ = ∑ W ∈ Wcal, ∑ v : C,
              if ∃ i, 1 ≤ i ∧ i < j ∧ (rootOf v).layer i = W then 1 else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun W _ => by simp [Finset.sum_boole]
    -- Bound each `W ∈ Wcal` by `r * (j - 1)`: charged centers are disjoint from `W ∪ extBall H W (q - j + 1)`!
    have hW_charge : ∀ W ∈ Wcal,
        (Finset.univ.filter fun v : C =>
          ∃ i, 1 ≤ i ∧ i < j ∧ (rootOf v).layer i = W).card ≤ r * (j - 1) := by
      intro W hW_mem
      have hW : CommonExitCycle q H W := (Finset.mem_filter.mp hW_mem).2
      have hr_eq : r = q + 1 := by
        by_contra hne
        exact hW_only (by omega) W hW
      have hdisj_W : Disjoint
          (Finset.univ.filter fun v : C => ∃ i, 1 ≤ i ∧ i < j ∧ (rootOf v).layer i = W) W := by
        rw [Finset.disjoint_left]; intro v hv hvW
        obtain ⟨i, hi1, hij, hlay⟩ := (Finset.mem_filter.mp hv).2
        have hex : ∃ W' ∈ Wcal, v ∈ W' := ⟨W, hW_mem, hvW⟩
        have hW'eq : hex.choose = W := by
          by_contra hne
          exact Finset.disjoint_left.mp (hWcal_disj hex.choose_spec.1 hW_mem hne) hex.choose_spec.2 hvW
        have hroot : rootOf v = .cycle hex.choose (Finset.mem_filter.mp hex.choose_spec.1).2 := by
          dsimp only [rootOf]; rw [dite_eq_left hex]
        rw [hroot] at hlay
        have hW_ne : W.Nonempty := Finset.card_pos.mp (by rw [hW.card_eq]; omega)
        obtain ⟨w, hwW⟩ := hW_ne
        have hw_ball : w ∈ extBall H hex.choose i := (Finset.mem_sdiff.mp (hlay ▸ hwW)).1
        have hwW' : w ∈ hex.choose := hW'eq ▸ hwW
        exact Finset.disjoint_left.mp
          (extBall_disjoint_W hHQF (Finset.mem_filter.mp hex.choose_spec.1).2 (by omega)) hw_ball hwW'
      have hdisj_S : Disjoint
          (Finset.univ.filter fun v : C => ∃ i, 1 ≤ i ∧ i < j ∧ (rootOf v).layer i = W)
          (extBall H W (q - j + 1)) := by
        rw [Finset.disjoint_left]; intro v hv hvS
        obtain ⟨i, hi1, hij, hlay⟩ := (Finset.mem_filter.mp hv).2
        have hreach_v : ∃ w ∈ W, ∃ k₁, 1 ≤ k₁ ∧ k₁ ≤ j - 1 ∧ Walk H k₁ v w := by
          have hW_ne : W.Nonempty := Finset.card_pos.mp (by rw [hW.card_eq]; omega)
          obtain ⟨w, hwW⟩ := hW_ne
          have hw_ball : w ∈ (rootOf v).ball i := (Finset.mem_sdiff.mp (hlay ▸ hwW)).1
          by_cases hex : ∃ W' ∈ Wcal, v ∈ W'
          · have hroot : rootOf v = .cycle hex.choose (Finset.mem_filter.mp hex.choose_spec.1).2 := by
              dsimp only [rootOf]; rw [dite_eq_left hex]
            rw [hroot] at hw_ball
            obtain ⟨k₁, hk1a, hk1b, hw1⟩ := extBall_reach_from_any hHQF
              (Finset.mem_filter.mp hex.choose_spec.1).2 (by omega) hw_ball hex.choose_spec.2
            exact ⟨w, hwW, k₁, hk1a, by omega, hw1⟩
          · have hroot : rootOf v = .single v := by dsimp only [rootOf]; rw [dite_eq_right hex]
            rw [hroot] at hw_ball
            obtain ⟨k₁, hk1a, hk1b, hw1⟩ := (mem_puncBall_iff H v w i).mp hw_ball
            exact ⟨w, hwW, k₁, hk1a, by omega, hw1⟩
        obtain ⟨w, hwW, k₁, hk1a, hk1b, hw1⟩ := hreach_v
        obtain ⟨k₂, hk2a, hk2b, hw2⟩ := extBall_reach_from_any hHQF hW (by omega) hvS hwW
        exact hHQF (k₁ + k₂) (by omega) (by omega) v (hw1.append hw2)
      have hdisj_WS : Disjoint W (extBall H W (q - j + 1)) :=
        (extBall_disjoint_W hHQF hW (by omega)).symm
      have htot := Finset.card_le_univ
        ((Finset.univ.filter fun v : C => ∃ i, 1 ≤ i ∧ i < j ∧ (rootOf v).layer i = W) ∪
         (W ∪ extBall H W (q - j + 1)))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_W, hdisj_S⟩),
          Finset.card_union_of_disjoint hdisj_WS, hW.card_eq] at htot
      have hS_fl := hfloor (q - j + 1) (by omega) (by omega) (.cycle W hW)
      have hdeb_le := (RootKind.cycle W hW).debit_le (j := q - j + 1) (by omega)
      simp only [RootKind.ball, RootKind.c] at hS_fl
      have hS_ge : q * (q - j + 1) ≤ (extBall H W (q - j + 1)).card := by
        rw [hr_eq] at hS_fl
        have : (q + 1) * (q - j + 1) = q * (q - j + 1) + (q - j + 1) := by ring
        omega
      have hC_q : Fintype.card C ≤ q * (q + 1) := by rw [← hr_eq]; exact hC_le
      have hcalc : q * (q + 1) - (q + 1) - q * (q - j + 1) ≤ (q + 1) * (j - 1) := by
        have hsum : q * (q - j + 1) + q * j = q * (q + 1) := by
          rw [← mul_add, show q - j + 1 + j = q + 1 by omega]
        have hqj : q + 1 ≤ q * j := by
          have h2j : 2 ≤ j := by omega
          have := Nat.mul_le_mul_left q h2j
          omega
        have hsub_le : q * (q - j + 1) ≤ q * (q + 1) - (q + 1) := by omega
        have hq1_le : q + 1 ≤ q * (q + 1) := Nat.le_mul_of_pos_left _ (by omega)
        zify [hsub_le, hq1_le, show j ≤ q by omega, show j ≤ q + 1 by omega, show 1 ≤ j by omega]
        nlinarith only [hq, hj1]
      rw [hr_eq]; omega
    have hrhs_eq : ∑ v : C, (if v ∈ U_W then j - 1 else 0) = ∑ W ∈ Wcal, r * (j - 1) := by
      have h1 : ∑ v : C, (if v ∈ U_W then j - 1 else 0) = U_W.card * (j - 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1; congr 1; ext v; simp
      rw [h1, Finset.card_biUnion hWcal_disj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun W hW_mem => ?_
      have hW : CommonExitCycle q H W := (Finset.mem_filter.mp hW_mem).2
      have hr_eq : r = q + 1 := by
        by_contra hne; exact hW_only (by omega) W hW
      change W.card * (j - 1) = r * (j - 1)
      rw [hW.card_eq, hr_eq]
    rw [hrhs_eq]
    exact le_trans hlhs_le (Finset.sum_le_sum hW_charge)
  -- Sum `(10)` and `(11)` at `m` and `l`, then apply `(1)`!
  have hsum_j : ∀ j, q / 2 ≤ j → j ≤ (q + 1) / 2 → Fintype.card C * (r * j) ≤ ∑ v : C, (puncBall H v j).card := by
    intro j hjm hjl
    have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h10 j (by omega) hjl v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have h2 := h11 j hjm hjl
    have hc : ∑ _v : C, r * j = Fintype.card C * (r * j) := by simp
    omega
  have hm_sum := hsum_j m (by omega) (by omega)
  have hl_sum := hsum_j l (by omega) (by omega)
  have hpair := sum_puncBall_pair_le hHQF (by omega : m + l ≤ q)
  rw [Finset.sum_add_distrib] at hpair
  have htot : Fintype.card C * (q * r) ≤ Fintype.card C * (Fintype.card C - 1) := by
    calc Fintype.card C * (q * r)
        = Fintype.card C * (r * m) + Fintype.card C * (r * l) := by
          rw [← mul_add, ← mul_add, hml, mul_comm q r]
      _ ≤ _ := le_trans (Nat.add_le_add hm_sum hl_sum) hpair
  have hpos : 0 < Fintype.card C := Fintype.card_pos
  have hqr : q * r ≤ Fintype.card C - 1 := Nat.le_of_mul_le_mul_left htot hpos
  omega

/-- **Corollary:** `CH(q, q + 1)` holds for EVERY `q ≥ 4096` (table-free crossing of the `q = r`
diagonal strictly into the lower half-plane!). -/
theorem CH_first_subdiagonal_diag_plus_one {q : ℕ} (hq : 4096 ≤ q) : CH q (q + 1) :=
  CH_first_subdiagonal hq (by omega) le_rfl

end SubdiagonalCrossing

end DATG.Turn16

