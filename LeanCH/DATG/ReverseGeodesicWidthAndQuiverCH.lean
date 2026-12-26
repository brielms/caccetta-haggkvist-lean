import LeanCH.DATG.SymbolicReesPooledTreesAndRankTwoSheaf
import LeanCH.DATG.ParabolicAndPKER

/-! # Induced obstructions, directed width, reverse geodesics and path counts -/

open Finset

namespace DATG.Capstone

variable {n m q : ℕ} {D : OrientedDigraph n}

/-- Minimality only among induced subgraphs of this graph. -/
structure InducedGameFailure (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop where
  pos : 0 < n
  free : ¬ D.hasDirectedCycleLe q
  bad : ¬ WeightedBinaryCH q D
  smaller : ∀ {m : ℕ} (f : Fin m → Fin n), Function.Injective f → 0 < m → m < n →
    WeightedBinaryCH q (binaryInduce D f)

theorem inducedGameFailure_exists (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (hb : ¬ WeightedBinaryCH q D) :
    ∃ (m : ℕ) (f : Fin m → Fin n), Function.Injective f ∧
      InducedGameFailure q (binaryInduce D f) := by
  classical
  let P (m : ℕ) := 0 < m ∧ ∃ f : Fin m → Fin n, Function.Injective f ∧
    ¬ WeightedBinaryCH q (binaryInduce D f)
  have hex : ∃ m, P m := ⟨n, hn, id, Function.injective_id, hb⟩
  obtain ⟨hm, f, hi, hbad⟩ := Nat.find_spec hex
  refine ⟨_, f, hi, hm, binaryInduce_qfree hf f, hbad, ?_⟩
  intro k g hg hk hlt
  exact of_not_not fun h => (Nat.find_min hex hlt) ⟨hk, f ∘ g, hi.comp hg, h⟩

namespace InducedGameFailure
open Matrix

/-! The sign argument follows the order-minimal proof in OperadAndTightTwinEquiv,
using only injective restrictions. -/

private lemma restrict_row {D : OrientedDigraph n} (S : Finset (Fin n))
    (e : Fin S.card ≃ S)
    (h : WeightedBinaryCH q (binaryInduce D fun i => (e i).val))
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ i ∈ S, w i + (q : ℝ) * ∑ j ∈ S, (if D.adj i j then w j else 0) ≤ ∑ j ∈ S, w j := by
  have hs (f : Fin n → ℝ) : ∑ i, f (e i) = ∑ j ∈ S, f j := by
    rw [e.sum_comp (fun i : S => f i)]
    exact S.sum_attach f
  obtain ⟨i, hi⟩ := h (fun i => w (e i)) fun i => hw _
  refine ⟨e i, (e i).property, ?_⟩
  rw [OrientedDigraph.outNbrs, sum_filter] at hi
  dsimp only [binaryInduce] at hi
  rw [← hs, ← hs w]
  exact hi

private lemma smaller_row {D : OrientedDigraph n} (h : InducedGameFailure q D)
    {S : Finset (Fin n)} (hne : S.Nonempty) (hlt : S.card < n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ i ∈ S, w i + (q : ℝ) * ∑ j ∈ S, (if D.adj i j then w j else 0) ≤ ∑ j ∈ S, w j := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact restrict_row S e (h.smaller _ (Subtype.val_injective.comp e.injective) (card_pos.mpr hne) hlt) w hw

theorem support {D : OrientedDigraph n} (h : InducedGameFailure q D)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hbad : ∀ i, ∑ j, w j < w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j) :
    ∀ i, 0 < w i := by
  let S := univ.filter fun i => 0 < w i
  have hs (j : Fin n) (hj : j ∉ S) : w j = 0 :=
    le_antisymm (le_of_not_gt fun a => hj (mem_filter.mpr ⟨mem_univ _, a⟩)) (hw j)
  have hne : S.Nonempty := by
    by_contra he
    have hz : ∀ j, w j = 0 := fun j => hs j (fun hj => he ⟨j, hj⟩)
    simpa [hz] using hbad ⟨0, h.pos⟩
  intro j
  by_contra hj
  have hlt : S.card < n := by
    simpa using card_lt_card (show S ⊂ univ from ⟨subset_univ _, fun a =>
      hj (mem_filter.mp (a (mem_univ j))).2⟩)
  obtain ⟨i, _, hi⟩ := smaller_row h hne hlt w hw
  rw [sum_subset (subset_univ S) (fun x _ hx => hs x hx) (f := w),
    sum_subset (subset_univ S) (fun x _ hx => by simp [hs x hx])
      (f := fun x => if D.adj i x then w x else 0), ← sum_filter] at hi
  exact (hbad i).not_ge hi

theorem strong {D : OrientedDigraph n} (h : InducedGameFailure q D) :
    DATGStrong D := by
  classical
  intro x y
  by_contra hn
  let S := univ.filter fun i => ¬ ∃ k, D.hasWalk k i y
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _, hn⟩
  have hlt : S.card < n := by
    simpa using card_lt_card (show S ⊂ univ from ⟨subset_univ _, fun a =>
      (mem_filter.mp (a (mem_univ y))).2 ⟨0, rfl⟩⟩)
  have hs : ∀ i ∈ S, D.outNbrs i ⊆ S := by
    intro i hi j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨k, hk⟩
    exact (mem_filter.mp hi).2 ⟨k+1, j, (mem_filter.mp hj).2, hk⟩
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact h.bad (weightedBinaryCH_of_sink_component S e hs
    (h.smaller _ (Subtype.val_injective.comp e.injective) (card_pos.mpr ⟨_, hx⟩) hlt))


private noncomputable def slack (q : ℕ) (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) +
      (q : ℝ) * (if D.adj i j then 1 else 0) - 1

private lemma slack_apply (w : Fin n → ℝ) (i : Fin n) :
    (slack q D).mulVec w i =
      w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j - ∑ j, w j := by
  simp only [Matrix.mulVec_apply_eq_sum, slack, Matrix.of_apply, sub_mul, add_mul, mul_assoc,
    ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp [OrientedDigraph.outNbrs, sum_filter]

private lemma slack_reverse (q : ℕ) (D : OrientedDigraph n) :
    slack q (binaryReverse D) = (slack q D)ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, slack, Matrix.of_apply]
  by_cases h : i = j
  · subst j
    rfl
  · unfold binaryReverse
    rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private lemma slack_bad :
    ¬ WeightedBinaryCH q D ↔ ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ i, 0 < (slack q D).mulVec w i := by
  simp only [WeightedBinaryCH, slack_apply, sub_pos]
  push Not
  rfl

/-- Moving along a direction of nonnegative slack until the first
coordinate vanishes rules out every negative coordinate. -/
private lemma slack_monotone (h : InducedGameFailure q D) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ (slack q D).mulVec v i) : ∀ i, 0 ≤ v i := by
  have support (u : Fin n → ℝ) (hu : ∀ k, 0 ≤ u k)
      (hs : ∀ k, 0 < (slack q D).mulVec u k) : ∀ k, 0 < u k :=
    support h u hu fun k => sub_pos.mp (by
      rw [← slack_apply]; exact hs k)
  obtain ⟨u, hu, hs⟩ := slack_bad.mp h.bad
  intro i
  by_contra! hi
  obtain ⟨j, hj, hmin⟩ := exists_min_image (univ.filter fun k => v k < 0)
    (fun k => u k / -v k) ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have hj' := neg_pos.mpr (mem_filter.mp hj).2
  let t := u j / -v j
  have ht : 0 < t := div_pos (support u hu hs j) hj'
  have hnn : ∀ k, 0 ≤ (u + t • v) k := by
    intro k
    change 0 ≤ u k + t * v k
    by_cases hk : v k < 0
    · have hl : t ≤ u k / -v k := hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩)
      linarith only [(le_div_iff₀ (neg_pos.mpr hk)).mp hl]
    · exact add_nonneg (hu k) (mul_nonneg ht.le (not_lt.mp hk))
  have hpos : ∀ k, 0 < (slack q D).mulVec (u + t • v) k := by
    intro k
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    exact add_pos_of_pos_of_nonneg (hs k) (mul_nonneg ht.le (hv k))
  have bad := support _ hnn hpos j
  change 0 < u j + t * v j at bad
  have he : t * -v j = u j := div_mul_cancel₀ _ hj'.ne'
  linarith only [he, bad]

private lemma slack_unit (h : InducedGameFailure q D) :
    IsUnit (slack q D).det := by
  refine isUnit_iff_ne_zero.mpr fun he => ?_
  obtain ⟨v, hv, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have h₁ := slack_monotone h v (by rw [heq]; exact fun _ => le_rfl)
  have h₂ := slack_monotone h (-v) (by
    rw [Matrix.mulVec_neg, heq, neg_zero]; exact fun _ => le_rfl)
  exact hv (funext fun i => le_antisymm (neg_nonneg.mp (h₂ i)) (h₁ i))

private lemma slack_nonneg (h : InducedGameFailure q D) (i j : Fin n) :
    0 ≤ (slack q D)⁻¹ i j := by
  refine slack_monotone h (fun k => (slack q D)⁻¹ k j) (fun k => ?_) i
  change 0 ≤ (slack q D * (slack q D)⁻¹) k j
  rw [Matrix.mul_nonsing_inv _ (slack_unit h), Matrix.one_apply]
  split <;> simp

private lemma slack_solve (h : InducedGameFailure q D) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (slack q D).mulVec w = fun _ => 1 := by
  let w := (slack q D)⁻¹.mulVec (fun _ => 1)
  have hw : (slack q D).mulVec w = fun _ => 1 := by
    unfold w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (slack_unit h), Matrix.one_mulVec]
  have hn : ∀ i, 0 ≤ w i := by
    intro i
    unfold w
    rw [Matrix.mulVec_apply_eq_sum]
    exact sum_nonneg fun j _ => mul_nonneg (slack_nonneg h i j) zero_le_one
  refine ⟨w, support h w hn ?_, hw⟩
  intro i
  apply sub_pos.mp
  rw [← slack_apply, hw]
  exact zero_lt_one

/-- The right equalizer at an induced minimum is positive and has mass below one. -/
theorem equalizer (h : InducedGameFailure q D) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧
      (∀ i, x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j = 1) ∧ ∑ i, x i < 1 := by
  obtain ⟨w, hw, he⟩ := slack_solve h
  let t := 1 + ∑ i, w i
  have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => (hw i).le)
  refine ⟨fun i => w i / t, fun i => div_pos (hw i) ht, fun i => ?_, ?_⟩
  · rw [← sum_div, ← mul_div_assoc, ← add_div, div_eq_iff ht.ne', one_mul]
    have hh := congrFun he i
    rw [slack_apply] at hh
    unfold t
    linarith only [hh]
  · rw [← sum_div, div_lt_iff₀ ht, one_mul]
    exact lt_add_of_pos_left _ one_pos

/-- Transposing the nonnegative inverse exhibits a witness on the reverse. -/
private theorem reverse_bad (h : InducedGameFailure q D) :
    ¬ WeightedBinaryCH q (binaryReverse D) := by
  apply slack_bad.mpr
  refine ⟨((slack q D)⁻¹)ᵀ.mulVec (fun _ => 1), fun i => ?_, fun i => ?_⟩
  · rw [Matrix.mulVec_apply_eq_sum]
    exact sum_nonneg fun j _ => mul_nonneg (slack_nonneg h j i) zero_le_one
  rw [slack_reverse, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (slack_unit h), Matrix.transpose_one, Matrix.one_mulVec]
  exact zero_lt_one


theorem reverse (h : InducedGameFailure q D) : InducedGameFailure q (binaryReverse D) := by
  refine ⟨h.pos, binaryReverse_qfree h.free, h.reverse_bad, ?_⟩
  intro k f hi hk hl
  by_contra hb
  obtain ⟨l, g, hg, H⟩ := inducedGameFailure_exists hk
    (binaryInduce_qfree (binaryReverse_qfree h.free) f) hb
  have hle : l ≤ k := by simpa using Fintype.card_le_of_injective g hg
  exact H.reverse_bad (h.smaller (f ∘ g) (hi.comp hg) H.pos (hle.trans_lt hl))

private lemma out (h : InducedGameFailure q D) (hq : 2 ≤ q) :
    ¬ HasOutDomination D := by
  rintro ⟨u, v, hne, hdom⟩
  obtain ⟨E, hf, he⟩ := binary_safe_insertion hne hdom h.free
  have sub (i : Fin n) : D.outNbrs i ⊆ E.outNbrs i := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (he i j).mpr (.inl (mem_filter.mp hj).2)⟩
  have hb : ¬ WeightedBinaryCH q E := by
    intro hg
    apply h.bad
    intro w hw
    obtain ⟨i, hi⟩ := hg w hw
    exact ⟨i, le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (sub i) fun j _ _ => hw j) (Nat.cast_nonneg q))) hi⟩
  obtain ⟨k, f, hi, H⟩ := inducedGameFailure_exists h.pos hf hb
  have both : (∃ a, f a = u) ∧ (∃ b, f b = v) := by
    by_contra hn
    have hl : k < n := by
      have hk : k ≤ n := by simpa using Fintype.card_le_of_injective f hi
      rcases hk.eq_or_lt with e | e
      · subst k
        have hs := Finite.surjective_of_injective hi
        exact (hn ⟨hs u, hs v⟩).elim
      exact e
    apply H.bad
    have eq : binaryInduce E f = binaryInduce D f := by
      have a : (binaryInduce E f).adj = (binaryInduce D f).adj := by
        funext i j
        apply Bool.eq_iff_iff.mpr
        change E.adj (f i) (f j) = true ↔ D.adj (f i) (f j) = true
        rw [he]
        exact ⟨fun r => r.resolve_right fun t => hn ⟨⟨j, t.2⟩, ⟨i, t.1⟩⟩, Or.inl⟩
      exact (show ∀ A B : OrientedDigraph k, A.adj = B.adj → A = B by
        rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
        cases e
        rfl) _ _ a
    rw [eq]
    exact h.smaller f hi H.pos hl
  obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := both
  obtain ⟨w, hw, heq, _⟩ := H.equalizer
  have hsub : insert a ((binaryInduce E f).outNbrs a) ⊆ (binaryInduce E f).outNbrs b := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _, (he _ _).mpr (.inr ⟨hb',ha⟩)⟩) ?_
    intro j hj
    have e : D.adj u (f j) = true := by
      rw [← ha]
      exact ((he _ _).mp (mem_filter.mp hj).2).resolve_right fun t => hne (ha.symm.trans t.1)
    refine mem_filter.mpr ⟨mem_univ _, (he _ _).mpr (.inl ?_)⟩
    rw [hb']
    exact (mem_filter.mp (hdom (mem_filter.mpr ⟨mem_univ _, e⟩))).2
  have hm := sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun j _ _ => (hw j).le)
  rw [sum_insert (by simp [OrientedDigraph.outNbrs, OrientedDigraph.irrefl])] at hm
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  linarith only [heq a, heq b, hw a, hw b, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right hq' (hw a).le]

theorem antichains (h : InducedGameFailure q D) (hq : 2 ≤ q) :
    ¬ HasOutDomination D ∧ ¬ HasOutDomination (binaryReverse D) :=
  ⟨h.out hq, h.reverse.out hq⟩

end InducedGameFailure

theorem InducedGameFailure.order (h : InducedGameFailure q D) : q < n := by
  have hs : ∀ i, ∃ j, D.adj i j = true := by
    intro i
    by_contra! hi
    have hi' : D.outNbrs i = ∅ := by
      ext j
      simp [OrientedDigraph.outNbrs, hi j]
    exact h.bad (weightedBinaryCH_of_sink hi')
  choose f hf using hs
  have hw : ∀ k i, D.hasWalk k i (f^[k] i) := by
    intro k
    induction k with
    | zero => exact fun i => (rfl : i = i)
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply]
      exact ⟨f i, hf i, ih _⟩
  let u : Fin n := ⟨0, h.pos⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => f^[i.val] u) (by simp)
  have bound (i j : Fin (n + 1)) (hlt : i.val < j.val)
      (heq : f^[i.val] u = f^[j.val] u) : q < n := by
    by_contra! hn
    apply h.free
    refine ⟨j.val - i.val, by omega, by omega, f^[i.val] u, ?_⟩
    have w := hw (j.val - i.val) (f^[i.val] u)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← heq] at w
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hl | hg
  · exact bound a b hl he
  · exact bound b a hg he.symm

/-- Sharp loss on deleting one column of a maximizing input. Only the
single-vertex deletion games are used. -/
theorem inducedGame_margin (hn : 0 < n) (hq : 2 ≤ q)
    (hv : 1 < pathGameValue q D hn)
    (hd : ∀ x : Fin n, let S := univ.erase x
      WeightedBinaryCH q (binaryInduce D fun i =>
        ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).val))
    {w : Fin n → ℝ} (hw : PathProbability w)
    (ho : ∀ i, pathGameValue q D hn ≤ binaryRowScore q D w i) :
    let a := univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) w
    0 < pathGameValue q D hn - 1 ∧ pathGameValue q D hn - 1 ≤ (q - 1 : ℝ) * a ∧
      (q - 1 : ℝ) * a ≤ (q - 1 : ℝ) / n := by
  let ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨x, _, hx⟩ := exists_mem_eq_inf' ne w
  dsimp only
  rw [hx]
  refine ⟨sub_pos.mpr hv, ?_, ?_⟩
  · let S := univ.erase x
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    obtain ⟨i, _, hi⟩ := InducedGameFailure.restrict_row S e (hd x) w hw.1
    have eq (f : Fin n → ℝ) : ∑ j ∈ S, f j = ∑ j, f j - f x :=
      eq_sub_of_add_eq (sum_erase_add _ f (mem_univ x))
    rw [eq, eq, hw.2] at hi
    have h := ho i
    rw [binaryRowScore, OrientedDigraph.outNbrs, sum_filter] at h
    have le : (if D.adj i x then w x else 0) ≤ w x := by split <;> simp [hw.1 x]
    linarith only [h, hi, mul_le_mul_of_nonneg_left le (Nat.cast_nonneg q)]
  · have hm : ∑ _i : Fin n, w x ≤ ∑ i, w i :=
      sum_le_sum fun i hi => hx.symm.trans_le (inf'_le _ hi)
    rw [hw.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
    nlinarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hq')]

/-! ## Equitable compression

The quotient player allocates total mass to each cell. In particular the
diagonal contribution in cell i is divided by the size of that cell. -/

namespace DirectedWL

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {c : Fin n → I}

def cell (c : Fin n → I) (i : I) := univ.filter fun x => c x = i

def totals (c : Fin n → I) (w : Fin n → ℝ) (i : I) := ∑ x ∈ cell c i, w x

def uniformLift (c : Fin n → I) (b : I → ℝ) (x : Fin n) :=
  b (c x) / (cell c (c x)).card

structure Equitable (D : OrientedDigraph n) (c : Fin n → I) (a : I → I → ℕ) : Prop where
  onto : Function.Surjective c
  exits : ∀ x j, ((D.outNbrs x).filter fun y => c y = j).card = a (c x) j
  entries : ∀ x y, c x = c y → ∀ j,
    ((D.inNbrs x).filter fun z => c z = j).card =
    ((D.inNbrs y).filter fun z => c z = j).card

def quotientScore (q : ℕ) (c : Fin n → I) (a : I → I → ℕ) (b : I → ℝ) (i : I) :=
  b i / (cell c i).card + q * ∑ j, (a i j : ℝ) * (b j / (cell c j).card)

def quotientValue (q : ℕ) (c : Fin n → I) (a : I → I → ℕ) : ℝ :=
  sSup {t | ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 ∧
    ∀ i, t ≤ quotientScore q c a b i}

variable {a : I → I → ℕ}

private lemma total_eq (c : Fin n → I) (w : Fin n → ℝ) :
    ∑ i, totals c w i = ∑ x, w x :=
  sum_fiberwise_of_maps_to (g := c) (fun _ _ => mem_univ _) w

omit [Fintype I] in
private lemma cell_pos (hc : Function.Surjective c) (i : I) : 0 < (cell c i).card := by
  obtain ⟨x, hx⟩ := hc i
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩

omit [Fintype I] in
theorem totals_lift (hc : Function.Surjective c) (b : I → ℝ) :
    totals c (uniformLift c b) = b := by
  funext i
  have hp : (0 : ℝ) < (cell c i).card := by exact_mod_cast cell_pos hc i
  unfold totals
  rw [sum_congr (s₂ := cell c i) (g := fun _ => b i / (cell c i).card) rfl
    (fun x hx => by simp only [uniformLift, (mem_filter.mp hx).2]),
    sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']

theorem lift_score (h : Equitable D c a) (q : ℕ) (b : I → ℝ) (x : Fin n) :
    binaryRowScore q D (uniformLift c b) x = quotientScore q c a b (c x) := by
  have e : ∑ j, ∑ y ∈ (D.outNbrs x).filter (fun z => c z = j), uniformLift c b y =
      ∑ y ∈ D.outNbrs x, uniformLift c b y :=
    sum_fiberwise_of_maps_to (g := c) (fun _ _ => mem_univ _) _
  rw [binaryRowScore, quotientScore, ← e]
  congr 2
  exact sum_congr rfl fun j _ => by
    rw [sum_congr (g := fun _ => b j / (cell c j).card) rfl
      (fun y hy => by simp only [uniformLift, (mem_filter.mp hy).2]),
      sum_const, h.exits, nsmul_eq_mul]

omit [Fintype I] in
private lemma pair_cell (c : Fin n → I) (D : OrientedDigraph n) (q : ℕ)
    (w : Fin n → ℝ) (i : I) :
    totals c (binaryRowScore q D w) i = ∑ y,
      ((if c y = i then (1 : ℝ) else 0) +
        q * (((D.inNbrs y).filter fun x => c x = i).card : ℝ)) * w y := by
  have e := binary_score_pairing D q (fun x => if c x = i then 1 else 0) w
  simpa [totals, cell, binaryRowScore, sum_filter, ite_mul, ← sum_boole] using e

theorem score_totals (h : Equitable D c a) (q : ℕ) (w : Fin n → ℝ) :
    totals c (binaryRowScore q D (uniformLift c (totals c w))) =
      totals c (binaryRowScore q D w) := by
  funext i
  rw [pair_cell, pair_cell]
  let f (y : Fin n) := (if c y = i then (1 : ℝ) else 0) +
    q * (((D.inNbrs y).filter fun x => c x = i).card : ℝ)
  have group (z : Fin n → ℝ) : ∑ j, ∑ y ∈ cell c j, f y * z y = ∑ y, f y * z y :=
    sum_fiberwise_of_maps_to (g := c) (fun _ _ => mem_univ _) _
  rw [← group, ← group]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨x, hx⟩ := h.onto j
  have e (z : Fin n → ℝ) : ∑ y ∈ cell c j, f y * z y = f x * totals c z j := by
    rw [totals, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have eq := (mem_filter.mp hy).2.trans hx.symm
    simp only [f, eq, h.entries y x eq]
  rw [e, e w, totals_lift h.onto]

/-- Exact directed 1-WL invariance, with no girth condition. -/
theorem game_eq (h : Equitable D c a) (q : ℕ) (hn : 0 < n) :
    pathGameValue q D hn = quotientValue q c a := by
  let S := {t : ℝ | ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 ∧
    ∀ i, t ≤ quotientScore q c a b i}
  have up : ∀ t ∈ S, t ≤ pathGameValue q D hn := by
    rintro t ⟨b, hb, he, ht⟩
    have hp : PathProbability (uniformLift c b) :=
      ⟨fun x => div_nonneg (hb _) (Nat.cast_nonneg _), by
        rw [← total_eq c, totals_lift h.onto, he]⟩
    obtain ⟨x, hx⟩ := (binaryGame_attains q D hn).2 _ hp
    rw [lift_score h] at hx
    exact (ht _).trans hx
  obtain ⟨w, hw, ho⟩ := (binaryGame_attains q D hn).1
  have mem : pathGameValue q D hn ∈ S := by
    refine ⟨totals c w, fun i => sum_nonneg fun x _ => hw.1 x,
      (total_eq c w).trans hw.2, fun i => ?_⟩
    have hp : (0 : ℝ) < (cell c i).card := by exact_mod_cast cell_pos h.onto i
    apply le_of_mul_le_mul_left _ hp
    have e := congrFun (score_totals h q w) i
    unfold totals at e
    rw [← nsmul_eq_mul, ← sum_const, ← nsmul_eq_mul, ← sum_const]
    apply le_trans (sum_le_sum fun x _ => ho x)
    rw [← e]
    exact le_of_eq (sum_congr rfl fun x hx => by
      rw [lift_score h, (mem_filter.mp hx).2]
      rfl)
  exact (IsGreatest.csSup_eq (s := S) ⟨mem, fun _ ht => up _ ht⟩).symm

end

end DirectedWL

/-! ## Suppressing marked paths

The two endpoint maps label the same path partition from opposite ends.
A relation is used for the core since contraction can introduce digons. -/

namespace MarkedCore

def markedTails (D : OrientedDigraph n) := univ.filter fun x => (D.outNbrs x).card = 1
def exits (D : OrientedDigraph n) := (markedTails D)ᶜ
def mark (D : OrientedDigraph n) (x y : Fin n) :=
  x ∈ markedTails D ∧ D.adj x y = true

private lemma many (h : InducedGameFailure q D) {x} (hx : x ∈ exits D) :
    1 < (D.outNbrs x).card := by
  have he : (D.outNbrs x).card ≠ 1 := fun e => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hp : (D.outNbrs x).card ≠ 0 :=
    fun e => h.bad (weightedBinaryCH_of_sink (card_eq_zero.mp e))
  omega

private lemma only (h : InducedGameFailure q D) (hq : 2 ≤ q) {x y z}
    (e : mark D x y) (a : D.adj z y = true) : x = z := by
  by_contra ne
  refine (h.antichains hq).1 ⟨x,z,ne,?_⟩
  intro w hw
  have eq : w = y := card_le_one_iff.mp (mem_filter.mp e.1).2.le hw
    (mem_filter.mpr ⟨mem_univ _, e.2⟩)
  exact eq.symm ▸ (show y ∈ D.outNbrs z from mem_filter.mpr ⟨mem_univ _,a⟩)

theorem reverse_mark (h : InducedGameFailure q D) (hq : 2 ≤ q) {x y}
    (e : mark D x y) : mark (binaryReverse D) y x := by
  refine ⟨mem_filter.mpr ⟨mem_univ _, card_eq_one.mpr ⟨x,?_⟩⟩,e.2⟩
  ext z
  exact ⟨fun hz => mem_singleton.mpr (only h hq e (mem_filter.mp hz).2).symm,
    fun hz => by rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, e.2⟩⟩

private lemma row_bound (h : InducedGameFailure q D) (S : Finset (Fin n))
    (hs : (S : Set (Fin n)).PairwiseDisjoint D.outNbrs) : S.card ≤ q := by
  obtain ⟨w, hw, he, ht⟩ := h.equalizer
  have e : ∑ i ∈ S, (w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j) = ∑ _i ∈ S, (1 : ℝ) :=
    sum_congr rfl fun i _ => he i
  rw [sum_add_distrib, ← mul_sum, ← sum_biUnion hs, sum_const, nsmul_eq_mul, mul_one] at e
  have b (T : Finset (Fin n)) : ∑ i ∈ T, w i < 1 :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ => (hw i).le) ht
  have a : (S.card : ℝ) < q + (1 : ℝ) := by
    linarith only [e, b S, mul_le_mul_of_nonneg_left (b (S.biUnion D.outNbrs)).le
      (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  exact Nat.le_of_lt_succ (by exact_mod_cast a)

theorem exit_exists (h : InducedGameFailure q D) (hq : 2 ≤ q) : (exits D).Nonempty := by
  by_contra hem
  have b := row_bound h univ (by
    intro x _ y _ ne
    refine disjoint_left.mpr fun z hz hz' => ne (only h hq ⟨?_, (mem_filter.mp hz).2⟩
      (mem_filter.mp hz').2)
    exact of_not_not fun hx => hem ⟨x, mem_compl.mpr hx⟩)
  rw [card_univ, Fintype.card_fin] at b
  exact h.order.not_ge b

theorem fewer_than_q (h : InducedGameFailure q D) (hq : 2 ≤ q) :
    (markedTails D).card < q := by
  obtain ⟨u,hu⟩ := exit_exists h hq
  have b := row_bound h (insert u (markedTails D)) (by
    intro x hx y hy ne
    refine disjoint_left.mpr fun z hz hz' => ?_
    rcases mem_insert.mp hx with rfl | hx
    · rcases mem_insert.mp hy with rfl | hy
      · exact ne rfl
      exact ne (only h hq ⟨hy,(mem_filter.mp hz').2⟩ (mem_filter.mp hz).2).symm
    exact ne (only h hq ⟨hx,(mem_filter.mp hz).2⟩ (mem_filter.mp hz').2))
  rw [card_insert_of_notMem (mem_compl.mp hu)] at b
  exact b

/-- The selected last vertex is reached along the unique chain of private arrows. -/
structure Ends (D : OrientedDigraph n) (f : Fin n → Fin n) : Prop where
  range : ∀ x, f x ∈ exits D
  walk : ∀ x, ∃ k, HasWalkRel (mark D) k x (f x)

private lemma reach_exit (h : InducedGameFailure q D) (hq : 2 ≤ q) :
    ∃ f, Ends D f := by
  obtain ⟨b,hb⟩ := exit_exists h hq
  have he (x) : ∃ y ∈ exits D, ∃ k, HasWalkRel (mark D) k x y := by
    obtain ⟨l,hl⟩ := h.strong x b
    induction l generalizing x with
    | zero => exact ⟨b,hb,0,hl⟩
    | succ l ih =>
      obtain ⟨z,e,t⟩ := hl
      by_cases hx : x ∈ markedTails D
      · obtain ⟨y,hy,k,hk⟩ := ih z t
        exact ⟨y,hy,k+1,z,⟨hx,e⟩,hk⟩
      exact ⟨x,mem_compl.mpr hx,0,rfl⟩
  choose f hf hg using he
  exact ⟨f,hf,hg⟩

variable {f g : Fin n → Fin n}

theorem Ends.fixed (hf : Ends D f) {x} (hx : x ∈ exits D) : f x = x := by
  obtain ⟨k,hk⟩ := hf.walk x
  cases k with
  | zero => exact (show x = f x from hk).symm
  | succ k => obtain ⟨_,e,_⟩ := hk; exact (mem_compl.mp hx e.1).elim

theorem Ends.step (hf : Ends D f) {x y} (e : mark D x y) : f x = f y := by
  have unique {i j u v w} (a : HasWalkRel (mark D) i u v) (b : HasWalkRel (mark D) j u w)
      (hv : v ∈ exits D) (hw : w ∈ exits D) : v = w := by
    induction i generalizing u j with
    | zero =>
      change u = v at a
      subst u
      cases j with
      | zero => exact b
      | succ j => obtain ⟨_,h,_⟩ := b; exact (mem_compl.mp hv h.1).elim
    | succ i ih =>
      obtain ⟨z,h,t⟩ := a
      cases j with
      | zero => exact (mem_compl.mp hw ((show u = w from b) ▸ h.1)).elim
      | succ j =>
        obtain ⟨z',h',t'⟩ := b
        have eq : z = z' := card_le_one_iff.mp (mem_filter.mp h.1).2.le
          (mem_filter.mpr ⟨mem_univ _, h.2⟩) (mem_filter.mpr ⟨mem_univ _, h'.2⟩)
        subst z'
        exact ih t t'
  obtain ⟨i,a⟩ := hf.walk x
  obtain ⟨j,b⟩ := hf.walk y
  exact unique a (show HasWalkRel (mark D) (j+1) x (f y) from ⟨y,e,b⟩) (hf.range _) (hf.range _)

theorem Ends.opposite (hf : Ends D f) (hg : Ends (binaryReverse D) g)
    (h : InducedGameFailure q D) (hq : 2 ≤ q) (x) : g (f x) = g x := by
  have aux {k u v} (a : HasWalkRel (mark D) k u v) : g v = g u := by
    induction k generalizing u with
    | zero => exact congrArg g (show u = v from a).symm
    | succ k ih =>
      obtain ⟨z,e,t⟩ := a
      exact (ih t).trans (hg.step (reverse_mark h hq e))
  obtain ⟨_,a⟩ := hf.walk x
  exact aux a


/-- Core arcs run from one exit to the entrance of another block. -/
def arc (D : OrientedDigraph n) (g : Fin n → Fin n) (u v : Fin n) :=
  D.adj u (g v) = true

private lemma port (h : InducedGameFailure q D) (hq : 2 ≤ q)
    (hf : Ends D f) (hg : Ends (binaryReverse D) g) {x y}
    (hx : x ∈ exits D) (e : D.adj x y = true) : g (f y) = y := by
  rw [hf.opposite hg h hq]
  apply hg.fixed
  exact mem_compl.mpr fun hy =>
    mem_compl.mp hx (reverse_mark h.reverse hq (show mark (binaryReverse D) y x from ⟨hy,e⟩)).1

private lemma distinct_heads (h : InducedGameFailure q D) (hq : 2 ≤ q)
    (hf : Ends D f) (hg : Ends (binaryReverse D) g) {x} (hx : x ∈ exits D) :
    ∃ y ∈ exits D, ∃ z ∈ exits D, y ≠ z ∧ arc D g x y ∧ arc D g x z := by
  obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp (many h hx)
  have pa := port h hq hf hg hx (mem_filter.mp ha).2
  have pb := port h hq hf hg hx (mem_filter.mp hb).2
  refine ⟨f a,hf.range a,f b,hf.range b,fun e => ne (pa.symm.trans
    ((congrArg g e).trans pb)),?_,?_⟩
  · rw [arc, pa]; exact (mem_filter.mp ha).2
  · rw [arc, pb]; exact (mem_filter.mp hb).2


/-- The domain of the core relation consists of the path exits. -/
def coreEdge (D : OrientedDigraph n) (g : Fin n → Fin n) (u v : Fin n) :=
  u ∈ exits D ∧ v ∈ exits D ∧ arc D g u v

theorem core_strong (h : InducedGameFailure q D) (hq : 2 ≤ q)
    (hf : Ends D f) (hg : Ends (binaryReverse D) g)
    {u v} (hu : u ∈ exits D) (hv : v ∈ exits D) :
    ∃ k, HasWalkRel (coreEdge D g) k u v := by
  have lift {i j t} (w : D.hasWalk t i j) :
      ∃ l, HasWalkRel (coreEdge D g) l (f i) (f j) := by
    induction t generalizing i with
    | zero => exact ⟨0,congrArg f (show i = j from w)⟩
    | succ t ih =>
      obtain ⟨z,a,b⟩ := w
      obtain ⟨l,r⟩ := ih b
      by_cases e : i ∈ markedTails D
      · rw [hf.step ⟨e,a⟩]; exact ⟨l,r⟩
      have hi : i ∈ exits D := mem_compl.mpr e
      rw [hf.fixed hi]
      exact ⟨l+1,f z,⟨hi,hf.range _,by rw [arc, port h hq hf hg hi a]; exact a⟩,r⟩
  obtain ⟨t,w⟩ := h.strong u v
  simpa only [hf.fixed hu,hf.fixed hv] using lift w

/-- The list records arrivals, including the final return in a closed walk.
Each contributes one arc plus all the marks in the block it enters. -/
theorem length_formula (h : InducedGameFailure q D) (hq : 2 ≤ q)
    (hf : Ends D f) (hg : Ends (binaryReverse D) g) :
    ∃ l : Fin n → ℕ, (∀ v ∈ exits D, HasWalkRel (mark D) (l v) (g v) v) ∧
      ∀ u (L : List (Fin n)), (u :: L).IsChain (coreEdge D g) →
        D.hasWalk (L.length + (L.map l).sum) u ((u :: L).getLast (List.cons_ne_nil _ _)) := by
  let l v := (hf.walk (g v)).choose
  have path (v) (hv : v ∈ exits D) : HasWalkRel (mark D) (l v) (g v) v := by
    have eq := (hg.opposite hf h.reverse hq v).trans (hf.fixed hv)
    have p : HasWalkRel (mark D) (l v) (g v) (f (g v)) := (hf.walk (g v)).choose_spec
    rwa [eq] at p
  refine ⟨l,path,?_⟩
  intro u L
  induction L generalizing u with
  | nil => exact fun _ => rfl
  | cons v L ih =>
    intro a
    obtain ⟨⟨_,hv,e⟩,b⟩ := List.isChain_cons_cons.mp a
    have w := (HasWalkRel_adj_iff D _ _ _).mp
      ((path v hv).mono (s := fun i j => D.adj i j = true) (fun _ _ r => r.2))
    have d : D.hasWalk (l v + 1) u v := ⟨g v,e,w⟩
    rw [List.length_cons,List.map_cons,List.sum_cons,
      show L.length + 1 + (l v + (L.map l).sum) =
        (l v+1) + (L.length + (L.map l).sum) by omega]
    exact binaryWalkAppend d (ih v b)

private lemma large (hf : ¬ D.hasDirectedCycleLe q) (S : Finset (Fin n)) (hs : S.Nonempty)
    (he : ∀ x ∈ S, ∃ y ∈ S, D.adj x y = true) : q < S.card := by
  have a (x : S) : ∃ y : S, D.adj x y = true := by
    obtain ⟨y,hy,e⟩ := he x x.property
    exact ⟨⟨y,hy⟩,e⟩
  choose u hu using a
  have w (k : ℕ) (x : S) : D.hasWalk k x (u^[k] x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact ⟨u x, hu x, ih _⟩
  obtain ⟨x,hx⟩ := hs
  let r : S := ⟨x,hx⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (S.card + 1) => u^[i.val] r) (by simp)
  have aux (a b : Fin (S.card + 1)) (lt : a.val < b.val)
      (e : u^[a.val] r = u^[b.val] r) : q < S.card := by
    by_contra! h
    apply hf
    refine ⟨b.val - a.val, by omega, by omega, u^[a.val] r, ?_⟩
    have t := w (b.val-a.val) (u^[a.val] r)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le, ← e] at t
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l | l
  · exact aux i j l eq
  · exact aux j i l eq.symm

/-- A sinkless set in the core lifts to a sinkless union of entire paths. -/
theorem lift_size (h : InducedGameFailure q D) (hq : 2 ≤ q)
    (hf : Ends D f) (hg : Ends (binaryReverse D) g)
    (S : Finset (Fin n)) (hs : S.Nonempty) (hu : S ⊆ exits D)
    (he : ∀ x ∈ S, ∃ y ∈ S, arc D g x y) :
    q < (univ.filter fun x => f x ∈ S).card := by
  apply large h.free
  · obtain ⟨x,hx⟩ := hs
    exact ⟨x,mem_filter.mpr ⟨mem_univ _, by rwa [hf.fixed (hu hx)]⟩⟩
  intro x hx
  have ha := (mem_filter.mp hx).2
  by_cases e : x ∈ markedTails D
  · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (D.outNbrs x).card by rw [(mem_filter.mp e).2]; decide)
    have a := (mem_filter.mp hy).2
    exact ⟨y,mem_filter.mpr ⟨mem_univ _, by rwa [← hf.step ⟨e,a⟩]⟩,a⟩
  rw [hf.fixed (mem_compl.mpr e)] at ha
  obtain ⟨y,hy,ey⟩ := he x ha
  refine ⟨g y,mem_filter.mpr ⟨mem_univ _,?_⟩,ey⟩
  have b := hg.opposite hf h.reverse hq y
  rw [hf.fixed (hu hy)] at b
  rwa [b]

/-- Both semidegrees are at least two after contracting the marked paths. -/
theorem contraction (h : InducedGameFailure q D) (hq : 2 ≤ q) :
    (markedTails D).card < q ∧ (exits D).Nonempty ∧
    ∃ f g, Ends D f ∧ Ends (binaryReverse D) g ∧
    ∀ x ∈ exits D, ¬ arc D g x x ∧
      (∃ y ∈ exits D, ∃ z ∈ exits D, y ≠ z ∧ arc D g x y ∧ arc D g x z) ∧
      (∃ y ∈ exits D, ∃ z ∈ exits D, y ≠ z ∧ arc D g y x ∧ arc D g z x) := by
  obtain ⟨f,hf⟩ := reach_exit h hq
  obtain ⟨g,hg⟩ := reach_exit h.reverse hq
  refine ⟨fewer_than_q h hq,exit_exists h hq,f,g,hf,hg,fun x hx => ⟨?_,
    distinct_heads h hq hf hg hx,?_⟩⟩
  · intro e
    have b := lift_size h hq hf hg {x} (singleton_nonempty x) (singleton_subset_iff.mpr hx)
      (by simpa using e)
    have a : (univ.filter fun z => f z ∈ ({x} : Finset (Fin n))) ⊆ insert x (markedTails D) := by
      intro z hz
      by_cases m : z ∈ markedTails D
      · exact mem_insert_of_mem m
      exact mem_insert.mpr (.inl ((hf.fixed (mem_compl.mpr m)).symm.trans
        (mem_singleton.mp (mem_filter.mp hz).2)))
    have c := card_le_card a
    rw [card_insert_of_notMem (mem_compl.mp hx)] at c
    have := fewer_than_q h hq
    omega
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := distinct_heads h.reverse hq hg hf (hg.range x)
  have ra := hf.opposite hg h hq a
  have rb := hf.opposite hg h hq b
  rw [hg.fixed ha] at ra
  rw [hg.fixed hb] at rb
  exact ⟨f a,hf.range _,f b,hf.range _,fun e => ne (ra.symm.trans
    ((congrArg g e).trans rb)),ea,eb⟩

private lemma small (h : InducedGameFailure q D) (hq : 2 ≤ q) (hn : n ≤ q+2) : False := by
  obtain ⟨_,_,f,g,hf,hg,k⟩ := contraction h hq
  by_cases hm : (markedTails D).Nonempty
  · obtain ⟨x,hx⟩ := hm
    let S := (exits D).erase (f x)
    have step (u) (hu : u ∈ exits D) : ∃ y ∈ S, arc D g u y := by
      obtain ⟨y,hy,z,hz,ne,a,b⟩ := (k u hu).2.1
      by_cases e : y = f x
      · exact ⟨z,mem_erase.mpr ⟨fun r => ne (e.trans r.symm),hz⟩,b⟩
      exact ⟨y,mem_erase.mpr ⟨e,hy⟩,a⟩
    obtain ⟨y,hy,_⟩ := step _ (hf.range x)
    have l := lift_size h hq hf hg S ⟨y,hy⟩ (erase_subset _ _) fun u hu =>
      step u (mem_erase.mp hu).2
    have ne : x ≠ f x := fun e => mem_compl.mp (hf.range x) (e ▸ hx)
    have a : (univ.filter fun z => f z ∈ S) ⊆ (univ.erase x).erase (f x) := by
      intro z hz
      have b := (mem_erase.mp (mem_filter.mp hz).2).1
      exact mem_erase.mpr ⟨fun e => b ((congrArg f e).trans (hf.fixed (hf.range x))),
        mem_erase.mpr ⟨fun e => b (congrArg f e),mem_univ _⟩⟩
    have c := card_le_card a
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),card_erase_of_mem
      (mem_univ _),card_univ,Fintype.card_fin] at c
    omega
  have e := deltaOutGe2_ch_allK h.pos (by omega : 1 ≤ q) D h.free
    fun x => many h (mem_compl.mpr fun hx => hm ⟨x,hx⟩)
  omega

end MarkedCore

theorem smallOrder_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (h : n ≤ q + 2) : WeightedBinaryCH q D := by
  by_contra hb
  obtain ⟨m,f,hi,H⟩ := inducedGameFailure_exists hn hf hb
  have hle : m ≤ n := by simpa using Fintype.card_le_of_injective f hi
  exact MarkedCore.small H hq (hle.trans h)

namespace MarkedCore

private lemma traceSet {V : Type*} [DecidableEq V] {R : V → V → Prop} {t : ℕ} {x y : V}
    (w : HasWalkRel R t x y) :
    ∃ S : Finset V, S.card ≤ t ∧ (x ∈ S ∨ x = y) ∧ (0 < t → x ∈ S) ∧
      ∀ u ∈ S, ∃ v, R u v ∧ (v ∈ S ∨ v = y) := by
  induction t generalizing x with
  | zero => exact ⟨∅,le_rfl,Or.inr w,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨z,a,b⟩ := w
    obtain ⟨S,hS,hz,_,h⟩ := ih b
    refine ⟨insert x S, (card_insert_le _ _).trans (Nat.succ_le_succ hS),
      Or.inl (mem_insert_self _ _),fun _ => mem_insert_self _ _,?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨z,a,hz.imp_left (fun h => mem_insert_of_mem h)⟩
    obtain ⟨v,e,hv⟩ := h u hu
    exact ⟨v,e,hv.imp_left (fun a => mem_insert_of_mem a)⟩

private lemma shortSet {U : Finset (Fin n)} (hu : U.Nonempty) (R : Fin n → Fin n → Prop)
    (hl : ∀ x ∈ U, ¬ R x x)
    (hd : ∀ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ R x y ∧ R x z) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S ⊆ U ∧ 2*S.card ≤ U.card+1 ∧
      ∀ x ∈ S, ∃ y ∈ S, R x y := by
  classical
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy,z,hz,ne,a,b⟩ := hd x hx
  have tri : 3 ≤ U.card := by
    have sub : insert x ({y,z} : Finset _) ⊆ U :=
      insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have xy : x ≠ y := by rintro rfl; exact hl x hx a
    have xz : x ≠ z := by rintro rfl; exact hl x hx b
    simpa [xy,xz,ne] using card_le_card sub
  by_cases h : ∃ u ∈ U, ∃ v ∈ U, R u v ∧ R v u
  · obtain ⟨u,hu,v,hv,e,t⟩ := h
    refine ⟨{u,v},by simp,insert_subset hu (singleton_subset_iff.mpr hv),?_,?_⟩
    · have h2 : ({u,v} : Finset _).card ≤ 2 := by simpa using card_insert_le u {v}
      omega
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨v,by simp,e⟩
      · exact ⟨u,by simp,t⟩
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let K : OrientedDigraph U.card := {
    adj := fun i j => decide (R (e i) (e j))
    irrefl := fun i => decide_eq_false (hl _ (e i).property)
    antisymm := fun i j hij => decide_eq_false fun hji =>
      h ⟨_,(e i).property,_,(e j).property,of_decide_eq_true hij,hji⟩ }
  have manyK (i) : 2 ≤ (K.outNbrs i).card := by
    obtain ⟨u,hu,v,hv,ne,r,s⟩ := hd _ (e i).property
    apply one_lt_card_iff.mpr
    refine ⟨e.symm ⟨u,hu⟩,e.symm ⟨v,hv⟩,?_,?_,?_⟩
    · simp [K,OrientedDigraph.outNbrs,r]
    · simp [K,OrientedDigraph.outNbrs,s]
    · exact fun eq => ne (congrArg Subtype.val (e.symm.injective eq))
  have cyc : K.hasDirectedCycleLe ((U.card+1)/2) := by
    by_contra hf
    have := deltaOutGe2_ch_allK (by omega) (by omega : 1 ≤ (U.card+1)/2) K hf manyK
    omega
  obtain ⟨t,ht,hl',i,w⟩ := cyc
  obtain ⟨T,hT,_,hi,step⟩ := traceSet ((HasWalkRel_adj_iff K _ _ _).mpr w)
  let p (j) := (e j).val
  refine ⟨T.image p, (show T.Nonempty from ⟨i,hi ht⟩).image _,?_,?_,?_⟩
  · intro u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact (e j).property
  · have hc : (T.image p).card ≤ T.card := card_image_le
    omega
  intro u hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  obtain ⟨k,r,hk⟩ := step _ hj
  exact ⟨_,mem_image_of_mem p (hk.elim id fun eq => eq.symm ▸ hi ht),of_decide_eq_true r⟩

/-- Some block is a singleton. Otherwise even a shortest core return
misses too many marked vertices outside its own blocks. -/
theorem both_large (h : InducedGameFailure q D) (hq : 2 ≤ q) :
    ∃ x, 2 ≤ (D.outNbrs x).card ∧ 2 ≤ (D.inNbrs x).card := by
  obtain ⟨hm,hu,f,g,hf,hg,k⟩ := contraction h hq
  obtain ⟨S,hs,hsub,hc,he⟩ := shortSet hu (arc D g) (fun x hx => (k x hx).1)
    (fun x hx => (k x hx).2.1)
  have l := lift_size h hq hf hg S hs hsub he
  by_contra hn
  let A := (exits D) \ S
  let B := univ.filter fun x => f x ∈ S
  have inv (x) (hx : x ∈ A) : f (g x) = x :=
    (hg.opposite hf h.reverse hq x).trans (hf.fixed (mem_sdiff.mp hx).1)
  have inj : Set.InjOn g A := fun x hx y hy e =>
    (inv x hx).symm.trans ((congrArg f e).trans (inv y hy))
  have d : Disjoint A (A.image g) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx'
    exact hn ⟨_,many h (mem_sdiff.mp hx).1,many h.reverse (hg.range z)⟩
  have d' : Disjoint B (A ∪ A.image g) := by
    refine disjoint_left.mpr fun x hx ha => ?_
    have m := (mem_filter.mp hx).2
    rcases mem_union.mp ha with ha | ha
    · rw [hf.fixed (mem_sdiff.mp ha).1] at m
      exact (mem_sdiff.mp ha).2 m
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    rw [inv z hz] at m
    exact (mem_sdiff.mp hz).2 m
  have bound := card_le_univ (B ∪ (A ∪ A.image g))
  rw [card_union_of_disjoint d',card_union_of_disjoint d,card_image_of_injOn inj,
    Fintype.card_fin] at bound
  have ca : A.card = (exits D).card - S.card := card_sdiff_of_subset hsub
  have cnt : (exits D).card = n - (markedTails D).card := by
    rw [exits,card_compl,Fintype.card_fin]
  change q < B.card at l
  omega

private lemma induced_le (D : OrientedDigraph n) (p : Fin m → Fin n)
    (hi : Function.Injective p) (x) :
    ((binaryInduce D p).outNbrs x).card ≤ (D.outNbrs (p x)).card := by
  rw [← card_image_of_injective _ hi]
  apply card_le_card
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩

end MarkedCore

theorem lowSemidegree_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q)
    (hd : ∀ x, (D.outNbrs x).card ≤ 1 ∨ (D.inNbrs x).card ≤ 1) : WeightedBinaryCH q D := by
  by_contra hb
  obtain ⟨m,p,hp,H⟩ := inducedGameFailure_exists hn hf hb
  obtain ⟨x,a,b⟩ := MarkedCore.both_large H hq
  rcases hd (p x) with l | l
  · exact (a.trans (MarkedCore.induced_le D p hp x)).not_gt (Nat.lt_succ_of_le l)
  · exact (b.trans (MarkedCore.induced_le (binaryReverse D) p hp x)).not_gt (Nat.lt_succ_of_le l)

theorem subcubic_weightedCH (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hd : ∀ x, (D.outNbrs x ∪ D.inNbrs x).card ≤ 3) : WeightedBinaryCH q D := by
  apply lowSemidegree_weightedCH hn hq hf
  intro x
  have d : Disjoint (D.outNbrs x) (D.inNbrs x) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    have e : D.adj y x = true := (mem_filter.mp hy').2
    rw [D.antisymm _ _ (mem_filter.mp hy).2] at e
    contradiction
  have b := hd x
  rw [card_union_of_disjoint d] at b
  omega

/-- Substitution descriptions of bounded arity. The low-semidegree nodes
also allow arbitrary independent unions and ordered sums by iteration. -/
inductive WidthTree (q : ℕ) : {n : ℕ} → OrientedDigraph n → Prop
  | node {m : ℕ} {s : Fin m → ℕ} (G : OrientedDigraph m)
      (H : ∀ i, OrientedDigraph (s i)) (hm : 0 < m) (free : ¬ G.hasDirectedCycleLe q)
      (arity : m ≤ q + 2 ∨ ∀ x, (G.outNbrs x).card ≤ 1 ∨ (G.inNbrs x).card ≤ 1)
      (children : ∀ i, WidthTree q (H i)) : WidthTree q (lexSubstDigraph G H)
  | leaf {m : ℕ} (G : OrientedDigraph m) (hm : 0 < m) (free : ¬ G.hasDirectedCycleLe q)
      (arity : m ≤ q + 2) : WidthTree q G

theorem WidthTree.weightedCH (h : WidthTree q D) (hq : 2 ≤ q) : WeightedBinaryCH q D := by
  induction h with
  | leaf _ hm hf ha => exact smallOrder_weightedCH hm hq hf ha
  | node G H hm hf ha _ ih =>
    exact lexSubstDigraph_weightedBinaryCH G H
      (ha.elim (smallOrder_weightedCH hm hq hf) (lowSemidegree_weightedCH hm hq hf)) ih

/-- Modular width is insensitive to the choice of names on the leaves.
The ambient graph may also discard any subset of the generated arcs. -/
theorem WidthTree.spanning {E : OrientedDigraph m} (h : WidthTree q E) (hq : 2 ≤ q)
    (e : Fin m ≃ Fin n) (he : ∀ i j, D.adj (e i) (e j) = true → E.adj i j = true) :
    WeightedBinaryCH q D := by
  intro w hw
  obtain ⟨i,hi⟩ := h.weightedCH hq (fun j => w (e j)) (fun j => hw (e j))
  rw [OrientedDigraph.outNbrs,sum_filter,e.sum_comp w] at hi
  refine ⟨e i,le_trans ?_ hi⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  rw [OrientedDigraph.outNbrs,sum_filter,← e.sum_comp (fun y => if D.adj (e i) y then w y else 0)]
  apply sum_le_sum
  intro j _
  by_cases a : D.adj (e i) (e j) = true
  · simp [a,he i j a]
  · rw [ite_eq_right a]
    split <;> simp [hw]

end DATG.Capstone

namespace DATG.Capstone.MarkedCore

variable {m n q : ℕ} {D : OrientedDigraph n} {f g : Fin n → Fin n}

/-- Elimination with shortcuts. Stop at the first later vertex. A walk
revisiting its initial vertex may be restarted at its last such visit. -/
inductive Later (D : OrientedDigraph n) (l : Fin n → ℕ) (t : ℕ) :
    Fin n → Fin n → Prop
  | edge {a b} (e : D.adj a b = true) (hb : t < l b) : Later D l t a b
  | step {a b c} (e : D.adj a b = true) (hb : l b ≤ t)
      (h : Later D l t b c) : Later D l t a c

def Thin (D : OrientedDigraph n) (l : Fin n → ℕ) (x : Fin n) : Prop :=
  ∀ y z, Later D l (l x) x y → Later D l (l x) x z → y = z

def Reducible (D : OrientedDigraph n) : Prop :=
  ∃ l : Fin n → ℕ, Function.Injective l ∧ ∀ x, Thin D l x ∨ Thin (binaryReverse D) l x

private lemma reversePath (h : InducedGameFailure q D) (hq : 2 ≤ q) {k a b}
    (w : HasWalkRel (mark (binaryReverse D)) k a b) : HasWalkRel (mark D) k b a := by
  induction k generalizing a with
  | zero => exact (show a = b from w).symm
  | succ k ih =>
    obtain ⟨z,e,r⟩ := w
    exact (ih r).trans (show HasWalkRel (mark D) 1 z a from ⟨a,reverse_mark h.reverse hq e,rfl⟩)

private lemma expandLater (hf : Ends D f) (l : Fin n → ℕ) {t k a b}
    (w : HasWalkRel (mark D) k a b) (hb : t < l b) {u} (e : D.adj u a = true) :
    ∃ z, Later D l t u z ∧ f z = f b := by
  induction k generalizing a u with
  | zero =>
    change a = b at w
    subst a
    exact ⟨b,.edge e hb,rfl⟩
  | succ k ih =>
    obtain ⟨c,d,r⟩ := w
    have inv {s i j} (p : HasWalkRel (mark D) s i j) : f i = f j := by
      induction s generalizing i with
      | zero => exact congrArg f (show i = j from p)
      | succ s hi =>
        obtain ⟨z,a',b'⟩ := p
        exact (hf.step a').trans (hi b')
    rcases le_or_gt (l a) t with m | m
    · obtain ⟨z,hz,eq⟩ := ih r d.2
      exact ⟨z,.step e m hz,eq⟩
    exact ⟨a,.edge e m,(hf.step d).trans (inv r)⟩

private lemma notThin (h : InducedGameFailure q D) (hq : 2 ≤ q)
    (hf : Ends D f) (hg : Ends (binaryReverse D) g)
    (l : Fin n → ℕ) (x : Fin n)
    (maximal : ∀ y, f y = f x → l y ≤ l x)
    (minimal : ∀ y, f y ≠ f x → ∃ b, f b = f y ∧ l x < l b)
    (loop : ∀ y ∈ exits D, ¬ arc D g y y) : ¬ Thin D l x := by
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := distinct_heads h hq hf hg (hf.range x)
  have lift (v) (hv : v ∈ exits D) (e : arc D g (f x) v) :
      ∃ z, Later D l (l x) x z ∧ f z = v := by
    have eq := hf.fixed hv
    have ne' : f v ≠ f x := by
      rw [eq]
      intro ev
      rw [ev] at e
      exact loop _ (hf.range x) e
    obtain ⟨y,hy,ly⟩ := minimal v ne'
    rw [eq] at hy
    obtain ⟨i,wi⟩ := hg.walk y
    rw [← hf.opposite hg h hq y,hy] at wi
    obtain ⟨z,hz,he⟩ := expandLater hf l (reversePath h hq wi) ly e
    refine ⟨z,?_,he.trans hy⟩
    have back {k u v} (w : HasWalkRel (mark D) k u v) (hu : f u = f x)
        (tail : Later D l (l x) v z) : Later D l (l x) u z := by
      induction k generalizing u with
      | zero => exact (show u = v from w).symm ▸ tail
      | succ k ih =>
        obtain ⟨r,d,t⟩ := w
        have hr := (hf.step d).symm.trans hu
        exact .step d.2 (maximal r hr) (ih t hr)
    obtain ⟨k,w⟩ := hf.walk x
    exact back w rfl hz
  obtain ⟨u,hu,eu⟩ := lift a ha ea
  obtain ⟨v,hv,ev⟩ := lift b hb eb
  exact fun ht => ne (eu.symm.trans ((congrArg f (ht u v hu hv)).trans ev))

/-- At the first block to vanish, the last remaining vertex sees two
distinct later blocks in each direction, along the induced shortcuts. -/
theorem no_elimination (h : InducedGameFailure q D) (hq : 2 ≤ q) : ¬ Reducible D := by
  rintro ⟨l,hi,thin⟩
  obtain ⟨_,_,f,g,hf,hg,K⟩ := contraction h hq
  let B (y : Fin n) := univ.filter fun z => f z = f y
  have peak (y) : ∃ z ∈ B y, ∀ b ∈ B y, l b ≤ l z :=
    exists_max_image _ l ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  choose p hp hm using peak
  obtain ⟨r,_,hr⟩ := exists_min_image univ (fun y => l (p y))
    ⟨⟨0,h.pos⟩,mem_univ _⟩
  have same (y) : f (p y) = f y := (mem_filter.mp (hp y)).2
  have top (y) (hy : f y = f (p r)) : l y ≤ l (p r) :=
    hm r y (mem_filter.mpr ⟨mem_univ _,hy.trans (same _)⟩)
  have bot (y) (hy : f y ≠ f (p r)) : ∃ b, f b = f y ∧ l (p r) < l b := by
    refine ⟨p y,same _,lt_of_le_of_ne (hr y (mem_univ _)) ?_⟩
    intro e
    exact hy ((same y).symm.trans (congrArg f (hi e).symm))
  rcases thin (p r) with a | a
  · exact notThin h hq hf hg l _ top bot (fun y hy => (K y hy).1) a
  have iff (u v) : g u = g v ↔ f u = f v := by
    constructor
    · intro e
      rw [← hg.opposite hf h.reverse hq u,← hg.opposite hf h.reverse hq v,e]
    · intro e
      rw [← hf.opposite hg h hq u,← hf.opposite hg h hq v,e]
  refine notThin h.reverse hq hg hf l _ (fun y e => top y ((iff _ _).mp e)) ?_ ?_ a
  · intro y hy
    obtain ⟨b,e,t⟩ := bot y (mt (iff _ _).mpr hy)
    exact ⟨b,(iff _ _).mpr e,t⟩
  · intro y hy e
    have b := (hf.opposite hg h hq y).trans (hg.fixed hy)
    apply (K (f y) (hf.range y)).1
    rw [arc,b]
    exact e

private lemma thin_induce {l : Fin n → ℕ} (p : Fin m → Fin n)
    (hi : Function.Injective p) (x) (h : Thin D l (p x)) :
    Thin (binaryInduce D p) (l ∘ p) x := by
  have lift {u v} (a : Later (binaryInduce D p) (l ∘ p) (l (p x)) u v) :
      Later D l (l (p x)) (p u) (p v) := by
    induction a with
    | edge e t => exact .edge e t
    | step e t _ ih => exact .step e t ih
  exact fun _ _ a b => hi (h _ _ (lift a) (lift b))

theorem reducible_weightedCH (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (h : Reducible D) : WeightedBinaryCH q D := by
  by_contra hb
  obtain ⟨m,p,hp,H⟩ := inducedGameFailure_exists hn hf hb
  obtain ⟨l,hi,thin⟩ := h
  apply no_elimination H hq
  exact ⟨l ∘ p,hi.comp hp,fun x => (thin (p x)).imp
    (thin_induce p hp x) (thin_induce (D := binaryReverse D) p hp x)⟩

end DATG.Capstone.MarkedCore

namespace DATG.Capstone

/-! ### The quiver tests

The Cartan matrix is in traversal order. We count paths over the reals so
that it can act directly on a law. No semisimplicity or diagonalization
is used in the path estimates. -/

namespace QuiverCH

variable {n m q : ℕ} {D : OrientedDigraph n}

/-- The path basis of the quotient by paths of length `q+1`, counted by endpoints. -/
noncomputable def cartan (q : ℕ) (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ range (q+1), D.adjMat ^ k

theorem cartan_diagonal (hf : ¬ D.hasDirectedCycleLe q) (i : Fin n) :
    cartan q D i i = 1 := by
  rw [cartan, Matrix.sum_apply, sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro k h hk
  exact le_antisymm (le_of_not_gt fun hpos =>
    hf ⟨k, by omega, Nat.le_of_lt_succ (mem_range.mp h), i,
      D.adjMat_pow_pos_implies_walk k i i hpos⟩) (D.adjMat_pow_nonneg k i i)

private lemma sum_sub (f : Fin m → Fin n) (hi : Function.Injective f)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) : ∑ i, a (f i) ≤ ∑ i, a i := by
  rw [← sum_image (f := a) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ha i

theorem cartan_induced_le (q : ℕ) (D : OrientedDigraph n) (f : Fin m → Fin n)
    (hi : Function.Injective f) (i j : Fin m) :
    cartan q (binaryInduce D f) i j ≤ cartan q D (f i) (f j) := by
  rw [cartan, cartan, Matrix.sum_apply, Matrix.sum_apply]
  apply sum_le_sum
  intro k hk
  clear hk
  induction k generalizing i with
  | zero => simp [Matrix.one_apply, hi.eq_iff]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    apply le_trans _ (sum_sub f hi (fun t => D.adjMat (f i) t * (D.adjMat ^ k) t (f j))
      fun t => mul_nonneg (D.adjMat_nonneg _ _) (D.adjMat_pow_nonneg _ _ _))
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih t) (D.adjMat_nonneg _ _)

/-- Excess is assessed separately in each column, without cancellation. -/
def ColumnBound (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ j, ∑ i, max (cartan q D i j + cartan q D j i - 2) 0 ≤
    (q : ℝ) * (q - 1) / (2 * (q + 1))

theorem ColumnBound.induce (h : ColumnBound q D) (f : Fin m → Fin n)
    (hi : Function.Injective f) : ColumnBound q (binaryInduce D f) := by
  intro j
  refine le_trans ?_ (h (f j))
  refine le_trans ?_ (sum_sub f hi _ fun i => le_max_right _ _)
  exact sum_le_sum fun i _ => max_le_max
    (sub_le_sub_right (add_le_add (cartan_induced_le q D f hi i j)
      (cartan_induced_le q D f hi j i)) _) le_rfl

/-- Weak nonnegativity of the hereditary Tits form on proper supports. -/
def ProperTits (D : OrientedDigraph n) : Prop :=
  ∀ S : Finset (Fin n), S.card < n → ∀ x : Fin n → ℕ,
    (∑ i ∈ S, ∑ j ∈ S, if D.adj i j then x i * x j else 0) ≤ ∑ i ∈ S, (x i)^2

/-- A forbidden configuration consists of a shortcut, the long route,
and an extra predecessor of the first internal vertex. -/
def ExternalBypass (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∃ k p, ArcBypass q D k p ∧ ∃ z, D.adj z (p 1) = true ∧ ∀ i ≤ k, z ≠ p i

private lemma bypass_segment {k : ℕ} {p : ℕ → Fin n} (hp : ShortcutWalk D k p)
    (i t : ℕ) (hi : i + t ≤ k) : D.hasWalk t (p i) (p (i+t)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [show i + t.succ = i + 1 + t by omega]
    exact ⟨_, hp i (by omega), ih _ (by omega)⟩

private lemma external_of_bad (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hb : ¬ WeightedBinaryCH q D) (ha : ¬ HasOutDomination (binaryReverse D)) :
    ExternalBypass q D := by
  have bypass : ∃ k p, ArcBypass q D k p := by
    by_contra h
    exact hb (superadditive_weightedBinCH hn hq hf (α := fun _ _ => 1)
      ⟨fun _ _ _ => zero_lt_one, fun k p hp => (h ⟨k, p, hp⟩).elim⟩)
  obtain ⟨k,p,hp⟩ := bypass
  have ⟨hk, hqk, hw, he⟩ := hp
  have hne : p 1 ≠ p k := by
    intro h
    have t := bypass_segment hw 1 (k-1) (by omega)
    rw [show 1+(k-1) = k by omega, ← h] at t
    exact hf ⟨_, by omega, by omega, _, t⟩
  have hd : ¬ D.inNbrs (p 1) ⊆ D.inNbrs (p k) := fun h => ha ⟨_, _, hne, h⟩
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hd
  have ez := (mem_filter.mp hz).2
  refine ⟨k, p, ⟨hk, hqk, hw, he⟩, z, ez, ?_⟩
  intro i hi hzi
  by_cases h0 : i = 0
  · subst i
    exact hz' (mem_filter.mpr ⟨mem_univ _, hzi.symm ▸ he⟩)
  have t := bypass_segment hw 1 (i-1) (by omega)
  rw [show 1+(i-1) = i by omega, ← hzi] at t
  exact hf ⟨i-1+1, by omega, by omega, z, p 1, ez, t⟩

private lemma col_degree (D : OrientedDigraph n) (j : Fin n) :
    ∑ i, D.adjMat i j = (D.inDeg j : ℝ) :=
  (binaryReverse D).adjMat_row_sum j

private lemma total_degree (D : OrientedDigraph n) :
    ∑ i, (D.outDeg i : ℝ) = ∑ i, (D.inDeg i : ℝ) := by
  simp_rw [← D.adjMat_row_sum, ← col_degree]
  rw [sum_comm]

private lemma tits_erase (h : ProperTits D) (f : Fin m → Fin n) (hi : Function.Injective f)
    (v : Fin m) :
    ∑ i ∈ univ.erase v, ∑ j ∈ univ.erase v, (binaryInduce D f).adjMat i j ≤ (m : ℝ) - 1 := by
  let S := univ.erase v
  have hm : m ≤ n := by simpa using Fintype.card_le_of_injective f hi
  have hp : 0 < m := Fin.pos v
  have he : S.card = m - 1 := by simp [S]
  have ht := h (S.image f) (by rw [card_image_of_injective _ hi, he]; omega) (fun _ => 1)
  rw [sum_image hi.injOn] at ht
  simp only [sum_image hi.injOn, one_pow, sum_const, smul_eq_mul, mul_one, he] at ht
  rw [show (m : ℝ)-1 = ↑(m-1 : ℕ) by rw [Nat.cast_sub hp, Nat.cast_one]]
  unfold OrientedDigraph.adjMat binaryInduce
  simp only [Matrix.of_apply]
  exact_mod_cast ht

private lemma tits_edges (h : ProperTits D) (f : Fin m → Fin n) (hi : Function.Injective f) :
    ((m : ℝ) - 2) * (∑ j, ((binaryInduce D f).inDeg j : ℝ)) ≤ m * ((m : ℝ) - 1) := by
  let E := binaryInduce D f
  have H (v : Fin m) :
      (∑ j, (E.inDeg j : ℝ)) - E.inDeg v - E.outDeg v ≤ (m : ℝ) - 1 := by
    have ht := tits_erase h f hi v
    change ∑ i ∈ univ.erase v, ∑ j ∈ univ.erase v, E.adjMat i j ≤ _ at ht
    simp only [sum_erase_eq_sub (mem_univ v), sum_sub_distrib, E.adjMat_row_sum,
      col_degree, E.adjMat_diag, total_degree] at ht
    linarith
  have ht := sum_le_sum (s := univ) fun v _ => H v
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    total_degree] at ht
  change ((m : ℝ) - 2) * (∑ j, (E.inDeg j : ℝ)) ≤ _
  linarith

private lemma ineq_degree (hq : 2 ≤ q)
    (ha : ¬ HasOutDomination (binaryReverse D)) (hin : ∀ i, 1 ≤ D.inDeg i)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (he : ∀ i, x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j = 1) (ht : ∑ i, x i < 1) :
    3 * n < (∑ i, D.inDeg i) + 2 * (q + 1) := by
  have hex (j) : ∃ i, i ∈ D.inNbrs j := card_pos.mp (hin j)
  choose f hf using hex
  have fp {j} (hj : D.inDeg j = 1) : D.inNbrs j = {f j} := by
    obtain ⟨i, hi⟩ := card_eq_one.mp hj
    have hfi := hf j
    rw [hi, mem_singleton] at hfi
    rw [hi, hfi]
  let T := univ.filter fun j => D.inDeg j = 1
  have inj : Set.InjOn f T := by
    intro i hi j hj hij
    by_contra ne
    apply ha
    refine ⟨i, j, ne, ?_⟩
    change D.inNbrs i ⊆ D.inNbrs j
    rw [fp (mem_filter.mp hi).2, fp (mem_filter.mp hj).2, hij]
  have hunique (j) (hj : D.inDeg j = 1) : D.outNbrs (f j) = {j} := by
    ext k
    rw [mem_singleton]
    constructor
    · intro hk
      by_contra hne
      apply ha
      refine ⟨j,k,Ne.symm hne,?_⟩
      change D.inNbrs j ⊆ D.inNbrs k
      rw [fp hj, singleton_subset_iff]
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
    · rintro rfl
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hf _)).2⟩
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have cap (j) : (q : ℝ) * x j ≤ 1 := by
    have hw : j ∈ D.outNbrs (f j) := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hf _)).2⟩
    have hl := single_le_sum (f := x) (fun i _ => (hx i).le) hw
    linarith only [he (f j), hx (f j), mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg q)]
  have point (j) :
      2 * ((D.inDeg j : ℝ) - 1) * q * x j ≤
        (D.inDeg j : ℝ) * q * x j + ((D.inDeg j : ℝ) - 2) +
          (if D.inDeg j = 1 then x (f j) else 0) := by
    split
    next hj =>
      have hw := he (f j)
      rw [hunique j hj, sum_singleton] at hw
      rw [hj, Nat.cast_one]
      linarith
    next hj =>
      have hd : (2 : ℝ) ≤ D.inDeg j := by exact_mod_cast (show 2 ≤ D.inDeg j by
        have := hin j; omega)
      linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (cap j))]
  have hs := sum_le_sum (s := univ) fun j _ => point j
  have hp : (∑ j, if D.inDeg j = 1 then x (f j) else 0) ≤ ∑ j, x j := by
    rw [← sum_filter, ← sum_image (f := x) inj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (hx j).le
  have eq := binary_score_pairing D q (fun _ => 1) x
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul,
    add_mul, sum_add_distrib] at eq
  have eq' : (n : ℝ) = ∑ j, x j + ∑ j, (D.inDeg j : ℝ) * q * x j := by
    rw [eq]
    congr 1
    exact sum_congr rfl fun i _ => by rw [mul_comm (q : ℝ), OrientedDigraph.inDeg]

  have lhs : (∑ j, 2 * ((D.inDeg j : ℝ) - 1) * q * x j) =
      2 * (∑ j, (D.inDeg j : ℝ) * q * x j) - 2 * q * ∑ j, x j := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [lhs, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hl : 3 * (n : ℝ) < (∑ j, (D.inDeg j : ℝ)) + 2 * (q + 1) := by
    linarith only [hs, hp, eq', ht, mul_lt_mul_of_pos_left ht (show 0 < (q : ℝ) by linarith)]
  exact_mod_cast hl


private noncomputable def countTo (D : OrientedDigraph n) (k : ℕ) (j : Fin n) :=
  ∑ i, (D.adjMat ^ k) i j

private noncomputable def countFrom (D : OrientedDigraph n) (k : ℕ) (i : Fin n) :=
  ∑ j, (D.adjMat ^ k) i j

private lemma countTo_succ (D : OrientedDigraph n) (k : ℕ) (j : Fin n) :
    countTo D (k+1) j = ∑ i ∈ D.inNbrs j, countTo D k i := by
  rw [binary_in_sum]
  unfold countTo
  simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul]
  rw [sum_comm]

private lemma countFrom_succ (D : OrientedDigraph n) (k : ℕ) (i : Fin n) :
    countFrom D (k+1) i = ∑ j ∈ D.outNbrs i, countFrom D k j := by
  rw [binary_out_sum]
  unfold countFrom
  simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
  rw [sum_comm]

private lemma to_lower (hin : ∀ i, 1 ≤ D.inDeg i) (k : ℕ) (i : Fin n) :
    1 ≤ countTo D k i := by
  induction k generalizing i with
  | zero => simp [countTo, Matrix.one_apply]
  | succ k ih =>
    rw [countTo_succ]
    refine le_trans ?_ (sum_le_sum fun j _ => ih j)
    simpa [OrientedDigraph.inDeg] using (show (1 : ℝ) ≤ D.inDeg i by exact_mod_cast hin i)

private lemma from_lower (hout : ∀ i, 1 ≤ D.outDeg i) (k : ℕ) (i : Fin n) :
    1 ≤ countFrom D k i := by
  induction k generalizing i with
  | zero => simp [countFrom, Matrix.one_apply]
  | succ k ih =>
    rw [countFrom_succ]
    refine le_trans ?_ (sum_le_sum fun j _ => ih j)
    simpa [OrientedDigraph.outDeg] using (show (1 : ℝ) ≤ D.outDeg i by exact_mod_cast hout i)

private lemma count_pair (D : OrientedDigraph n) (k : ℕ) (x : Fin n → ℝ) :
    ∑ j, countTo D (k+1) j * x j =
    ∑ i, countTo D k i * ∑ j ∈ D.outNbrs i, x j := by
  simp only [countTo_succ, binary_in_sum, binary_out_sum, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [sum_comm]

private lemma count_growth (hin : ∀ i, 1 ≤ D.inDeg i) (hout : ∀ i, 1 ≤ D.outDeg i)
    (k : ℕ) :
    (n : ℝ) + k * ((∑ j, (D.inDeg j : ℝ)) - n) ≤ ∑ j, countTo D k j := by
  induction k with
  | zero => simp [countTo, Matrix.one_apply]
  | succ k ih =>
    have hc := count_pair D k (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hc
    have step (i) : countTo D k i + (D.outDeg i - 1 : ℝ) ≤
        countTo D k i * D.outDeg i := by
      have hi : (1 : ℝ) ≤ D.outDeg i := by exact_mod_cast hout i
      nlinarith only [to_lower hin k i, hi]
    have hs := sum_le_sum (s := univ) fun i _ => step i
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      card_univ, Fintype.card_fin, total_degree] at hs
    rw [hc, Nat.cast_succ]
    unfold OrientedDigraph.outDeg at hs
    linarith only [hs, ih]

private lemma moment_sum {x : Fin n → ℝ}
    (he : ∀ i, x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j = 1) :
    ((q : ℝ) + 1) * (∑ j, (∑ i, cartan q D i j) * x j) =
      (∑ k ∈ range q, ∑ i, countTo D k i) + q * ∑ j, x j +
        ∑ j, countTo D q j * x j := by
  let L (k : ℕ) := ∑ i, countTo D k i * x i
  have recu (k) : L k + q * L (k+1) = ∑ i, countTo D k i := by
    unfold L
    rw [count_pair, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      linear_combination countTo D k i * he i
  have hL : (∑ j, (∑ i, cartan q D i j) * x j) = ∑ k ∈ range (q+1), L k := by
    unfold L countTo cartan
    simp only [Matrix.sum_apply]
    rw [sum_comm (s := range (q+1))]
    exact sum_congr rfl fun j _ => by rw [sum_comm, sum_mul]
  have hh := sum_congr (s₁ := range q) rfl fun k _ => recu k
  rw [sum_add_distrib, ← mul_sum] at hh
  have h0 : L 0 = ∑ j, x j := by simp [L, countTo, Matrix.one_apply]
  rw [hL]
  linear_combination hh + sum_range_succ L q + (q : ℝ) * sum_range_succ' L q + (q : ℝ) * h0


/-- Pairing a distribution with itself gives the entire cutoff-two result. -/
theorem cutoffTwo_weightedCH (hn : 0 < n) (D : OrientedDigraph n) :
    WeightedBinaryCH 2 D := by
  intro x hx
  by_contra! hb
  have hpos : ∃ i, 0 < x i := by
    by_contra! h
    have hz (i) := le_antisymm (h i) (hx i)
    simpa [hz] using hb ⟨0,hn⟩
  obtain ⟨r,hr⟩ := hpos
  have hc := sum_lt_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hb i).le (hx i))
    ⟨r, mem_univ _, mul_lt_mul_of_pos_left (hb r) hr⟩
  have hp (i j) : (if i = j then x i * x j else 0) +
      x i * (D.adjMat i j * x j) + x j * (D.adjMat j i * x i) ≤ x i * x j := by
    by_cases hij : i = j
    · simp [hij, D.adjMat_diag]
    rw [ite_eq_right hij]
    linarith only [mul_le_mul_of_nonneg_right (D.adjMat_pair_le_one i j)
      (mul_nonneg (hx i) (hx j))]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hp i j
  simp only [sum_add_distrib] at hs
  rw [sum_comm (f := fun i j => x j * (D.adjMat j i * x i))] at hs
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum] at hs
  simp only [Nat.cast_ofNat, mul_add, mul_left_comm (x _) (2 : ℝ), sum_add_distrib,
    ← mul_sum, binary_out_sum] at hc
  linarith only [hs, hc]

private lemma lower_moment (hq : 2 ≤ q) (hin : ∀ i, 1 ≤ D.inDeg i)
    (hout : ∀ i, 1 ≤ D.outDeg i) :
    (q : ℝ) * n + q * ((q : ℝ)-1) / 2 * ((∑ j, (D.inDeg j : ℝ)) - n) ≤
      ∑ k ∈ range q, ∑ i, countTo D k i := by
  have hk := sum_le_sum (s := range q) fun k _ => count_growth hin hout k
  have hs : ∑ k ∈ range q, (k : ℝ) = (q : ℝ) * (q-1) / 2 := by
    have h : (∑ k ∈ range q, (k : ℝ)) * 2 = (q : ℝ) * (q-1) := by
      rw [show (q : ℝ)-1 = ↑(q-1 : ℕ) by rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]]
      simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two q)
    linarith
  rwa [sum_add_distrib, ← sum_mul, hs, sum_const, card_range, nsmul_eq_mul] at hk

private lemma column_cap (h : ColumnBound q D) (hout : ∀ i, 1 ≤ D.outDeg i) (j : Fin n) :
    ∑ i, cartan q D i j ≤
      2 * (n : ℝ) + q * ((q : ℝ) - 1) / (2 * (q + 1)) - (q + 1) := by
  have hs := (sum_le_sum (s := univ) fun i _ =>
    le_max_left (cartan q D i j + cartan q D j i - 2) 0).trans (h j)
  have hl : (q : ℝ) + 1 ≤ ∑ i, cartan q D j i := by
    simp only [cartan, Matrix.sum_apply]
    rw [sum_comm]
    apply le_trans _ (sum_le_sum (s := range (q+1)) fun k _ => from_lower hout k j)
    simp
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  linarith only [hs, hl]

private lemma scalar_excess {Q N E t : ℝ}
    (hq : 3 ≤ Q) (hn : Q+1 ≤ N) (hm : 3*N + 1 ≤ E + 2*(Q+1)) (ht : t < 1)
    (hb : Q*N + Q*(Q-1)/2*(E-N) + (Q+1)*t ≤
      (Q+1)*(2*N + Q*(Q-1)/(2*(Q+1)) - (Q+1))*t) : False := by
  have hd : (Q+1) * (Q*(Q-1)/(2*(Q+1))) = Q*(Q-1)/2 := by
    field_simp
  have hs : Q*(Q-1) ≥ Q+2 := by nlinarith
  have hp : 0 < (Q+1)*(2*N - (Q+1) - 1) + Q*(Q-1)/2 := by
    have ht' : 0 < 2*N - (Q+1) - 1 := by linarith
    have hq' : 0 < Q-1 := by linarith
    positivity
  have hu := mul_lt_mul_of_pos_left ht hp
  have hw := mul_le_mul_of_nonneg_left hm (show 0 ≤ Q*(Q-1)/2 by nlinarith)
  have hr := mul_le_mul_of_nonneg_right hs (show 0 ≤ N-(Q+1) by linarith)
  linarith only [hb, hu, hw, hr, congrArg (fun z => z*t) hd]

private lemma column_contra (h : ColumnBound q D) (hq : 3 ≤ q)
    (hn : q+1 ≤ n) (hin : ∀ i, 1 ≤ D.inDeg i) (hout : ∀ i, 1 ≤ D.outDeg i)
    (hedeg : 3*n < (∑ i, D.inDeg i) + 2 * (q+1))
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (he : ∀ i, x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j = 1) (ht : ∑ i, x i < 1) :
    False := by
  have hs := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (column_cap h hout i) (hx i).le
  rw [← mul_sum] at hs
  have hlast := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (to_lower hin q i) (hx i).le
  simp only [one_mul] at hlast
  refine scalar_excess (Q := q) (N := n) (E := ∑ j, (D.inDeg j : ℝ)) (by exact_mod_cast hq)
    (by exact_mod_cast hn) (by exact_mod_cast Nat.succ_le_of_lt hedeg) ht ?_
  have hm := moment_sum he
  have hw := lower_moment (show 2 ≤ q by omega) hin hout
  linarith only [hw, hm, hlast, mul_le_mul_of_nonneg_left hs (show 0 ≤ (q : ℝ) + 1 by positivity)]


/-! #### A finite test on the covering tree

The tree consists of the line 0,…,8 and an extra leaf pointing to 4.
Local injectivity is precisely the condition for its map to lift to an
embedded subtree of the ordinary covering tree. An increasing height in
0,…,q (height zero at the extra leaf) kills the relation term of the
bound Tits form. This test needs only ten vertices of the tree. -/

def ForkTitsTest (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ (u : ℕ → Fin n) (z : Fin n) (r : ℕ → ℕ),
    (∀ i ≤ 8, r i ≤ q) → 0 < r 4 →
    (∀ i < 8, (D.adj (u i) (u (i+1)) = true ∧ r i < r (i+1)) ∨
      (D.adj (u (i+1)) (u i) = true ∧ r (i+1) < r i)) →
    (∀ i < 7, u i ≠ u (i+2)) →
    D.adj z (u 4) = true → z ≠ u 3 → z ≠ u 5 →
    ∀ (x : ℕ → ℕ) (a : ℕ),
      (∑ i ∈ range 8, x i * x (i+1)) + a * x 4 ≤ (∑ i ∈ range 9, x i ^ 2) + a^2

/-- The test vector is 1,2,3,4,5,4,3,2,1 on the line and 2 at the leaf.
It has Tits value -1, uniformly in the length of the bypass. -/
theorem ForkTitsTest.excludes (h : ForkTitsTest q D) (hf : ¬ D.hasDirectedCycleLe q) :
    ¬ ExternalBypass q D := by
  rintro ⟨k,p,⟨hk,hkq,hw,ha⟩,z,hz,ho⟩
  have inj {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (he : p i = p j) : i = j := by
    have aux (a b : ℕ) (hab : a < b) (hb : b ≤ k) (e : p a = p b) : False := by
      have hh := bypass_segment hw a (b-a) (by omega)
      rw [Nat.add_sub_of_le hab.le, ← e] at hh
      exact hf ⟨_, by omega, by omega, _, hh⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (aux i j hij hj he).elim
    · exact hij
    · exact (aux j i hij hi he.symm).elim
  let r (i : ℕ) := (i + (k-2)) % (k+1)
  have bound (i) : r i ≤ k := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have step (i) : (r i < k ∧ r (i+1) = r i + 1) ∨ (r i = k ∧ r (i+1) = 0) := by
    have heq : r (i+1) = (r i + 1) % (k+1) := by
      unfold r
      rw [Nat.mod_add_mod, show i+1+(k-2) = i+(k-2)+1 by omega]
    rcases (bound i).eq_or_lt with e | e
    · exact .inr ⟨e, by rw [heq, e, Nat.mod_self]⟩
    · exact .inl ⟨e, heq.trans (Nat.mod_eq_of_lt (by omega))⟩
  have h3 : r 3 = 0 := by
    unfold r
    rw [show 3+(k-2) = k+1 by omega, Nat.mod_self]
  have h4 : r 4 = 1 := by
    have hstep : (r 3 < k ∧ r 4 = r 3 + 1) ∨ (r 3 = k ∧ r 4 = 0) := step 3
    omega
  have h5 : r 5 = 2 := by
    have hstep : (r 4 < k ∧ r 5 = r 4 + 1) ∨ (r 4 = k ∧ r 5 = 0) := step 4
    omega
  have arc (i : ℕ) (_ : i < 8) :
      (D.adj (p (r i)) (p (r (i+1))) = true ∧ r i < r (i+1)) ∨
      (D.adj (p (r (i+1))) (p (r i)) = true ∧ r (i+1) < r i) := by
    rcases step i with ⟨he,hs⟩ | ⟨he,hs⟩
    · exact .inl ⟨by rw [hs]; exact hw _ he, by omega⟩
    · exact .inr ⟨by rw [hs, he]; exact ha, by omega⟩
  have diff (i : ℕ) (_ : i < 7) : p (r i) ≠ p (r (i+2)) := by
    intro e
    have := inj (bound _) (bound _) e
    have e₁ := step i
    have e₂ : (r (i+1) < k ∧ r (i+2) = r (i+1) + 1) ∨
        (r (i+1) = k ∧ r (i+2) = 0) := step (i+1)
    omega
  have hh := h (fun i => p (r i)) z r (fun i _ => (bound i).trans hkq) (by omega)
    arc diff (by rw [h4]; exact hz) (by rw [h3]; exact ho _ (by omega))
    (by rw [h5]; exact ho _ hk) (fun i => if i ≤ 4 then i + 1 else 9 - i) 2
  norm_num [sum_range_succ] at hh


/-- A forward walk of q distinct tails avoids every predecessor of its root. -/
theorem predecessor_bound (hf : ¬ D.hasDirectedCycleLe q)
    (hs : ∀ i, 1 ≤ D.outDeg i) (r : Fin n) : q + D.inDeg r ≤ n := by
  have hne (i) : (D.outNbrs i).Nonempty := card_pos.mp (hs i)
  choose f h using hne
  let p (i : ℕ) := f^[i] r
  have walk : ShortcutWalk D q p := by
    intro i _
    unfold p
    rw [Function.iterate_succ_apply']
    exact (mem_filter.mp (h _)).2
  have diff (i j : ℕ) (hi : i < j) (hj : j < q) (he : p i = p j) : False := by
    have t := bypass_segment walk i (j-i) (by omega)
    rw [Nat.add_sub_of_le hi.le, ← he] at t
    exact hf ⟨_, by omega, by omega, _, t⟩
  have hi : Set.InjOn p (range q) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact (diff i j h (mem_range.mp hj) e).elim
    · exact h
    · exact (diff j i h (mem_range.mp hi) e.symm).elim
  have hd : Disjoint ((range q).image p) (D.inNbrs r) := by
    apply disjoint_left.mpr
    intro j hj he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hk := mem_range.mp hi
    have t := bypass_segment walk 0 i (by omega)
    rw [zero_add] at t
    exact hf ⟨i+1, by omega, by omega, p i, r, (mem_filter.mp he).2, t⟩
  have ht := card_le_univ ((range q).image p ∪ D.inNbrs r)
  simpa [card_union_of_disjoint hd, card_image_of_injOn hi, OrientedDigraph.inDeg] using ht

private lemma fork_size (hf : ¬ D.hasDirectedCycleLe q)
    (hs : ∀ i, 1 ≤ D.outDeg i) (hb : ExternalBypass q D) : q+2 ≤ n := by
  obtain ⟨k,p,hp,z,hz,ho⟩ := hb
  have hz0 := ho 0 (Nat.zero_le k)
  have hs' : ({z,p 0} : Finset (Fin n)) ⊆ D.inNbrs (p 1) := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨mem_univ _,hz⟩, mem_filter.mpr ⟨mem_univ _,
      hp.2.2.1 0 (by have := hp.1; omega)⟩⟩
  have hi : 2 ≤ D.inDeg (p 1) := by simpa [hz0, OrientedDigraph.inDeg] using card_le_card hs'
  exact (Nat.add_le_add_left hi _).trans (predecessor_bound hf hs (p 1))

private lemma degree_floor (hb : ¬ WeightedBinaryCH q D) : ∀ i, 1 ≤ D.outDeg i := by
  intro i
  by_contra! h
  exact hb (weightedBinaryCH_of_sink (i := i) (card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ h))))


/-- Any induced-minimal failure has an actual bypass with an external
predecessor. -/
theorem failure_bypass (hq : 2 ≤ q) (h : InducedGameFailure q D) :
    ExternalBypass q D :=
  external_of_bad h.pos hq h.free h.bad (h.antichains hq).2

/-- Pillar 36, Theorem 6, in the original weighted game. -/
theorem no_external_bypass_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (h : ¬ ExternalBypass q D) :
    WeightedBinaryCH q D := by
  by_contra hb
  obtain ⟨m,f,hi,H⟩ := inducedGameFailure_exists hn hf hb
  obtain ⟨k,p,hp,z,hz,ho⟩ := failure_bypass hq H
  exact h ⟨k,f ∘ p,⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩,f z,hz,fun i hi' e =>
    ho i hi' (hi e)⟩

/-- Only the fork cases of the covering-tree test (18) are needed. -/
theorem fork_tits_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (h : ForkTitsTest q D) :
    WeightedBinaryCH q D :=
  no_external_bypass_weightedCH hn hq hf (h.excludes hf)

/-- The edge surplus is at least twice the order surplus plus one.
The argument charges private heads to distinct predecessors. -/
theorem failure_edge_excess (hq : 2 ≤ q) (h : InducedGameFailure q D) :
    3 * n < (∑ i, D.inDeg i) + 2 * (q + 1) := by
  obtain ⟨x,hx,he,ht⟩ := h.equalizer
  exact ineq_degree hq (h.antichains hq).2 (degree_floor h.reverse.bad) x hx he ht

/-- Pillar 36, (21a). All matrices use tail rows. -/
theorem column_excess_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (h : ColumnBound q D) :
    WeightedBinaryCH q D := by
  rcases hq.eq_or_lt with e | hq'
  · subst q
    exact cutoffTwo_weightedCH hn D
  by_contra hb
  obtain ⟨m,f,hi,H⟩ := inducedGameFailure_exists hn hf hb
  obtain ⟨x,hx,he,ht⟩ := H.equalizer
  exact column_contra (h.induce f hi) hq' H.order (degree_floor H.reverse.bad)
    (degree_floor H.bad) (failure_edge_excess hq H) x hx he ht

/-- Entrywise Cartan comparison is the zero-excess special case. -/
theorem cartan_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q)
    (h : ∀ i j, cartan q D i j + cartan q D j i ≤ 2) :
    WeightedBinaryCH q D := by
  apply column_excess_weightedCH hn hq hf
  intro j
  have he (i) := max_eq_right (sub_nonpos.mpr (h i j))
  simp only [he, sum_const_zero]
  have hp : 0 ≤ (q : ℝ)-1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  positivity

/-- Weak nonnegativity on proper induced subgraphs suffices. Testing
only the all-ones vectors after one deletion from the obstruction already
contradicts the edge surplus. -/
theorem proper_tits_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (h : ProperTits D) :
    WeightedBinaryCH q D := by
  by_contra hb
  obtain ⟨m,f,hi,H⟩ := inducedGameFailure_exists hn hf hb
  have hm := fork_size H.free (degree_floor H.bad) (failure_bypass hq H)
  have he := failure_edge_excess hq H
  have hb' : (m : ℝ) + 3 ≤ ∑ j, ((binaryInduce D f).inDeg j : ℝ) := by
    exact_mod_cast (show m + 3 ≤ ∑ j, (binaryInduce D f).inDeg j by omega)
  have hl : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  linarith only [hl, tits_edges h f hi, mul_le_mul_of_nonneg_left hb'
    (show 0 ≤ (m : ℝ) - 2 by linarith)]

end QuiverCH

end DATG.Capstone

namespace DATG.Capstone

/-! ### Reverse geodesic packings (Pillar 34, Theorem 6)

A positive integral multiplicity vector is encoded by a surjection from
a finite set of copies. Each incoming copy names its unique full chain.
Ranks start at one, while the chain index starts at zero. -/

namespace ReverseChains

noncomputable section
open scoped Classical

variable {n m q : ℕ} {D : OrientedDigraph n} {C : Type*} {a : C → Fin n}

structure Packing (q : ℕ) (D : OrientedDigraph n) (a : C → Fin n) where
  onto : Function.Surjective a
  p : Fin n → C → ℕ → C
  first : ∀ r c, p r c 0 = c
  step : ∀ r c, D.adj (a c) r = true → ∀ i, i+1 < q →
    D.adj (a (p r c (i+1))) (a (p r c i)) = true
  shortest : ∀ r c, D.adj (a c) r = true → ∀ i, i < q →
    ∀ k, D.hasWalk k (a (p r c i)) r → i+1 ≤ k
  inj : ∀ r c d, D.adj (a c) r = true → D.adj (a d) r = true →
    ∀ i j, i < q → j < q → p r c i = p r d j → c = d ∧ i = j

private lemma bound_exists (q : ℕ) (D : OrientedDigraph n) (x r : Fin n) :
    ∃ k, k = q+1 ∨ D.hasWalk k x r := ⟨q+1, Or.inl rfl⟩

/-- An unreachable distance or a distance beyond q is recorded as q+1. -/
def distance (q : ℕ) (D : OrientedDigraph n) (x r : Fin n) :=
  Nat.find (bound_exists q D x r)

private lemma dist_le {x r : Fin n} {k : ℕ} (h : D.hasWalk k x r) :
    distance q D x r ≤ k := Nat.find_min' (bound_exists q D x r) (.inr h)

private lemma dist_spec {x r : Fin n} (h : distance q D x r ≤ q) :
    D.hasWalk (distance q D x r) x r := by
  have hs : distance q D x r = q+1 ∨ D.hasWalk (distance q D x r) x r :=
    Nat.find_spec (bound_exists q D x r)
  exact hs.resolve_left (by omega)

variable (P : Packing q D a)

theorem Packing.walk {r c} (hc : D.adj (a c) r = true) {i} (hi : i < q) :
    D.hasWalk (i+1) (a (P.p r c i)) r := by
  induction i with
  | zero => rw [P.first]; exact ⟨r, hc, rfl⟩
  | succ i ih => exact ⟨_, P.step r c hc i hi, ih (by omega)⟩

theorem Packing.rank {r c} (hc : D.adj (a c) r = true) {i} (hi : i < q) :
    distance q D (a (P.p r c i)) r = i+1 := by
  have hl := dist_le (q := q) (P.walk hc hi)
  exact le_antisymm hl (P.shortest r c hc i hi _ (dist_spec (by omega)))

theorem Packing.away {r c} (hc : D.adj (a c) r = true) {i} (hi : i < q) :
    a (P.p r c i) ≠ r := fun e => by
  have := P.shortest r c hc i hi 0 e
  omega

variable [Fintype C]

def mass (a : C → Fin n) (r : Fin n) : ℝ := ∑ c, if a c = r then 1 else 0

private lemma mass_pos (r) (ha : Function.Surjective a) : 0 < mass a r := by
  obtain ⟨c,hc⟩ := ha r
  unfold mass
  refine sum_pos' ?_ ⟨c, mem_univ _, by simp [hc]⟩
  intro i _
  split <;> simp

private lemma push_mass (a : C → Fin n) (f : Fin n → ℝ) :
    ∑ i, mass a i * f i = ∑ c, f (a c) := by
  simp only [mass, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

private lemma mass_sum (a : C → Fin n) : ∑ i, mass a i = (Fintype.card C : ℝ) := by
  simpa using push_mass a (fun _ => 1)

def demand (D : OrientedDigraph n) (a : C → Fin n) (r : Fin n) :=
  univ.filter fun c => D.adj (a c) r = true

private lemma neighbor_mass (s : Finset (Fin n)) :
    ∑ i ∈ s, mass a i = ((univ.filter fun c => a c ∈ s).card : ℝ) := by
  unfold mass
  rw [sum_comm]
  simp only [sum_ite_eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma demand_mass (r : Fin n) :
    ∑ i ∈ D.inNbrs r, mass a i = ((demand D a r).card : ℝ) := by
  rw [neighbor_mass]
  simp [demand, OrientedDigraph.inNbrs]

def slots (q : ℕ) (D : OrientedDigraph n) (a : C → Fin n) (r : Fin n) :=
  demand D a r ×ˢ range q

def Packing.used (r : Fin n) : Finset C :=
  (slots q D a r).image fun t => P.p r t.1 t.2

def Packing.unused (r : Fin n) : Finset C :=
  (univ.filter fun c => a c ≠ r) \ P.used r

private lemma used_sum (r) (f : C → ℝ) :
    ∑ c ∈ P.used r, f c = ∑ c ∈ demand D a r, ∑ i ∈ range q, f (P.p r c i) := by
  have hi : Set.InjOn (fun t : C × ℕ => P.p r t.1 t.2) (slots q D a r) := by
    rintro ⟨c,i⟩ hc ⟨d,j⟩ hd e
    obtain ⟨hc,hi⟩ := mem_product.mp hc
    obtain ⟨hd,hj⟩ := mem_product.mp hd
    obtain ⟨rfl,rfl⟩ := P.inj r c d (mem_filter.mp hc).2 (mem_filter.mp hd).2
      i j (mem_range.mp hi) (mem_range.mp hj) e
    rfl
  rw [Packing.used, sum_image hi, slots, sum_product]

private lemma used_sub (r) : P.used r ⊆ univ.filter fun c => a c ≠ r := by
  intro c hc
  obtain ⟨⟨d,i⟩,hd,rfl⟩ := mem_image.mp hc
  obtain ⟨hd,hi⟩ := mem_product.mp hd
  exact mem_filter.mpr ⟨mem_univ _, P.away (mem_filter.mp hd).2 (mem_range.mp hi)⟩

/-- The number of unused copies is the exact column slack. -/
theorem Packing.slack (r) :
    mass a r + q * ∑ i ∈ D.inNbrs r, mass a i + (P.unused r).card =
      (Fintype.card C : ℝ) := by
  have hcard := used_sum P r (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_range] at hcard
  have hpart := card_sdiff_add_card_eq_card (used_sub P r)
  have hcut := card_filter_add_card_filter_not (s := (univ : Finset C)) (fun c => a c = r)
  rw [card_univ] at hcut
  rw [demand_mass, mass, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hp : (P.unused r).card + (P.used r).card +
      (univ.filter fun c => a c = r).card = Fintype.card C := by
    unfold Packing.unused
    rw [hpart, add_comm]
    exact hcut
  have hp' := congrArg (Nat.cast : ℕ → ℝ) hp
  push_cast at hp'
  linarith only [hp',hcard]


private lemma pairing (w : Fin n → ℝ) :
    (∑ i, mass a i * binaryRowScore q D w i) + (∑ i, (P.unused i).card * w i) =
      (Fintype.card C : ℝ) * ∑ i, w i := by
  unfold binaryRowScore
  rw [binary_score_pairing, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← add_mul, P.slack]

private lemma copy_pos (hn : 0 < n) (ha : Function.Surjective a) :
    0 < (Fintype.card C : ℝ) := by
  obtain ⟨c,_⟩ := ha ⟨0,hn⟩
  exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty C from ⟨c⟩)

/-- The quantitative score bound (25), without division by the total mass. -/
theorem Packing.score_gap (hn : 0 < n) (w : Fin n → ℝ) :
    ∃ i, (∑ r, (P.unused r).card * w r) ≤
      (Fintype.card C : ℝ) * ((∑ r, w r) - binaryRowScore q D w i) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (binaryRowScore q D w)
    ⟨⟨0,hn⟩,mem_univ _⟩
  have h := sum_le_sum (s := univ) fun j hj =>
    mul_le_mul_of_nonneg_left (hi j hj) (mass_pos j P.onto).le
  rw [← sum_mul, mass_sum] at h
  exact ⟨i, by linarith only [h, pairing P w]⟩

include P in
theorem Packing.weightedCH (hn : 0 < n) : WeightedBinaryCH q D := by
  intro w hw
  obtain ⟨i,hi⟩ := P.score_gap hn w
  have h := (sum_nonneg (s := univ) fun j _ =>
    mul_nonneg (Nat.cast_nonneg (P.unused j).card) (hw j)).trans hi
  exact ⟨i, sub_nonneg.mp (nonneg_of_mul_nonneg_right h (copy_pos hn P.onto))⟩

/-- Twice the centered truncated distance, with the root removed. -/
def centered (q : ℕ) (D : OrientedDigraph n) (x r : Fin n) : ℝ :=
  if x = r then 0 else 2 * (min (distance q D x r) q : ℕ) - ((q : ℝ)+1)

private lemma dist_pos {x r : Fin n} (hne : x ≠ r) : 0 < distance q D x r := by
  by_contra! h
  have hw := dist_spec (h.trans (Nat.zero_le q))
  rw [Nat.eq_zero_of_le_zero h] at hw
  exact hne hw

private lemma trip (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) {x r : Fin n} (hne : x ≠ r) :
    q+1 ≤ min (distance q D x r) q + min (distance q D r x) q := by
  have h := dist_pos (q := q) (D := D) hne
  have h' := dist_pos (q := q) (D := D) hne.symm
  by_contra! bad
  have h₁ : distance q D x r ≤ q := by omega
  have h₂ : distance q D r x ≤ q := by omega
  exact hf ⟨_, by omega, by omega, x, binaryWalkAppend (dist_spec h₁) (dist_spec h₂)⟩

private lemma center_pair (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) (x r : Fin n) :
    0 ≤ centered q D x r + centered q D r x := by
  by_cases he : x = r
  · simp [he,centered]
  have h : (q : ℝ)+1 ≤ (min (distance q D x r) q : ℕ) + (min (distance q D r x) q : ℕ) := by
    exact_mod_cast trip hq hf he
  rw [centered, centered, ite_eq_right he, ite_eq_right (Ne.symm he)]
  linarith only [h]

private lemma center_rank_sum :
    ∑ i ∈ range q, (2 * ((i : ℝ)+1) - ((q : ℝ)+1)) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    simp only [Nat.cast_succ]
    have he := sum_congr (s₁ := range q) rfl fun i _ =>
      (show 2 * ((i : ℝ)+1) - ((q : ℝ)+1+1) = 2 * ((i : ℝ)+1) - ((q : ℝ)+1) - 1 by ring)
    rw [he, sum_sub_distrib, ih, sum_const, card_range, nsmul_eq_mul]
    ring

private lemma center_used (r : Fin n) :
    ∑ c ∈ P.used r, centered q D (a c) r = 0 := by
  rw [used_sum]
  apply sum_eq_zero
  intro c hc
  have he := (mem_filter.mp hc).2
  refine Eq.trans (sum_congr rfl ?_) center_rank_sum
  intro i hi
  have hm := mem_range.mp hi
  rw [centered, ite_eq_right (P.away he hm), P.rank he hm, min_eq_left hm, Nat.cast_add, Nat.cast_one]

private lemma center_unused (r : Fin n) :
    ∑ c, centered q D (a c) r = ∑ c ∈ P.unused r, centered q D (a c) r := by
  rw [Packing.unused, sum_sdiff_eq_sub (used_sub P r), center_used, sub_zero]
  symm
  apply sum_subset (filter_subset _ _)
  intro c hc hc'
  have h : a c = r := Classical.byContradiction fun he => hc' (mem_filter.mpr ⟨hc,he⟩)
  simp [centered, h]

/-- The paired excess in (26), summed over the ordered copies. -/
def excess (q : ℕ) (D : OrientedDigraph n) (a : C → Fin n) (c d : C) :=
  centered q D (a c) (a d) + centered q D (a d) (a c)

/-- Identity and stability (26). The ordered-pair sum is four times the
unordered excess since each distance was centered and doubled. -/
theorem Packing.stability (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) :
    0 ≤ (∑ d, ∑ c, excess q D a c d) ∧
    (∑ d, ∑ c, excess q D a c d) =
      2 * ∑ d, ∑ c ∈ P.unused (a d), centered q D (a c) (a d) ∧
    (∑ d, ∑ c, excess q D a c d) ≤
      2 * ((q : ℝ)-1) * ∑ d, ((P.unused (a d)).card : ℝ) := by
  have eq : (∑ d, ∑ c, excess q D a c d) =
      2 * ∑ d, ∑ c ∈ P.unused (a d), centered q D (a c) (a d) := by
    simp only [excess, sum_add_distrib, ← center_unused P]
    rw [sum_comm (f := fun d c => centered q D (a d) (a c)), two_mul]
  refine ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => center_pair hq hf _ _, eq, ?_⟩
  rw [eq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro c _
  unfold centered
  split
  · have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  · have ht : ((min (distance q D (a c) (a d)) q : ℕ) : ℝ) ≤ q := by
      exact_mod_cast min_le_right _ _
    linarith


/-- The marked adjugate column argument from OperadAndTightTwinEquiv. -/
private theorem marked_direction (D : OrientedDigraph n) (hq : 2 ≤ q) (v : Fin n) :
    ∃ h : Fin n → ℝ, (∑ i, h i) < 0 ∧
      ∀ i, i ≠ v → h i + (q : ℝ) * ∑ j ∈ D.outNbrs i, h j = 0 := by
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if D.adj i j then 1 else 0
  let B : Matrix (Fin n) (Fin n) ℤ := 1 + (q : ℤ) • A
  let c : Fin n → ℤ := fun i => B.adjugate i v
  have : Fact (1 < q) := ⟨hq⟩
  let φ := Int.castRingHom (ZMod q)
  have hB : φ.mapMatrix B = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, B, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
    have hqz : φ (q : ℤ) = 0 := by change ((q : ℤ) : ZMod q) = 0; simp
    rw [hqz, zero_mul, add_zero]
    split_ifs <;> simp
  have hadj : φ.mapMatrix B.adjugate = 1 := by
    rw [φ.map_adjugate, hB, Matrix.adjugate_one]
  have hc : (∑ i, c i) ≠ 0 := by
    have h : φ (∑ i, c i) = 1 := by
      rw [map_sum]
      change ∑ i, φ.mapMatrix B.adjugate i v = 1
      rw [hadj]
      simp [Matrix.one_apply]
    intro he
    rw [he, map_zero] at h
    exact zero_ne_one h
  have hrow (i : Fin n) (hi : i ≠ v) :
      c i + (q : ℤ) * ∑ j ∈ D.outNbrs i, c j = 0 := by
    have h := congrFun (congrFun (Matrix.mul_adjugate B) i) v
    have hm : B * B.adjugate = B.adjugate + (q : ℤ) • (A * B.adjugate) := by
      change (1 + (q : ℤ) • A) * B.adjugate = _
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [hm, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, Matrix.one_apply, ite_eq_right hi, mul_zero, Matrix.mul_apply] at h
    simpa [A, c, OrientedDigraph.outNbrs, sum_filter, ite_mul] using h
  let S : ℝ := (∑ i, c i : ℤ)
  have hS : S ≠ 0 := by unfold S; exact_mod_cast hc
  refine ⟨fun i => -S * (c i : ℝ), ?_, ?_⟩
  · rw [← mul_sum, ← Int.cast_sum]
    change -S * S < 0
    nlinarith [sq_pos_of_ne_zero hS]
  · intro i hi
    have h : (c i : ℝ) + (q : ℝ) * ∑ j ∈ D.outNbrs i, (c j : ℝ) = 0 := by
      exact_mod_cast hrow i hi
    rw [← mul_sum]
    linear_combination -S * h

private lemma positive_equalizer (hq : 2 ≤ q) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ i, binaryRowScore q D w i = 1) (v : Fin n) : 0 < w v := by
  by_contra! hn
  have hz := le_antisymm hn (hw v)
  obtain ⟨p,hp,hz'⟩ := marked_direction (binaryReverse D) hq v
  have hb := binary_score_pairing D q p w
  change (∑ i, p i * binaryRowScore q D w i) = _ at hb
  simp only [he, mul_one] at hb
  apply hp.ne
  refine hb.trans (sum_eq_zero ?_)
  intro i _
  by_cases h : i = v
  · simp [h,hz]
  · exact mul_eq_zero_of_left (hz' i h) _

/-- At value one every copy off the root is used. -/
theorem Packing.exhaustion (hn : 0 < n) (hq : 2 ≤ q)
    (hv : pathGameValue q D hn = 1) : ∀ r, P.unused r = ∅ := by
  obtain ⟨w,hw,ho⟩ := (binaryGame_attains q D hn).1
  rw [hv] at ho
  have hs := pairing P w
  rw [hw.2, mul_one] at hs
  have hh (i) : 0 ≤ (P.unused i).card * w i := mul_nonneg (Nat.cast_nonneg _) (hw.1 _)
  have hl (i) : 0 ≤ mass a i * (binaryRowScore q D w i - 1) :=
    mul_nonneg (mass_pos i P.onto).le (sub_nonneg.mpr (ho i))
  have hz : (∑ i, mass a i * (binaryRowScore q D w i - 1)) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => hl i)
    simp only [mul_sub, mul_one, sum_sub_distrib, mass_sum]
    linarith only [hs, sum_nonneg (s := univ) (fun i _ => hh i)]
  have he (i) : binaryRowScore q D w i = 1 := by
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => hl j)).mp hz i (mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (mass_pos i P.onto).ne')
  simp only [he, mul_one, mass_sum] at hs
  have hz' : (∑ i, (P.unused i).card * w i) = 0 := by linarith only [hs]
  intro r
  have hr := (sum_eq_zero_iff_of_nonneg (fun j _ => hh j)).mp hz' r (mem_univ _)
  have hc := (mul_eq_zero.mp hr).resolve_right (positive_equalizer hq w hw.1 he r).ne'
  exact card_eq_zero.mp (by exact_mod_cast hc)

private lemma covered_distance (hs : ∀ r, P.unused r = ∅) (x r : Fin n) (hne : x ≠ r) :
    distance q D x r ≤ q := by
  obtain ⟨c,rfl⟩ := P.onto x
  have hc : c ∈ P.used r := by
    by_contra h
    have hm : c ∈ P.unused r := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hne⟩,h⟩
    rw [hs] at hm
    exact notMem_empty _ hm
  obtain ⟨⟨d,i⟩,hd,rfl⟩ := mem_image.mp hc
  obtain ⟨hd,hi⟩ := mem_product.mp hd
  rw [P.rank (mem_filter.mp hd).2 (mem_range.mp hi)]
  exact mem_range.mp hi

/-- Equality forces every round trip to have the same length. The two
distances are realized by walks, including when one has length q. -/
theorem Packing.round_trip (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hs : ∀ r, P.unused r = ∅) (x r : Fin n) (hne : x ≠ r) :
    distance q D x r + distance q D r x = q+1 ∧
    D.hasWalk (distance q D x r) x r ∧ D.hasWalk (distance q D r x) r x := by
  have h₁ := covered_distance P hs x r hne
  have h₂ := covered_distance P hs r x hne.symm
  refine ⟨?_, dist_spec h₁, dist_spec h₂⟩
  obtain ⟨c,rfl⟩ := P.onto x
  obtain ⟨d,rfl⟩ := P.onto r
  have he := (P.stability hq hf).2.1
  simp only [hs, sum_empty, sum_const_zero, mul_zero] at he
  have hp (i j) : 0 ≤ excess q D a i j := center_pair hq hf _ _
  have hj := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    sum_nonneg (s := univ) fun i _ => hp i j)).mp he d (mem_univ _)
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => hp i d)).mp hj c (mem_univ _)
  rw [excess, centered, centered, ite_eq_right hne, ite_eq_right hne.symm,
    min_eq_left h₁, min_eq_left h₂] at hi
  have heq : (distance q D (a c) (a d) : ℝ) + distance q D (a d) (a c) = (q : ℝ)+1 := by
    linarith only [hi]
  exact_mod_cast heq

theorem Packing.closes (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hs : ∀ r, P.unused r = ∅) {r c} (hc : D.adj (a c) r = true) :
    D.adj r (a (P.p r c (q-1))) = true := by
  have hi : q-1 < q := by omega
  obtain ⟨h,_,hw⟩ := P.round_trip hq hf hs _ _ (P.away hc hi)
  rw [P.rank hc hi] at h
  rw [show distance q D r (a (P.p r c (q-1))) = 1 by omega] at hw
  obtain ⟨u,hu,he⟩ := hw
  exact (show u = a (P.p r c (q-1)) from he) ▸ hu

private lemma Packing.closed_lower (hn : 0 < n) (hq : 2 ≤ q)
    (hs : ∀ r, P.unused r = ∅)
    (hclose : ∀ r c, D.adj (a c) r = true → D.adj r (a (P.p r c (q-1))) = true)
    (r : Fin n) : 1 ≤ binaryRowScore q D (fun i => mass a i / (Fintype.card C : ℝ)) r := by
  have hp := copy_pos hn P.onto
  let w := fun i => mass a i / (Fintype.card C : ℝ)
  change 1 ≤ binaryRowScore q D w r
  have hi : Set.InjOn (fun c => P.p r c (q-1)) (demand D a r) := by
    intro c hc d hd e
    exact (P.inj _ _ _ (mem_filter.mp hc).2 (mem_filter.mp hd).2 _ _
      (by omega) (by omega) e).1
  have hm : ((demand D a r).image fun c => P.p r c (q-1)) ⊆
      univ.filter fun c => a c ∈ D.outNbrs r := by
    intro t ht
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hclose _ _ (mem_filter.mp hc).2⟩⟩
  have hb := card_le_card hm
  rw [card_image_of_injOn hi] at hb
  have hl : (∑ i ∈ D.inNbrs r, mass a i) ≤ ∑ i ∈ D.outNbrs r, mass a i := by
    rw [demand_mass, neighbor_mass]
    exact_mod_cast hb
  have he := P.slack r
  simp only [hs, card_empty, Nat.cast_zero, add_zero] at he
  unfold binaryRowScore w
  rw [← sum_div, ← mul_div_assoc, ← add_div, le_div_iff₀ hp, one_mul, ← he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

/-- The full-cycle exhaustion criterion in both directions. -/
theorem Packing.value_eq_one_iff (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) :
    pathGameValue q D hn = 1 ↔
    (∀ r, P.unused r = ∅) ∧
    ∀ r c, D.adj (a c) r = true → D.adj r (a (P.p r c (q-1))) = true := by
  constructor
  · intro hv
    have hs := P.exhaustion hn hq hv
    exact ⟨hs,fun _ _ e => P.closes hq hf hs e⟩
  rintro ⟨hs,hclose⟩
  refine le_antisymm ((pathGameValue_le_one_iff hn).mpr (P.weightedCH hn)) ?_
  have hp := copy_pos hn P.onto
  let w := fun i => mass a i / (Fintype.card C : ℝ)
  have hw : PathProbability w := ⟨fun i => (div_pos (mass_pos i P.onto) hp).le, by
    unfold w
    rw [← sum_div, mass_sum, div_self hp.ne']⟩
  obtain ⟨r,hr⟩ := (binaryGame_attains q D hn).2 _ hw
  exact (P.closed_lower hn hq hs hclose r).trans hr

private lemma only_equalizer (hq : 2 ≤ q) {u w : Fin n → ℝ}
    (hu : ∀ i, binaryRowScore q D u i = 1) (hw : ∀ i, binaryRowScore q D w i = 1) :
    u = w := by
  funext v
  obtain ⟨p,hp,zero⟩ := marked_direction (binaryReverse D) hq v
  let L := binaryRowScore q (binaryReverse D) p
  have get (x : Fin n → ℝ) (hx : ∀ i, binaryRowScore q D x i = 1) :
      ∑ i, p i = L v * x v := by
    have e := binary_score_pairing D q p x
    change ∑ i, p i * binaryRowScore q D x i = ∑ i, L i * x i at e
    simp only [hx,mul_one] at e
    refine e.trans (sum_eq_single_of_mem v (mem_univ _) ?_)
    exact fun i _ ne => mul_eq_zero_of_left (zero i ne) _
  have hn : L v ≠ 0 := fun e => hp.ne (by rw [get u hu,e,zero_mul])
  exact mul_left_cancel₀ hn ((get u hu).symm.trans (get w hw))

private lemma bind (u w : Fin n → ℝ) (hu : ∀ i, 0 < u i) (su : ∑ i, u i = 1)
    (sw : ∑ i, w i = 1) (eu : ∀ i, binaryRowScore q (binaryReverse D) u i = 1)
    (hw : (∀ i, 1 ≤ binaryRowScore q D w i) ∨ (∀ i, binaryRowScore q D w i ≤ 1)) :
    ∀ i, binaryRowScore q D w i = 1 := by
  have e := binary_score_pairing D q u w
  change ∑ i, u i * binaryRowScore q D w i =
    ∑ j, binaryRowScore q (binaryReverse D) u j * w j at e
  simp only [eu,one_mul,sw] at e
  intro i
  rcases hw with h | h
  · have a : ∑ j, u j * (binaryRowScore q D w j - 1) = 0 := by
      rw [show (∑ j, u j * (binaryRowScore q D w j - 1)) =
        (∑ j, u j * binaryRowScore q D w j) - ∑ j, u j by
          simp only [mul_sub,mul_one,sum_sub_distrib],e,su,sub_self]
    have b := (sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hu j).le (sub_nonneg.mpr (h j))).mp a i (mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left (hu i).ne')
  · have a : ∑ j, u j * (1 - binaryRowScore q D w j) = 0 := by
      simp only [mul_sub,mul_one,sum_sub_distrib,e,su,sub_self]
    have b := (sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hu j).le (sub_nonneg.mpr (h j))).mp a i (mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left (hu i).ne')).symm

include P in
/-- At equality the copy law is the unique optimal law for each player. -/
theorem Packing.unique_strategies (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hv : pathGameValue q D hn = 1) :
    let u := fun i => mass a i / (Fintype.card C : ℝ)
    PathProbability u ∧ ∀ w, PathProbability w →
      ((∀ i, 1 ≤ binaryRowScore q D w i) ↔ w = u) ∧
      ((∀ i, binaryRowScore q (binaryReverse D) w i ≤ 1) ↔ w = u) := by
  let u := fun i => mass a i / (Fintype.card C : ℝ)
  have hp := copy_pos hn P.onto
  have hu (i) : 0 < u i := div_pos (mass_pos i P.onto) hp
  have su : ∑ i, u i = 1 := by unfold u; rw [← sum_div,mass_sum,div_self hp.ne']
  obtain ⟨hs,hc⟩ := (P.value_eq_one_iff hn hq hf).mp hv
  have eu (i) : binaryRowScore q (binaryReverse D) u i = 1 := by
    have a' := P.slack i
    simp only [hs,card_empty,Nat.cast_zero,add_zero] at a'
    unfold binaryRowScore u
    rw [← sum_div,← mul_div_assoc,← add_div,div_eq_iff hp.ne',one_mul]
    exact a'
  have eu' : ∀ i, binaryRowScore q D u i = 1 :=
    bind u u hu su su eu (.inl (P.closed_lower hn hq hs hc))
  refine ⟨⟨fun i => (hu i).le,su⟩,fun w hw => ⟨⟨fun h => ?_,?_⟩,⟨fun h => ?_,?_⟩⟩⟩
  · exact only_equalizer hq (bind u w hu su hw.2 eu (.inl h)) eu'
  · intro e
    rw [e]
    exact fun i => (eu' i).ge
  · exact only_equalizer hq (bind (D := binaryReverse D) u w hu su hw.2 eu' (.inr h)) eu
  · intro e
    rw [e]
    exact fun i => (eu i).le



section Substitution
variable {s : Fin m → ℕ} (G : OrientedDigraph m) (H : (i : Fin m) → OrientedDigraph (s i))

/-- Compress a walk, retaining its length exactly when it stays in a single fiber. -/
private lemma project_walk {k : ℕ} {i j : Fin m} {a : Fin (s i)} {b : Fin (s j)}
    (hw : (lexSubstDigraph G H).hasWalk k (lexLeaf (s := s) i a) (lexLeaf (s := s) j b)) :
    (∃ h : i = j, (H j).hasWalk k (h ▸ a) b) ∨
    (∃ t, 0 < t ∧ t ≤ k ∧ G.hasWalk t i j) := by
  induction k generalizing i a with
  | zero =>
    have he : (⟨i,a⟩ : Σ i, Fin (s i)) = ⟨j,b⟩ := (lexLeafEquiv s).injective hw
    cases he
    exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨z, hz, htail⟩ := hw
    obtain ⟨r,c,rfl⟩ := lexLeaf_surjective (s := s) z
    by_cases h : i = r
    · subst r
      rw [lexSubst_internal] at hz
      rcases ih htail with ⟨he, ht⟩ | ⟨t, ht, htk, hp⟩
      · subst j
        exact Or.inl ⟨rfl, c, hz, ht⟩
      · exact Or.inr ⟨t, ht, by omega, hp⟩
    · rw [lexSubst_external G H h] at hz
      rcases ih htail with ⟨he, _⟩ | ⟨t, _, htk, hp⟩
      · subst r
        exact Or.inr ⟨1, by omega, by omega, j, hz, rfl⟩
      · exact Or.inr ⟨t+1, by omega, by omega, r, hz, hp⟩

variable {F : Fin m → Type*} (b : ∀ i, F i → Fin (s i))

/-- A copy of a leaf is a copy in the corresponding child. -/
def leaves (c : Σ i, F i) : Fin (∑ i, s i) := lexLeaf (s := s) c.1 (b c.1 c.2)

variable {G H b}
  (B : Packing q G (Sigma.fst : (Σ i, F i) → Fin m))
  (L : ∀ i, Packing q (H i) (b i))

private def spliceAt (x : Σ i, Fin (s i)) (c : Σ i, F i) (k : ℕ) : Σ i, F i :=
  if h : c.1 = x.1 then ⟨x.1,(L x.1).p x.2 (h ▸ c.2) k⟩ else B.p x.1 c k

private def splice (r : Fin (∑ i, s i)) (c : Σ i, F i) (k : ℕ) : Σ i, F i :=
  spliceAt B L ((lexLeafEquiv s).symm r) c k

private lemma splice_in (i : Fin m) (x : Fin (s i)) (c : F i) (k : ℕ) :
    splice B L (lexLeaf (s := s) i x) ⟨i,c⟩ k = ⟨i, (L i).p x c k⟩ := by
  rw [splice, lexLeaf, Equiv.symm_apply_apply, spliceAt, dite_eq_left (show i = i from rfl)]

private lemma splice_out {i j : Fin m} (hne : j ≠ i) (x : Fin (s i)) (c : F j) (k : ℕ) :
    splice B L (lexLeaf (s := s) i x) ⟨j,c⟩ k = B.p i ⟨j,c⟩ k := by
  rw [splice, lexLeaf, Equiv.symm_apply_apply, spliceAt, dite_eq_right hne]

private lemma outside_edge {c d : Σ i, F i} (h : G.adj c.1 d.1 = true) :
    (lexSubstDigraph G H).adj (leaves b c) (leaves b d) = true := by
  have hn : c.1 ≠ d.1 := fun e => by rw [e, G.irrefl] at h; contradiction
  exact (lexSubst_external G H hn _ _).trans h

/-- Admissibility is preserved for the specified masses. The base copies
are exactly the disjoint union of the child copy sets. -/
def Packing.substitute (hf : ¬ G.hasDirectedCycleLe q) :
    Packing q (lexSubstDigraph G H) (leaves b) where
  onto := by
    intro r
    obtain ⟨i,x,rfl⟩ := lexLeaf_surjective (s := s) r
    obtain ⟨c,rfl⟩ := (L i).onto x
    exact ⟨⟨i,c⟩,rfl⟩
  p := splice B L
  first := by
    rintro r ⟨j,c⟩
    obtain ⟨i,x,rfl⟩ := lexLeaf_surjective (s := s) r
    by_cases e : j = i
    · subst j; rw [splice_in, (L i).first]
    · rw [splice_out B L e, B.first]
  step := by
    rintro r ⟨j,c⟩ hc k hk
    obtain ⟨i,x,rfl⟩ := lexLeaf_surjective (s := s) r
    by_cases e : j = i
    · subst j
      rw [splice_in B L i x c (k+1), splice_in B L i x c k]
      simp only [leaves, lexSubst_internal] at hc ⊢
      exact (L i).step x c hc k hk
    · simp only [leaves,lexSubst_external G H e] at hc
      rw [splice_out B L e, splice_out B L e]
      exact outside_edge (B.step i ⟨j,c⟩ hc k hk)
  shortest := by
    rintro r ⟨j,c⟩ hc k hk t ht
    obtain ⟨i,x,rfl⟩ := lexLeaf_surjective (s := s) r
    by_cases e : j = i
    · subst j
      rw [splice_in B L i x c k] at ht
      simp only [leaves, lexSubst_internal] at hc ht
      rcases project_walk G H ht with ⟨_,h⟩ | ⟨u,hu,hu',h⟩
      · exact (L i).shortest x c hc k hk t h
      · by_contra! hlt
        exact hf ⟨u,hu,by omega,i,h⟩
    · simp only [leaves,lexSubst_external G H e] at hc
      rw [splice_out B L e] at ht
      unfold leaves at ht
      rcases project_walk G H ht with ⟨he,_⟩ | ⟨u,_,hu,h⟩
      · exact (B.away (c := ⟨j,c⟩) hc hk he).elim
      · exact (B.shortest i ⟨j,c⟩ hc k hk _ h).trans hu
  inj := by
    rintro r ⟨j,c⟩ ⟨l,d⟩ hc hd k t hk ht e
    obtain ⟨i,x,rfl⟩ := lexLeaf_surjective (s := s) r
    by_cases hj : j = i
    · subst j
      rw [splice_in] at e
      by_cases hl : l = i
      · subst l
        rw [splice_in] at e
        simp only [leaves,lexSubst_internal] at hc hd
        obtain ⟨rfl,rfl⟩ := (L i).inj x c d hc hd k t hk ht (by simpa using e)
        exact ⟨rfl,rfl⟩
      · rw [splice_out B L hl] at e
        simp only [leaves,lexSubst_external G H hl] at hd
        exact (B.away (c := ⟨l,d⟩) hd ht (congrArg Sigma.fst e.symm)).elim
    · rw [splice_out B L hj] at e
      simp only [leaves,lexSubst_external G H hj] at hc
      by_cases hl : l = i
      · subst l
        rw [splice_in] at e
        exact (B.away (c := ⟨j,c⟩) hc hk (congrArg Sigma.fst e)).elim
      · rw [splice_out B L hl] at e
        simp only [leaves,lexSubst_external G H hl] at hd
        exact B.inj i _ _ hc hd k t hk ht e


/-- For unrelated initial multiplicities the common refinement records
one base copy and one copy from each child. -/
abbrev JointCopies {U : Type*} (g : U → Fin m) (F : Fin m → Type*) (i : Fin m) :=
  {u : U // g u = i} × (∀ j, F j)

variable {U : Type*} {g : U → Fin m} (A : Packing q G g)

private def jointBase (t : ∀ j, F j) :
    Packing q G (Sigma.fst : (Σ i, JointCopies g F i) → Fin m) where
  onto := by
    intro i
    obtain ⟨u,hu⟩ := A.onto i
    exact ⟨⟨i,⟨u,hu⟩,t⟩,rfl⟩
  p := fun r c k =>
    let u := A.p r c.2.1.val k
    ⟨g u, ⟨u,rfl⟩,c.2.2⟩
  first := by
    rintro r ⟨_,⟨u,rfl⟩,x⟩
    exact congrArg (fun v => (⟨g v, ⟨v,rfl⟩,x⟩ : Σ i, JointCopies g F i)) (A.first r u)
  step := by
    rintro r ⟨_,⟨u,rfl⟩,x⟩ he k hk
    exact A.step r u he k hk
  shortest := by
    rintro r ⟨_,⟨u,rfl⟩,x⟩ he k hk
    exact A.shortest r u he k hk
  inj := by
    rintro r ⟨_,⟨u,rfl⟩,x⟩ ⟨_,⟨v,rfl⟩,y⟩ hu hv k l hk hl e
    have h := congrArg (fun z : Σ i, JointCopies g F i => z.2.1.val) e
    have ht : x = y := congrArg (fun z : Σ i, JointCopies g F i => z.2.2) e
    obtain ⟨rfl,rfl⟩ := A.inj r u v hu hv k l hk hl h
    subst y
    exact ⟨rfl,rfl⟩

private def jointChild (t : ∀ j, F j) (i : Fin m) :
    Packing q (H i) (fun c : JointCopies g F i => b i (c.2 i)) where
  onto := by
    intro x
    obtain ⟨u,hu⟩ := A.onto i
    obtain ⟨c,rfl⟩ := (L i).onto x
    exact ⟨⟨⟨u,hu⟩,Function.update t i c⟩,by simp⟩
  p := fun r c k => (c.1,Function.update c.2 i ((L i).p r (c.2 i) k))
  first := by
    intro r c
    simp [(L i).first]
  step := by
    intro r c he k hk
    simp only [Function.update_self]
    exact (L i).step _ _ he k hk
  shortest := by
    intro r c he k hk
    simp only [Function.update_self]
    exact (L i).shortest _ _ he k hk
  inj := by
    rintro r ⟨u,x⟩ ⟨v,y⟩ hu hv k l hk hl e
    have he : u = v := congrArg Prod.fst e
    have ht := congrArg Prod.snd e
    change Function.update x i ((L i).p r (x i) k) =
      Function.update y i ((L i).p r (y i) l) at ht
    have hm := congrFun ht i
    rw [Function.update_self, Function.update_self] at hm
    obtain ⟨hi,hkl⟩ := (L i).inj r (x i) (y i) hu hv k l hk hl hm
    refine ⟨Prod.ext he (funext ?_),hkl⟩
    intro j
    by_cases hj : j = i
    · subst j; exact hi
    · have ht' := congrFun ht j
      rwa [Function.update_of_ne hj, Function.update_of_ne hj] at ht'

/-- Arbitrarily chosen base and child packings compose. At each base
vertex the child law is rescaled by the base multiplicity times the
product of all other child totals. -/
def Packing.compose (hs : ∀ i, 0 < s i) (hf : ¬ G.hasDirectedCycleLe q) :
    Packing q (lexSubstDigraph G H)
      (leaves (fun i (c : JointCopies g F i) => b i (c.2 i))) :=
  let t := fun i => Classical.choose ((L i).onto ⟨0,hs i⟩)
  Packing.substitute (jointBase A t) (jointChild L A t) hf

end Substitution
end
end ReverseChains

end DATG.Capstone

namespace DATG.Capstone.QuiverCH

/-! ### A direct representation embedding

We work over any infinite field. A family of diagrams indexed by pairs of
endomorphisms uses fixed finite powers of the input space at its vertices.
Vertices outside the injection are zero. Strictly increasing heights in
0,…,q ensure that every product of q+1 arrow maps vanishes. -/

noncomputable section

variable {K : Type} [Field K] {n q : ℕ} {D : OrientedDigraph n}

structure PowerDiagram (K : Type) [Field K] (q : ℕ) (D : OrientedDigraph n) where
  I : Type
  label : I → Fin n
  distinct : Function.Injective label
  copies : I → Type
  finite : ∀ i, Finite (copies i)
  height : I → ℕ
  bound : ∀ i, height i ≤ q
  arrow : ∀ {V : Type} [AddCommGroup V] [Module K V] (_ _ : Module.End K V) (i j : I),
    (copies i → V) →ₗ[K] (copies j → V)
  support : ∀ {V : Type} [AddCommGroup V] [Module K V] (X Y : Module.End K V) (i j : I),
    arrow X Y i j ≠ 0 → D.adj (label i) (label j) = true ∧ height i < height j

variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module K V] [Module K W] [Module K U]

/-- The map on morphisms acts on each copy separately. -/
def onCopies (J : Type) (f : V →ₗ[K] W) : (J → V) →ₗ[K] (J → W) where
  toFun v i := f (v i)
  map_add' a b := funext fun i => map_add f (a i) (b i)
  map_smul' t a := funext fun i => map_smul f t (a i)

/-- Exactness at every vertex, including zero-dimensional vertices. -/
theorem onCopies_exact (J : Type) {f : V →ₗ[K] W} {g : W →ₗ[K] U}
    (he : ∀ w, g w = 0 ↔ ∃ v, f v = w) (w : J → W) :
    onCopies J g w = 0 ↔ ∃ v, onCopies J f v = w := by
  constructor
  · intro h
    have hi (i : J) : ∃ v, f v = w i := (he _).mp (congrFun h i)
    choose v hv using hi
    exact ⟨v, funext hv⟩
  · rintro ⟨v,rfl⟩
    exact funext fun i => (he _).mpr ⟨v i,rfl⟩

def PairMap (X Y : Module.End K V) (X' Y' : Module.End K W) (f : V →ₗ[K] W) : Prop :=
  (∀ v, f (X v) = X' (f v)) ∧ (∀ v, f (Y v) = Y' (f v))

def PowerDiagram.Hom (S : PowerDiagram K q D) (X Y : Module.End K V)
    (X' Y' : Module.End K W) (F : ∀ i, (S.copies i → V) →ₗ[K] (S.copies i → W)) : Prop :=
  ∀ i j v, F j (S.arrow X Y i j v) = S.arrow X' Y' i j (F i v)

/-- The criterion ranges over arbitrary supports, dimensions and arrow maps.
The canonical maps preserve identities and composition definitionally.
Exactness is pointwise by `onCopies_exact`. -/
def PowerDiagram.FullyFaithful (S : PowerDiagram K q D) : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (X Y : Module.End K V) (X' Y' : Module.End K W),
    (∀ f, PairMap X Y X' Y' f → S.Hom X Y X' Y' (fun i => onCopies (S.copies i) f)) ∧
    ∀ F, S.Hom X Y X' Y' F →
      ∃! f, PairMap X Y X' Y' f ∧ ∀ i, F i = onCopies (S.copies i) f

/-- A sufficient witness of strict wildness, using a fully faithful exact
embedding of the two-generator representation problem. -/
def PowerWild (K : Type) [Field K] (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∃ S : PowerDiagram K q D, S.FullyFaithful

/-- A nonzero composite traverses at least one height level per arrow. -/
theorem PowerDiagram.truncated (S : PowerDiagram K q D) (X Y : Module.End K V)
    (p : ℕ → S.I) (v : ∀ i, S.copies (p i) → V)
    (h : ∀ i < q+1, v (i+1) = S.arrow X Y (p i) (p (i+1)) (v i)) :
    v (q+1) = 0 := by
  have bound (k) (hk : k ≤ q+1) (hv : v k ≠ 0) : k ≤ S.height (p k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hn : S.arrow X Y (p k) (p (k+1)) ≠ 0 := by
        intro e
        exact hv (by rw [h k hk,e,LinearMap.zero_apply])
      have hv' : v k ≠ 0 := fun e => hv (by rw [h k hk,e,map_zero])
      exact lt_of_le_of_lt (ih (by omega) hv') (S.support X Y _ _ hn).2
  by_contra hv
  exact (Nat.not_succ_le_self q) ((bound (q+1) le_rfl hv).trans (S.bound _))

namespace FiveBlocks

variable (s : Fin 5 → K)

def diagonal : (Fin 5 → V) →ₗ[K] (Fin 5 → V) where
  toFun v i := s i • v i
  map_add' v w := funext fun i => smul_add (s i) (v i) (w i)
  map_smul' t v := funext fun i => smul_comm (s i) t (v i)

def leaf (X Y : Module.End K V) : (Fin 2 → V) →ₗ[K] (Fin 5 → V) where
  toFun v := ![v 0, v 1, v 0 + v 1, v 0 + X (v 1), v 0 + Y (v 1)]
  map_add' v w := by
    funext i
    fin_cases i <;> simp <;> abel
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [smul_add]

private def component (F : (Fin 5 → V) →ₗ[K] (Fin 5 → W)) (i : Fin 5) : V →ₗ[K] W where
  toFun v := F (fun _ => v) i
  map_add' v w := congrFun (map_add F (fun _ => v) (fun _ => w)) i
  map_smul' t v := congrFun (map_smul F t (fun _ => v)) i

/-- Commuting with five distinct scalars eliminates all off-diagonal blocks. -/
theorem block_diagonal (hs : Function.Injective s)
    (F : (Fin 5 → V) →ₗ[K] (Fin 5 → W))
    (hc : ∀ v, F (diagonal s v) = diagonal s (F v)) (v : Fin 5 → V) (i : Fin 5) :
    F v i = F (fun _ => v i) i := by
  let u (j : Fin 5) := (s j - s i)⁻¹ • (v j - v i)
  have hu : diagonal s u - s i • u = v - fun _ => v i := by
    funext j
    change s j • u j - s i • u j = v j - v i
    by_cases he : j = i
    · simp [he]
    rw [← sub_smul]
    exact smul_inv_smul₀ (sub_ne_zero.mpr (hs.ne he)) _
  have e := congrArg (fun w => F w i) hu
  simp only [map_sub, map_smul, hc, Pi.sub_apply, Pi.smul_apply] at e
  exact sub_eq_zero.mp (e.symm.trans (sub_self _))

/-- Every morphism along the shortcut and the leaf uniquely recovers
a simultaneous intertwiner, with the same map in all seven blocks. -/
theorem recover (hs : Function.Injective s) (X Y : Module.End K V) (X' Y' : Module.End K W)
    (F : (Fin 5 → V) →ₗ[K] (Fin 5 → W)) (G : (Fin 2 → V) →ₗ[K] (Fin 2 → W))
    (hc : ∀ v, F (diagonal s v) = diagonal s (F v))
    (hl : ∀ v, F (leaf X Y v) = leaf X' Y' (G v)) :
    ∃! f, PairMap X Y X' Y' f ∧ F = onCopies (Fin 5) f ∧ G = onCopies (Fin 2) f := by
  let T := component F
  have eq (v : Fin 2 → V) (i : Fin 5) :
      T i (leaf X Y v i) = leaf X' Y' (G v) i :=
    (block_diagonal s hs F hc _ i).symm.trans (congrFun (hl v) i)
  have e₀ (v : Fin 2 → V) : T 0 (v 0) = G v 0 := eq v 0
  have e₁ (v : Fin 2 → V) : T 1 (v 1) = G v 1 := eq v 1
  have e₂ (a b : V) : T 2 (a+b) = T 0 a + T 1 b := by
    have h : T 2 (a+b) = G ![a,b] 0 + G ![a,b] 1 := eq ![a,b] 2
    rw [← e₀, ← e₁] at h
    exact h
  have e₃ (a b : V) : T 3 (a+X b) = T 0 a + X' (T 1 b) := by
    have h : T 3 (a+X b) = G ![a,b] 0 + X' (G ![a,b] 1) := eq ![a,b] 3
    rw [← e₀, ← e₁] at h
    exact h
  have e₄ (a b : V) : T 4 (a+Y b) = T 0 a + Y' (T 1 b) := by
    have h : T 4 (a+Y b) = G ![a,b] 0 + Y' (G ![a,b] 1) := eq ![a,b] 4
    rw [← e₀, ← e₁] at h
    exact h
  have h₂ (a) : T 2 a = T 0 a := by simpa using e₂ a 0
  have h₁ (a) : T 1 a = T 0 a := by simpa [h₂] using (e₂ 0 a).symm
  have h₃ (a) : T 3 a = T 0 a := by simpa using e₃ a 0
  have h₄ (a) : T 4 a = T 0 a := by simpa using e₄ a 0
  refine ⟨T 0, ⟨⟨fun a => ?_,fun a => ?_⟩,?_,?_⟩,?_⟩
  · simpa [h₃,h₁] using e₃ 0 a
  · simpa [h₄,h₁] using e₄ 0 a
  · apply LinearMap.ext
    intro v
    funext i
    refine (block_diagonal s hs F hc v i).trans ?_
    change T i (v i) = T 0 (v i)
    fin_cases i
    · rfl
    · exact h₁ _
    · exact h₂ _
    · exact h₃ _
    · exact h₄ _
  · apply LinearMap.ext
    intro v
    funext i
    fin_cases i
    · exact (e₀ v).symm
    · exact (e₁ v).symm.trans (h₁ _)
  · rintro f ⟨_,h,_⟩
    exact LinearMap.ext fun a => (congrFun (LinearMap.congr_fun h (fun _ => a)) 0).symm

variable {k : ℕ}

private abbrev shape : Option (Fin (k+1)) → Type
  | none => Fin 2
  | some _ => Fin 5

private def level : Option (Fin (k+1)) → ℕ
  | none => 0
  | some i => i.val

private def arrow (X Y : Module.End K V) (i j : Option (Fin (k+1))) :
    (shape i → V) →ₗ[K] (shape j → V) :=
  match i, j with
  | _, none => 0
  | none, some v => if v.val = 1 then leaf X Y else 0
  | some u, some v =>
    if u.val+1 = v.val then LinearMap.id
    else if u.val = 0 ∧ v.val = k then diagonal s else 0

private def label (p : ℕ → Fin n) (z : Fin n) : Option (Fin (k+1)) → Fin n
  | none => z
  | some i => p i.val

private lemma segment {p : ℕ → Fin n} (hp : ShortcutWalk D k p)
    (i t : ℕ) (hi : i+t ≤ k) : D.hasWalk t (p i) (p (i+t)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [show i + t.succ = i + 1 + t by omega]
    exact ⟨_,hp i (by omega),ih _ (by omega)⟩

private lemma distinct (hf : ¬ D.hasDirectedCycleLe q)
    {p : ℕ → Fin n} (hp : ArcBypass q D k p) {z : Fin n} (hz : ∀ i ≤ k, z ≠ p i) :
    Function.Injective (label (k := k) p z) := by
  have hk := hp.2.1
  have diff (i j : Fin (k+1)) (h : i.val < j.val) (e : p i.val = p j.val) : False := by
    have t := segment hp.2.2.1 i.val (j.val-i.val) (by omega)
    rw [Nat.add_sub_of_le h.le,← e] at t
    exact hf ⟨_,by omega,by omega,_,t⟩
  rintro (_|i) (_|j) e
  · rfl
  · exact (hz j.val (by omega) e).elim
  · exact (hz i.val (by omega) e.symm).elim
  · rcases lt_trichotomy i.val j.val with h | h | h
    · exact (diff i j h e).elim
    · exact congrArg some (Fin.ext h)
    · exact (diff j i h e.symm).elim

private def diagram (hf : ¬ D.hasDirectedCycleLe q) {p : ℕ → Fin n}
    (hp : ArcBypass q D k p) {z : Fin n} (hz : D.adj z (p 1) = true)
    (ho : ∀ i ≤ k, z ≠ p i) : PowerDiagram K q D where
  I := Option (Fin (k+1))
  label := label p z
  distinct := distinct hf hp ho
  copies := shape
  finite i := by cases i <;> simp only [shape] <;> infer_instance
  height := level
  bound := by
    rintro (_|i)
    · exact Nat.zero_le _
    · exact (Nat.le_of_lt_succ i.isLt).trans hp.2.1
  arrow X Y := arrow s X Y
  support := by
    intro V _ _ X Y i j hn
    have hk := hp.1
    cases j with
    | none => cases i <;> exact (hn rfl).elim
    | some j =>
      cases i with
      | none =>
        by_cases h : j.val = 1
        · simp only [label,level,h,hz,true_and]
          exact Nat.zero_lt_succ _
        · exact (hn (by rw [arrow,ite_eq_right h])).elim
      | some i =>
        change D.adj (p i.val) (p j.val) = true ∧ i.val < j.val
        by_cases h : i.val+1 = j.val
        · rw [← h]
          exact ⟨hp.2.2.1 _ (by omega),Nat.lt_succ_self _⟩
        by_cases e : i.val = 0 ∧ j.val = k
        · rw [e.1,e.2]
          exact ⟨hp.2.2.2,by omega⟩
        · exact (hn (by rw [arrow,ite_eq_right h,ite_eq_right e])).elim


private lemma lift (X Y : Module.End K V) (X' Y' : Module.End K W) (f : V →ₗ[K] W)
    (hf : PairMap X Y X' Y' f) (i j : Option (Fin (k+1))) (v : shape i → V) :
    onCopies (shape j) f (arrow s X Y i j v) =
      arrow s X' Y' i j (onCopies (shape i) f v) := by
  cases j with
  | none => cases i <;> exact map_zero _
  | some j =>
    cases i with
    | none =>
      by_cases h : j.val = 1
      · change onCopies (Fin 5) f ((if j.val = 1 then leaf X Y else 0) v) =
          (if j.val = 1 then leaf X' Y' else 0) (onCopies (Fin 2) f v)
        rw [ite_eq_left h,ite_eq_left h]
        funext a
        fin_cases a <;> simp [onCopies,leaf,hf.1,hf.2]
      · simp [arrow,h]
    | some i =>
      by_cases h : i.val+1 = j.val
      · simp only [arrow,ite_eq_left h,LinearMap.id_apply]
      by_cases e : i.val = 0 ∧ j.val = k
      · rw [arrow,arrow,ite_eq_right h,ite_eq_right h,ite_eq_left e,ite_eq_left e]
        exact funext fun a => map_smul f (s a) (v a)
      · rw [arrow,arrow,ite_eq_right h,ite_eq_right h,ite_eq_right e,ite_eq_right e]
        exact map_zero _

private lemma full (hs : Function.Injective s) (hk : 2 ≤ k)
    (X Y : Module.End K V) (X' Y' : Module.End K W)
    (F : ∀ i : Option (Fin (k+1)), (shape i → V) →ₗ[K] (shape i → W))
    (h : ∀ i j v, F j (arrow s X Y i j v) = arrow s X' Y' i j (F i v)) :
    ∃! f, PairMap X Y X' Y' f ∧ ∀ i, F i = onCopies (shape i) f := by
  let R (i : Fin (k+1)) : (Fin 5 → V) →ₗ[K] (Fin 5 → W) := F (some i)
  let G : (Fin 2 → V) →ₗ[K] (Fin 2 → W) := F none
  have step (i j : Fin (k+1)) (he : i.val + 1 = j.val) : R j = R i := by
    apply LinearMap.ext
    intro v
    have hv := h (some i) (some j) v
    rw [arrow,arrow,ite_eq_left he,ite_eq_left he] at hv
    exact hv
  have same (i : Fin (k+1)) : R i = R 0 := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (step ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl).trans (ih (by omega))
  have hc (v : Fin 5 → V) : R 0 (diagonal s v) = diagonal s (R 0 v) := by
    let j : Fin (k+1) := ⟨k,by omega⟩
    have hv := h (some 0) (some j) v
    have hne : (0 : Fin (k+1)).val + 1 ≠ j.val := by change 1 ≠ k; omega
    have heq : (0 : Fin (k+1)).val = 0 ∧ j.val = k := ⟨rfl,rfl⟩
    rw [arrow,arrow,ite_eq_right hne,ite_eq_right hne,ite_eq_left heq,ite_eq_left heq] at hv
    change R j (diagonal s v) = diagonal s (R 0 v) at hv
    rwa [same j] at hv
  have hl (v : Fin 2 → V) : R 0 (leaf X Y v) = leaf X' Y' (G v) := by
    let j : Fin (k+1) := ⟨1,by omega⟩
    have hv := h none (some j) v
    rw [arrow,arrow] at hv
    change R j (leaf X Y v) = leaf X' Y' (G v) at hv
    rwa [same j] at hv
  obtain ⟨f,⟨hf,hR,hG⟩,hu⟩ := recover s hs X Y X' Y' (R 0) G hc hl
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · rintro (_|i)
    · exact hG
    · exact (same i).trans hR
  · rintro g ⟨hg,he⟩
    exact hu g ⟨hg,he (some 0),he none⟩

/-- Five distinct scalars suffice over any ground field. -/
theorem external_embedding (hs : Function.Injective s) (hf : ¬ D.hasDirectedCycleLe q)
    (h : ExternalBypass q D) : PowerWild K q D := by
  obtain ⟨k,p,hp,z,hz,ho⟩ := h
  refine ⟨diagram s hf hp hz ho, ?_⟩
  intro V W _ _ _ _ X Y X' Y'
  exact ⟨fun f h => lift s X Y X' Y' f h, full s hs hp.1 X Y X' Y'⟩

end FiveBlocks

/-- Absence of a fully faithful exact power embedding suffices. This is
the nonwildness implication and needs no classification of covering trees. -/
theorem nonwild_weightedCH (K : Type) [Field K] [Infinite K]
    (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (h : ¬ PowerWild K q D) : WeightedBinaryCH q D := by
  apply no_external_bypass_weightedCH hn hq hf
  intro hb
  let s : Fin 5 → K := fun i => Infinite.natEmbedding K i.val
  have hs : Function.Injective s := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  exact h (FiveBlocks.external_embedding s hs hf hb)

end

end DATG.Capstone.QuiverCH
