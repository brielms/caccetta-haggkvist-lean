import LeanCH.BR.BRFiniteDual
import checkpoints.direct_capstone.DirectCH.CriticalCore

/-! # Weighted degree products and cuts at every cutoff

The initial segment of fractional matrix inequalities is equivalent to a
statement about two positive vertex weights and two weighted degrees.
On a critical graph the product inequality fails at every pair. On every
proper induced subgraph with at least two vertices it holds for some pair.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset

noncomputable section

variable {V : Type*} [Fintype V] {q : ℕ} {D : V → V → Prop} [DecidableRel D]

/-- A graph-only test with two independently chosen positive weights.
The witnesses need not be distinct or adjacent. -/
def DegreeProduct (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Prop :=
  ∀ w r : V → ℝ, (∀ i, 0 < w i) → (∀ i, 0 < r i) →
    ∃ i j : V,
      ((q : ℝ) * ∑ a ∈ outN D i, w a) * ((q : ℝ) * ∑ b ∈ inN D j, r b) ≤
      ((∑ a, r a) - r i) * ((∑ b, w b) - w j)

namespace DegreeProduct

/-- Total weight of ordered pairs of distinct vertices. -/
def pairMass (w : V → ℝ) : ℝ := (∑ i, w i) ^ 2 - ∑ i, w i ^ 2

lemma other_pos (hm : 2 ≤ Fintype.card V) (w : V → ℝ) (hw : ∀ i, 0 < w i) (i : V) :
    0 < (∑ a, w a) - w i := by
  classical
  rw [← sum_erase_eq_sub (mem_univ i)]
  exact sum_pos (fun a _ => hw a) (card_pos.mp (by
    rw [card_erase_of_mem (mem_univ i), card_univ]
    omega))

lemma pairMass_pos (hm : 2 ≤ Fintype.card V) (w : V → ℝ) (hw : ∀ i, 0 < w i) :
    0 < pairMass w := by
  have he : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  have h := sum_pos (fun i (_ : i ∈ univ) => mul_pos (hw i) (other_pos hm w hw i)) he
  simpa only [pairMass, mul_sub, sum_sub_distrib, ← sum_mul, sq] using h

private lemma scaled_form (A : V → V → ℝ) (q : ℕ) (w : V → ℝ) (c : ℝ) :
    mSubMatForm A q (fun i => c * w i) = c ^ 2 * mSubMatForm A q w := by
  have mv (i : V) : matVec A (fun j => c * w j) i = c * matVec A w i := by
    unfold matVec
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold mSubMatForm
  simp_rw [mv, mul_pow, ← mul_sum]
  ring

/-- Remove normalization before comparing the two weights. -/
theorem clipped_of_frac (hq : 0 < q) (hm : 2 ≤ Fintype.card V)
    (hc : MSubFracCopos q (Fintype.card V)) (hf : IsQFree D q)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ normUsqShiftPos (q : ℝ) D w t := by
  let W := ∑ i, w i
  have hW : 0 < W := sum_pos (fun i _ => hw i) (card_pos.mp (by rw [card_univ]; omega))
  obtain ⟨A, ha, he⟩ := normUsqShiftPos_eq_matBox_attained (q : ℝ)
    (by exact_mod_cast hq) D w (fun i => (hw i).le) t ht
  have h := mSubFracCopos_transport hc rfl D hf A ha (fun i => W⁻¹ * w i)
    (fun i => mul_nonneg (inv_pos.mpr hW).le (hw i).le)
    (by rw [← mul_sum]; exact inv_mul_cancel₀ hW.ne')
  rw [scaled_form] at h
  have hnn := nonneg_of_mul_nonneg_right h (sq_pos_of_pos (inv_pos.mpr hW))
  rw [← he]
  rw [← mSubMatFormR_eq_mSubMatForm] at hnn
  exact hnn.trans (mSubMatFormR_le_normUsqShiftMat hm _ _ _ _)

/-- At equal pair mass each direction has a separate witness. The outgoing
direction only needs the pair mass of the reference weight to be larger. -/
theorem outward (hq : 0 < q) (hm : 2 ≤ Fintype.card V)
    (hc : MSubFracCopos q (Fintype.card V)) (hf : IsQFree D q)
    (w r : V → ℝ) (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 < r i)
    (hp : pairMass w ≤ pairMass r) :
    ∃ i, (q : ℝ) * ∑ a ∈ outN D i, w a ≤ (∑ a, r a) - r i := by
  by_contra! bad
  have he : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  have h := clipped_of_frac hq hm hc hf w hw (∑ a, r a)
    (sum_nonneg fun a _ => (hr a).le)
  have lt : (∑ i, (max ((∑ a, r a) - (q : ℝ) * ∑ a ∈ outN D i, w a) 0) ^ 2) <
      ∑ i, r i ^ 2 := by
    apply sum_lt_sum_of_nonempty he
    intro i _
    have hlt := max_lt (sub_lt_comm.mp (bad i)) (hr i)
    have hnn := le_max_right ((∑ a, r a) - (q : ℝ) * ∑ a ∈ outN D i, w a) 0
    nlinarith
  unfold normUsqShiftPos at h
  unfold pairMass at hp
  linarith

/-- Rescale r to have the same pair mass as w and cancel that scale
after multiplying the two independently obtained degree bounds. -/
theorem of_frac (hq : 0 < q) (hm : 2 ≤ Fintype.card V)
    (hc : MSubFracCopos q (Fintype.card V)) (hf : IsQFree D q) :
    DegreeProduct D q := by
  intro w r hw hr
  let c := Real.sqrt (pairMass w / pairMass r)
  have hw' := pairMass_pos hm w hw
  have hr' := pairMass_pos hm r hr
  have hc' : 0 < c := Real.sqrt_pos.mpr (div_pos hw' hr')
  let z := fun i => c * r i
  have hz (i : V) : 0 < z i := mul_pos hc' (hr i)
  have eq : pairMass z = pairMass w := by
    calc
      pairMass z = c ^ 2 * pairMass r := by
        simp only [pairMass, z, ← mul_sum, mul_pow, mul_sub]
      _ = pairMass w := by
        rw [show c ^ 2 = pairMass w / pairMass r from Real.sq_sqrt (div_pos hw' hr').le,
          div_mul_cancel₀ _ hr'.ne']
  obtain ⟨i, hi⟩ := outward hq hm hc hf w z hw hz eq.ge
  obtain ⟨j, hj⟩ := outward hq hm hc (isQFree_revAdj hf) z w hz hw eq.le
  change (q : ℝ) * (∑ b ∈ inN D j, z b) ≤ _ at hj
  have left := mul_le_mul hi hj
    (mul_nonneg (Nat.cast_nonneg q) (sum_nonneg fun b _ => (hz b).le))
    (other_pos hm z hz i).le
  simp only [z, ← mul_sum] at left
  refine ⟨i, j, le_of_mul_le_mul_left ?_ hc'⟩
  linarith only [left]

end DegreeProduct

namespace PurePSDCriticalCore

variable {m : ℕ}

/-- The two critical weights have equal pair mass. -/
theorem pairMass_eq (P : PurePSDCriticalCore q m) :
    DegreeProduct.pairMass P.w = DegreeProduct.pairMass P.r := by
  let _ := P.decAdj
  have hr (i : Fin m) : P.t - P.q₀ * ∑ j ∈ outN P.adj i, P.w j = P.r i := by
    rw [P.hr_def, matVec_adjMat_eq_outN]
  have h := P.hzero
  unfold normUsqShiftR at h
  simp_rw [hr] at h
  unfold DegreeProduct.pairMass
  rw [P.hr_sum]
  linarith

theorem out_balance (P : PurePSDCriticalCore q m) (i : Fin m) :
    let _ := P.decAdj
    P.q₀ * ∑ j ∈ outN P.adj i, P.w j = (∑ j, P.r j) - P.r i := by
  let _ := P.decAdj
  dsimp only
  rw [P.hr_sum, P.hr_def i, matVec_adjMat_eq_outN]
  ring

theorem in_balance (P : PurePSDCriticalCore q m) (j : Fin m) :
    let _ := P.decAdj
    P.q₀ * ∑ i ∈ inN P.adj j, P.r i = (∑ i, P.w i) - P.w j := by
  let _ := P.decAdj
  dsimp only
  have h := P.hKKT j
  rw [P.hw_sum, sum_inN_eq]
  simp only [adjMat, ite_mul, one_mul, zero_mul] at h
  linarith

/-- At the critical weights every forward degree and every reverse degree
strictly exceed their reference bounds at q. -/
theorem strict_degrees (P : PurePSDCriticalCore q m) (i j : Fin m) :
    let _ := P.decAdj
    (∑ a, P.r a) - P.r i < (q : ℝ) * ∑ a ∈ outN P.adj i, P.w a ∧
    (∑ b, P.w b) - P.w j < (q : ℝ) * ∑ b ∈ inN P.adj j, P.r b := by
  let _ := P.decAdj
  dsimp only
  have hm : 2 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]; have := P.hm; have := P.hq; omega
  have out := P.out_balance i
  have ins := P.in_balance j
  dsimp only at out ins
  have hq0 : 0 < P.q₀ := by linarith [P.hq₀_ge]
  constructor
  · have h : 0 < P.q₀ * ∑ a ∈ outN P.adj i, P.w a := by
      rw [out]; exact DegreeProduct.other_pos hm P.r P.hr_pos i
    rw [← out]
    exact mul_lt_mul_of_pos_right P.hq₀_lt (pos_of_mul_pos_right h hq0.le)
  · have h : 0 < P.q₀ * ∑ b ∈ inN P.adj j, P.r b := by
      rw [ins]; exact DegreeProduct.other_pos hm P.w P.hw_pos j
    rw [← ins]
    exact mul_lt_mul_of_pos_right P.hq₀_lt (pos_of_mul_pos_right h hq0.le)

/-- There is no pair of witnesses on the full critical graph. -/
theorem not_degreeProduct (P : PurePSDCriticalCore q m) :
    let _ := P.decAdj
    ¬ DegreeProduct P.adj q := by
  let _ := P.decAdj
  dsimp only
  intro h
  obtain ⟨i, j, hij⟩ := h P.w P.r P.hw_pos P.hr_pos
  have hm : 2 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]; have := P.hm; have := P.hq; omega
  obtain ⟨hi, hj⟩ := P.strict_degrees i j
  exact hij.not_gt (mul_lt_mul hi hj.le (DegreeProduct.other_pos hm P.w P.hw_pos j)
    ((DegreeProduct.other_pos hm P.r P.hr_pos i).trans hi).le)

end PurePSDCriticalCore

/-- For each cutoff, on every initial segment of orders, the product test
and fractional copositivity are equivalent. The backwards direction takes
a first failure and uses the critical weights on its exact adjacency. -/
theorem frac_iff_degreeProduct {M : ℕ} (hq : 3 ≤ q) :
    (∀ k, 2 ≤ k → k ≤ M → MSubFracCopos q k) ↔
    ∀ k, 2 ≤ k → k ≤ M → ∀ D : Fin k → Fin k → Prop, ∀ [DecidableRel D],
      IsQFree D q → DegreeProduct D q := by
  constructor
  · intro h k hk hkM E _ he
    exact DegreeProduct.of_frac (by omega) (by simpa using hk) (by simpa using h k hk hkM) he
  intro h k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hkM
    by_cases hsmall : k ≤ q
    · exact mSubFracCopos_base_le_q hk hsmall
    have prev : ∀ l, 2 ≤ l → l < k → MSubFracCopos q l :=
      fun l hl hlk => ih l hlk hl (by omega)
    intro E _ he A ha x hx
    by_contra! hneg
    obtain ⟨P, _⟩ := exists_purePSDCriticalCore_of_fail hq (by omega : q < k) prev E he
      ⟨A, ha, x, hx, hneg⟩
    let _ := P.decAdj
    exact P.not_degreeProduct (h k hk hkM P.adj P.hfree)

/-- A sufficient all-cutoff target stated solely in terms of positive
vertex weights and weighted degrees on q-free graphs. -/
theorem literal_CH_of_degreeProduct
    (h : ∀ q m, 3 ≤ q → q < m → ∀ D : Fin m → Fin m → Prop, ∀ [DecidableRel D],
      IsQFree D q → DegreeProduct D q) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_no_purePSDCriticalObstruction
  rintro q m ⟨P⟩
  let _ := P.decAdj
  exact P.toPurePSDCriticalCore.not_degreeProduct (h q m P.hq P.hm P.adj P.hfree)

namespace PurePSDCriticalCore

variable {m : ℕ}

/-- The same product test holds for arbitrary positive weights on every
proper child. Only the smaller-order hypothesis and freeness enter here. -/
theorem child_product (P : PurePSDCriticalCore q m) (S : Finset (Fin m))
    (hs : 2 ≤ S.card) (hlt : S.card < m) (w r : Fin m → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (hr : ∀ j ∈ S, 0 < r j) :
    let _ := P.decAdj
    ∃ i ∈ S, ∃ j ∈ S,
      ((q : ℝ) * ∑ a ∈ outN P.adj i ∩ S, w a) * ((q : ℝ) * ∑ b ∈ inN P.adj j ∩ S, r b) ≤
      ((∑ a ∈ S, r a) - r i) * ((∑ b ∈ S, w b) - w j) := by
  let _ := P.decAdj
  dsimp only
  let E := fun a b : S => P.adj a.1 b.1
  let _ : DecidableRel E := fun a b => P.decAdj a.1 b.1
  have hc : Fintype.card S = S.card := Fintype.card_coe S
  have ht := DegreeProduct.of_frac (by have := P.hq; omega : 0 < q)
    (by rw [hc]; exact hs) (by rw [hc]; exact P.hIH_frac _ hs hlt)
    (show IsQFree E q from isQFree_subtype P.hfree (fun x => x ∈ S))
  obtain ⟨i, j, h⟩ := ht (fun a => w a.1) (fun b => r b.1)
    (fun a => hw a.1 a.2) (fun b => hr b.1 b.2)
  have out : ∑ a ∈ outN E i, w a.1 = ∑ a ∈ outN P.adj i.1 ∩ S, w a :=
    sum_bij (fun a _ => a.1)
      (fun a ha => mem_inter.mpr ⟨mem_outN.mpr ((mem_outN (adj := E)).mp ha), a.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, (mem_inter.mp ha).2⟩, mem_outN.mpr ((mem_outN (adj := P.adj)).mp (mem_inter.mp ha).1), rfl⟩)
      (fun _ _ => rfl)
  have ins : ∑ b ∈ inN E j, r b.1 = ∑ b ∈ inN P.adj j.1 ∩ S, r b :=
    sum_bij (fun b _ => b.1)
      (fun b hb => mem_inter.mpr ⟨mem_inN.mpr ((mem_inN (adj := E)).mp hb), b.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, (mem_inter.mp hb).2⟩, mem_inN.mpr ((mem_inN (adj := P.adj)).mp (mem_inter.mp hb).1), rfl⟩)
      (fun _ _ => rfl)
  rw [out, ins, sum_coe_sort S r, sum_coe_sort S w] at h
  exact ⟨i.1, i.2, j.1, j.2, h⟩

private lemma split_sum (S A : Finset (Fin m)) (w : Fin m → ℝ) :
    (∑ i ∈ A ∩ S, w i) + ∑ i ∈ A \ S, w i = ∑ i ∈ A, w i := by
  rw [← sum_union (disjoint_left.mpr (fun i hi hi' => (mem_sdiff.mp hi').2 (mem_inter.mp hi).2))]
  congr 1
  ext
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

private lemma exit_gap {x y a b c Q L : ℝ} (hL : 0 < L) (hLQ : L < Q)
    (ha : 0 < a) (hxy : x + y = c) (hb : L * c = a + b) (hs : Q * x ≤ a) :
    b < L * y ∧ b + (Q - L) * c ≤ Q * y := by
  have h : L * x < a := by
    rcases le_or_gt x 0 with hx | hx
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hL.le hx) ha
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hLQ hx) hs
  subst c
  constructor <;> linarith

/-- A single vertex pays for the exterior in at least one direction.
There is strict excess at the critical parameter and a quantitative
margin at the integer cutoff. The critical weights are not renormalized. -/
theorem strict_cut (P : PurePSDCriticalCore q m) (S : Finset (Fin m))
    (hs : 2 ≤ S.card) (hlt : S.card < m) :
    let _ := P.decAdj
    (∃ i ∈ S, (∑ a ∈ Sᶜ, P.r a) < P.q₀ * ∑ a ∈ outN P.adj i \ S, P.w a ∧
      (∑ a ∈ Sᶜ, P.r a) + ((q : ℝ) - P.q₀) * (∑ a ∈ outN P.adj i, P.w a) ≤
        (q : ℝ) * ∑ a ∈ outN P.adj i \ S, P.w a) ∨
    (∃ j ∈ S, (∑ b ∈ Sᶜ, P.w b) < P.q₀ * ∑ b ∈ inN P.adj j \ S, P.r b ∧
      (∑ b ∈ Sᶜ, P.w b) + ((q : ℝ) - P.q₀) * (∑ b ∈ inN P.adj j, P.r b) ≤
        (q : ℝ) * ∑ b ∈ inN P.adj j \ S, P.r b) := by
  let _ := P.decAdj
  dsimp only
  obtain ⟨i, hi, j, hj, h⟩ := P.child_product S hs hlt P.w P.r
    (fun a _ => P.hw_pos a) (fun b _ => P.hr_pos b)
  have pos (w : Fin m → ℝ) (hw : ∀ a, 0 < w a) (a : Fin m) (ha : a ∈ S) :
      0 < (∑ b ∈ S, w b) - w a := by
    rw [← sum_erase_eq_sub ha]
    exact sum_pos (fun b _ => hw b) (card_pos.mp (by rw [card_erase_of_mem ha]; omega))
  have hq0 : 0 < P.q₀ := by linarith [P.hq₀_ge]
  by_cases ho : (q : ℝ) * (∑ a ∈ outN P.adj i ∩ S, P.w a) ≤ (∑ a ∈ S, P.r a) - P.r i
  · left
    refine ⟨i, hi, exit_gap hq0 P.hq₀_lt (pos P.r P.hr_pos i hi)
      (split_sum S (outN P.adj i) P.w) ?_ ho⟩
    have out := P.out_balance i
    dsimp only at out
    linarith only [out, S.sum_add_sum_compl P.r]
  · right
    have hin : (q : ℝ) * (∑ b ∈ inN P.adj j ∩ S, P.r b) ≤ (∑ b ∈ S, P.w b) - P.w j := by
      by_contra! hbad
      exact h.not_gt (mul_lt_mul (lt_of_not_ge ho) hbad.le (pos P.w P.hw_pos j hj)
        ((pos P.r P.hr_pos i hi).trans (lt_of_not_ge ho)).le)
    refine ⟨j, hj, exit_gap hq0 P.hq₀_lt (pos P.w P.hw_pos j hj)
      (split_sum S (inN P.adj j) P.r) ?_ hin⟩
    have ins := P.in_balance j
    dsimp only at ins
    linarith only [ins, S.sum_add_sum_compl P.w]

end PurePSDCriticalCore

namespace DegreeProduct

/-- Failure of the product test is a system of strict linear inequalities
in the two weights. A common scale for r lies strictly between the largest
lower bound from the incoming rows and the smallest outgoing upper bound. -/
theorem fail_iff_linear (hm : 2 ≤ Fintype.card V) :
    ¬ DegreeProduct D q ↔
    ∃ w r : V → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < r i) ∧
      (∀ i, (∑ a, r a) < r i + (q : ℝ) * ∑ a ∈ outN D i, w a) ∧
      (∀ j, (∑ b, w b) < w j + (q : ℝ) * ∑ b ∈ inN D j, r b) := by
  constructor
  · intro h
    unfold DegreeProduct at h
    push Not at h
    obtain ⟨w, r, hw, hr, bad⟩ := h
    let A := fun i => (q : ℝ) * ∑ a ∈ outN D i, w a
    let B := fun j => (q : ℝ) * ∑ b ∈ inN D j, r b
    let X := fun i => (∑ a, r a) - r i
    let Y := fun j => (∑ b, w b) - w j
    have hx (i : V) : 0 < X i := other_pos hm r hr i
    have hy (j : V) : 0 < Y j := other_pos hm w hw j
    have hb (j : V) : 0 < B j :=
      pos_of_mul_pos_right ((mul_pos (hx j) (hy j)).trans (bad j j))
        (mul_nonneg (Nat.cast_nonneg q) (sum_nonneg fun a _ => (hw a).le))
    have he : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
    obtain ⟨i, _, hi⟩ := exists_min_image univ (fun a => A a / X a) he
    obtain ⟨j, _, hj⟩ := exists_max_image univ (fun b => Y b / B b) he
    have hgap : Y j / B j < A i / X i := by
      rw [div_lt_div_iff₀ (hb j) (hx i)]
      rw [mul_comm (Y j)]
      exact bad i j
    obtain ⟨c, hl, hu⟩ := exists_between hgap
    have hc := (div_pos (hy j) (hb j)).trans hl
    refine ⟨w, fun b => c * r b, hw, fun b => mul_pos hc (hr b), ?_, ?_⟩
    · intro a
      have hlt : c * X a < A a := (lt_div_iff₀ (hx a)).mp (hu.trans_le (hi a (mem_univ _)))
      rw [← mul_sum]
      unfold X A at hlt
      linarith only [hlt]
    · intro b
      have hlt : Y b < c * B b := (div_lt_iff₀ (hb b)).mp ((hj b (mem_univ _)).trans_lt hl)
      rw [← mul_sum]
      unfold Y B at hlt
      linarith only [hlt]
  · rintro ⟨w, r, hw, hr, ho, hi⟩ h
    obtain ⟨i, j, hij⟩ := h w r hw hr
    have h₁ := sub_lt_iff_lt_add'.mpr (ho i)
    have h₂ := sub_lt_iff_lt_add'.mpr (hi j)
    exact hij.not_gt (mul_lt_mul h₁ h₂.le (other_pos hm w hw j) ((other_pos hm r hr i).trans h₁).le)

/-- Rounding both vectors upward preserves an overload with margin
greater than the size of the support. -/
lemma ceil_preserves (s : ℝ) (hs : 0 < s) (w r : V → ℝ)
    (hr : ∀ i, 0 < r i) (i : V) (N : Finset V)
    (h : (Fintype.card V : ℝ) < s * (r i + (q : ℝ) * (∑ a ∈ N, w a) - ∑ a, r a)) :
    (∑ a, ⌈s * r a⌉₊) < ⌈s * r i⌉₊ + q * (∑ a ∈ N, ⌈s * w a⌉₊) := by
  have top : (∑ a, (⌈s * r a⌉₊ : ℝ)) ≤ s * (∑ a, r a) + Fintype.card V := by
    calc
      _ ≤ ∑ a, (s * r a + 1) := sum_le_sum fun a _ =>
        (Nat.ceil_lt_add_one (mul_pos hs (hr a)).le).le
      _ = _ := by simp [sum_add_distrib, mul_sum]
  have bot : s * (∑ a ∈ N, w a) ≤ ∑ a ∈ N, (⌈s * w a⌉₊ : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun a _ => Nat.le_ceil _
  have hlt : (∑ a, (⌈s * r a⌉₊ : ℝ)) <
      (⌈s * r i⌉₊ : ℝ) + (q : ℝ) * (∑ a ∈ N, (⌈s * w a⌉₊ : ℝ)) := by
    linarith only [top, h, Nat.le_ceil (s * r i), mul_le_mul_of_nonneg_left bot (Nat.cast_nonneg q)]
  exact_mod_cast hlt

/-- The strict linear obstruction has positive integer witnesses whenever
it has real ones. Use the same scale for both weights, with room for the
entire rounding error on either side of each strict inequality. -/
theorem fail_iff_integer (hm : 2 ≤ Fintype.card V) :
    ¬ DegreeProduct D q ↔
    ∃ w r : V → ℕ, (∀ i, 0 < w i) ∧ (∀ i, 0 < r i) ∧
      (∀ i, (∑ a, r a) < r i + q * ∑ a ∈ outN D i, w a) ∧
      (∀ j, (∑ b, w b) < w j + q * ∑ b ∈ inN D j, r b) := by
  rw [fail_iff_linear hm]
  constructor
  · rintro ⟨w, r, hw, hr, ho, hi⟩
    let f := fun i => r i + (q : ℝ) * (∑ a ∈ outN D i, w a) - ∑ a, r a
    let g := fun j => w j + (q : ℝ) * (∑ b ∈ inN D j, r b) - ∑ b, w b
    have he : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
    obtain ⟨v, _, hv⟩ := exists_min_image univ (fun i => min (f i) (g i)) he
    let d := min (f v) (g v)
    have hd : 0 < d := lt_min (sub_pos.mpr (ho v)) (sub_pos.mpr (hi v))
    let s := ((Fintype.card V : ℝ) + 1) / d
    have hs : 0 < s := div_pos (by positivity) hd
    have big : (Fintype.card V : ℝ) < s * d := by
      unfold s
      rw [div_mul_cancel₀ _ hd.ne']
      linarith
    have rounded (u : V → ℝ) (hu : ∀ i, 0 < u i) (a : V) : 0 < ⌈s * u a⌉₊ := by
      have lt : 0 < (⌈s * u a⌉₊ : ℝ) := (mul_pos hs (hu a)).trans_le (Nat.le_ceil _)
      exact_mod_cast lt
    refine ⟨fun i => ⌈s * w i⌉₊, fun j => ⌈s * r j⌉₊, rounded w hw, rounded r hr, ?_, ?_⟩
    · intro i
      have hl : d ≤ f i := (hv i (mem_univ i)).trans (min_le_left _ _)
      exact ceil_preserves s hs w r hr i _ (big.trans_le (mul_le_mul_of_nonneg_left hl hs.le))
    · intro j
      have hl : d ≤ g j := (hv j (mem_univ j)).trans (min_le_right _ _)
      exact ceil_preserves s hs r w hw j _ (big.trans_le (mul_le_mul_of_nonneg_left hl hs.le))
  · rintro ⟨w, r, hw, hr, ho, hi⟩
    refine ⟨fun i => (w i : ℝ), fun i => (r i : ℝ), ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only; exact_mod_cast hw i
    · intro i; dsimp only; exact_mod_cast hr i
    · intro i; dsimp only; exact_mod_cast ho i
    · intro j; dsimp only; exact_mod_cast hi j

end DegreeProduct

/-- An integer-only sufficient condition for the original conjecture.
Neither the weights nor their sums are required to agree. -/
theorem literal_CH_of_integer_pair
    (h : ∀ q m : ℕ, 3 ≤ q → q < m → ∀ D : Fin m → Fin m → Prop, ∀ [DecidableRel D],
      IsQFree D q → ∀ w r : Fin m → ℕ, (∀ i, 0 < w i) → (∀ i, 0 < r i) →
        (∃ i, r i + q * (∑ a ∈ outN D i, w a) ≤ ∑ a, r a) ∨
        (∃ j, w j + q * (∑ b ∈ inN D j, r b) ≤ ∑ b, w b)) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_degreeProduct
  intro q m hq hm D _ hf
  by_contra bad
  obtain ⟨w, r, hw, hr, ho, hi⟩ := (DegreeProduct.fail_iff_integer
    (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin m))).mp bad
  rcases h q m hq hm D hf w r hw hr with ⟨i, he⟩ | ⟨j, he⟩
  · exact (ho i).not_ge he
  · exact (hi j).not_ge he

namespace DegreeProduct

open BR.FiniteDual

private lemma positive_bad [Nonempty V] (M : V → V → ℝ) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, row M w i < 0) :
    ∃ z : V → ℝ, (∀ i, 0 < z i) ∧ ∀ i, row M z i < 0 := by
  let f := fun i => (|∑ j, M i j| + 1) / (-row M w i)
  obtain ⟨a, _, ha⟩ := exists_max_image univ f univ_nonempty
  have hc : 0 < f a := div_pos (by positivity) (neg_pos.mpr (h a))
  refine ⟨fun i => f a * w i + 1, fun i => by
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hw i)) zero_lt_one, fun i => ?_⟩
  have hl : |∑ j, M i j| + 1 ≤ f a * (-row M w i) :=
    (div_le_iff₀ (neg_pos.mpr (h i))).mp (ha i (mem_univ i))
  have he : row M (fun j => f a * w j + 1) i = f a * row M w i + ∑ j, M i j := by
    unfold row
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  linarith only [hl, le_abs_self (∑ j, M i j)]

variable [DecidableEq V]

/-- Symmetric matrix for the two sets of neighborhood constraints. -/
def gap (D : V → V → Prop) [DecidableRel D] (q : ℕ) :
    V ⊕ V → V ⊕ V → ℝ
  | .inl i, .inl j => 1 - if i = j then 1 else 0
  | .inl i, .inr j => -((q : ℝ) * adjMat D i j)
  | .inr i, .inl j => -((q : ℝ) * adjMat D j i)
  | .inr i, .inr j => 1 - if i = j then 1 else 0

lemma gap_left (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (z : V ⊕ V → ℝ) (i : V) :
    row (gap D q) z (.inl i) = (∑ j, z (.inl j)) - z (.inl i) -
      (q : ℝ) * ∑ j ∈ outN D i, z (.inr j) := by
  rw [row, Fintype.sum_sum_type, sum_outN_eq]
  simp [gap, adjMat, add_mul, sum_add_distrib, neg_mul, sum_neg_distrib,
    mul_sum, sub_eq_add_neg, ite_mul, mul_ite]

lemma gap_right (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (z : V ⊕ V → ℝ) (j : V) :
    row (gap D q) z (.inr j) = (∑ i, z (.inr i)) - z (.inr j) -
      (q : ℝ) * ∑ i ∈ inN D j, z (.inl i) := by
  rw [row, Fintype.sum_sum_type, sum_inN_eq, add_comm]
  simp [gap, adjMat, add_mul, sum_add_distrib, neg_mul, sum_neg_distrib,
    mul_sum, sub_eq_add_neg, ite_mul, mul_ite]

lemma gap_transpose (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (z : V ⊕ V → ℝ) (i : V ⊕ V) : col (gap D q) z i = row (gap D q) z i := by
  apply sum_congr rfl
  intro j _
  rw [mul_comm]
  cases i <;> cases j <;> simp [gap, eq_comm]

/-- A nonnegative pair of positive combined mass suffices. Each bound
uses its own total. The two totals may be different. -/
theorem of_certificate (hm : 2 ≤ Fintype.card V)
    (p v : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i)
    (hne : 0 < (∑ i, p i) + ∑ i, v i)
    (ho : ∀ i, p i + (q : ℝ) * (∑ j ∈ outN D i, v j) ≤ ∑ j, p j)
    (hi : ∀ j, v j + (q : ℝ) * (∑ i ∈ inN D j, p i) ≤ ∑ i, v i) :
    DegreeProduct D q := by
  by_contra bad
  obtain ⟨w, r, hwpos, hrpos, hw, hr⟩ := (fail_iff_linear hm).mp bad
  let x : V ⊕ V → ℝ := Sum.elim r w
  let z : V ⊕ V → ℝ := Sum.elim p v
  have hneg (i : V ⊕ V) : row (gap D q) x i < 0 := by
    cases i with
    | inl i => rw [gap_left]; simpa [x, sub_lt_iff_lt_add, add_comm] using hw i
    | inr j => rw [gap_right]; simpa [x, sub_lt_iff_lt_add, add_comm] using hr j
  have hpos (i : V ⊕ V) : 0 ≤ col (gap D q) z i := by
    rw [gap_transpose]
    cases i with
    | inl i => rw [gap_left]; simpa [z, sub_nonneg, le_sub_iff_add_le, add_comm] using ho i
    | inr j => rw [gap_right]; simpa [z, sub_nonneg, le_sub_iff_add_le, add_comm] using hi j
  have hz (i : V ⊕ V) : 0 ≤ z i := by cases i <;> [apply hp; apply hv]
  have hs : 0 < ∑ i, z i := by rw [Fintype.sum_sum_type]; exact hne
  obtain ⟨a, ha, ha'⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  have hn : payoff (gap D q) x z < 0 := by
    refine sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hz i) (hneg i).le)
      ⟨a, ha, mul_neg_of_pos_of_neg ((hz a).lt_of_ne ha'.symm) (hneg a)⟩
  rw [payoff_transpose] at hn
  exact hn.not_ge (sum_nonneg fun i _ => mul_nonneg (by
    cases i <;> [exact (hrpos _).le; exact (hwpos _).le]) (hpos i))

/-- Exact finite minimax converse. The block matrix is symmetric, so
the columns of the dual are the very same neighborhood constraints. -/
theorem iff_certificate (hm : 2 ≤ Fintype.card V) :
    DegreeProduct D q ↔
    ∃ p v : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ v i) ∧
      0 < (∑ i, p i) + ∑ i, v i ∧
      (∀ i, p i + (q : ℝ) * (∑ j ∈ outN D i, v j) ≤ ∑ j, p j) ∧
      (∀ j, v j + (q : ℝ) * (∑ i ∈ inN D j, p i) ≤ ∑ i, v i) := by
  constructor
  · intro good
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hn : ¬ ∃ z ∈ BR.FiniteDual.simplex, ∀ i, row (gap D q) z i < 0 := by
      rintro ⟨z, hz, hbad⟩
      obtain ⟨x, hx, hb⟩ := positive_bad _ z hz.1 hbad
      apply (fail_iff_linear hm).mpr _ good
      refine ⟨fun j => x (.inr j), fun i => x (.inl i), fun j => hx _, fun i => hx _, ?_, ?_⟩
      · intro i
        have h := hb (.inl i)
        rw [gap_left] at h
        linarith
      · intro j
        have h := hb (.inr j)
        rw [gap_right] at h
        linarith
    obtain ⟨z, hz, h⟩ := fair_of_no_bad (gap D q) hn
    refine ⟨fun i => z (.inl i), fun j => z (.inr j), fun i => hz.1 _, fun j => hz.1 _, ?_, ?_, ?_⟩
    · have hsum := hz.2
      rw [Fintype.sum_sum_type] at hsum
      exact hsum.symm ▸ zero_lt_one
    · intro i
      have h' := h (.inl i)
      rw [gap_transpose, gap_left] at h'
      linarith
    · intro j
      have h' := h (.inr j)
      rw [gap_transpose, gap_right] at h'
      linarith
  · rintro ⟨p, v, hp, hv, hne, ho, hi⟩
    exact of_certificate hm p v hp hv hne ho hi

/-- Natural-number certificates can be replayed by the kernel without
rational reconstruction or floating-point arithmetic in the proof. -/
theorem of_integer_certificate (hm : 2 ≤ Fintype.card V)
    (p v : V → ℕ) (hne : 0 < (∑ i, p i) + ∑ i, v i)
    (ho : ∀ i, p i + q * (∑ j ∈ outN D i, v j) ≤ ∑ j, p j)
    (hi : ∀ j, v j + q * (∑ i ∈ inN D j, p i) ≤ ∑ i, v i) :
    DegreeProduct D q := by
  apply of_certificate hm (fun i => (p i : ℝ)) (fun i => (v i : ℝ))
    (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _)
  · exact_mod_cast hne
  · intro i; exact_mod_cast ho i
  · intro j; exact_mod_cast hi j

/-- Replay the certificate for the prime order-eight example used by
the deletion tests. The conclusion covers every pair of real prices. -/
theorem prime_eight :
    let masks : Fin 8 → ℕ := ![44, 1, 24, 176, 130, 208, 6, 66]
    DegreeProduct (fun i j : Fin 8 => (masks i).testBit j.val = true) 3 := by
  dsimp only
  apply of_integer_certificate (by simp)
    ![9, 9, 1, 1, 3, 7, 2, 4] ![9, 9, 2, 4, 7, 3, 1, 1]
  all_goals decide +kernel

end DegreeProduct

end

end LeanCH.DirectCapstone
