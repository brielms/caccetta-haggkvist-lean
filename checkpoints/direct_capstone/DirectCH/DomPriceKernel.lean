import checkpoints.direct_capstone.DirectCH.DomPrices
import checkpoints.direct_capstone.DirectCH.SquareFreeFDN

/-! # Restricting the two-price question by curvature and completion -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DomPrices
open Finset SquareFreeFDN
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {x : V → ℝ}

/-- Strict positivity on the kernel of the inclusion-minimal head constraints. -/
def Rigid (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ z : V → ℝ, (∃ i, z i ≠ 0) →
    (∀ j, ¬ ForcedSlack D univ univ j → inLoad D z j = 0) → 0 < nonEdgeQuad D z

private theorem minimal_parent (D : V → V → Prop) [DecidableRel D] (j : V) :
    ∃ k, inN D k ⊆ inN D j ∧ ¬ ForcedSlack D univ univ k := by
  classical
  let T := univ.filter fun k => inN D k ⊆ inN D j
  have mem (k) : k ∈ T ↔ inN D k ⊆ inN D j := by simp [T]
  obtain ⟨k, hk, small⟩ := exists_min_image T (fun i => (inN D i).card)
    ⟨j, (mem j).mpr (Subset.refl _)⟩
  refine ⟨k, (mem k).mp hk, ?_⟩
  rintro ⟨l, sub, i, _, ik, il⟩
  rw [inter_univ] at sub
  have strict : inN D l ⊂ inN D k := ⟨sub, fun h => il (mem_inN.mp (h (mem_inN.mpr ik)))⟩
  exact (card_lt_card strict).not_ge
    (small l ((mem l).mpr (sub.trans ((mem k).mp hk))))

private lemma sign_choice (bad : ¬Rigid D) :
    ∃ z : V → ℝ, (∃ i, 0 < z i) ∧
      (∀ j, ¬ ForcedSlack D univ univ j → inLoad D z j = 0) ∧ nonEdgeQuad D z ≤ 0 := by
  unfold Rigid at bad
  push Not at bad
  obtain ⟨z, ⟨i, hi⟩, zero, neg⟩ := bad
  rcases hi.lt_or_gt with lt | gt
  · refine ⟨fun j => -1 * z j, ⟨i, by linarith⟩, ?_, ?_⟩
    · intro j hj
      rw [inLoad_scale, zero j hj, mul_zero]
    rw [nonEdgeQuad_scale]
    simpa using neg
  exact ⟨z, ⟨i, gt⟩, zero, neg⟩

/-- The first zero of a signed direction is feasible even on slack
columns. Every column contains an inclusion-minimal one. -/
theorem erase_of_not_rigid [Nonempty V] (best : FDNMinimum D x)
    (pos : ∀ i, 0 < x i) (dom : ∀ i, 1 ≤ inLoad D x i) (bad : ¬Rigid D) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, 1 ≤ inLoad D y i) ∧
      nonEdgeQuad D y ≤ nonEdgeQuad D x ∧ ∃ i, y i = 0 := by
  obtain ⟨z, ⟨i, ip⟩, zero, neg⟩ := sign_choice bad
  obtain ⟨h, hn, tight, eq, _⟩ := fdnMinimum_multiplier best pos dom
  have cross : ∑ j, z j * nonEdgeLoad D x j = 0 := by
    simp_rw [eq]
    rw [← sum_mul_inLoad_eq_outLoad]
    refine sum_eq_zero fun j _ => ?_
    rcases (hn j).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    have keep : ¬ForcedSlack D univ univ j := fun b =>
      (b.strict (fun k => (pos k).le) dom (fun k _ => pos k)
        (fun k _ => mem_univ _)).ne (tight j hp).symm
    rw [zero j keep, mul_zero]
  let P := univ.filter fun j => 0 < z j
  obtain ⟨k, hk, low⟩ := exists_min_image P (fun j => x j / z j)
    ⟨i, mem_filter.mpr ⟨mem_univ _, ip⟩⟩
  let t := x k / z k
  have kp : 0 < z k := (mem_filter.mp hk).2
  have tp : 0 < t := div_pos (pos k) kp
  let y := fun j => x j - t * z j
  have yn (j) : 0 ≤ y j := by
    apply sub_nonneg.mpr
    rcases le_or_gt (z j) 0 with l | l
    · exact (mul_nonpos_of_nonneg_of_nonpos tp.le l).trans (pos j).le
    exact (le_div_iff₀ l).mp (low j (mem_filter.mpr ⟨mem_univ _, l⟩))
  refine ⟨y, yn, ?_, ?_, k, sub_eq_zero.mpr (div_mul_cancel₀ _ kp.ne').symm⟩
  · intro j
    obtain ⟨l, sub, pass⟩ := minimal_parent D j
    have fixed : inLoad D y l = inLoad D x l := by
      simp only [y, inLoad, sum_sub_distrib, ← mul_sum]
      rw [show ∑ i ∈ inN D l, z i = 0 from zero l pass, mul_zero, sub_zero]
    exact ((dom l).trans_eq fixed.symm).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => yn i))
  · have lin (i) : nonEdgeLoad D y i = nonEdgeLoad D x i - t * nonEdgeLoad D z i := by
      unfold nonEdgeLoad
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> simp [y]
    have val : nonEdgeQuad D y = nonEdgeQuad D x -
        t * (∑ j, z j * nonEdgeLoad D x j) - t * (∑ j, x j * nonEdgeLoad D z j) +
        t ^ 2 * nonEdgeQuad D z := by
      simp only [nonEdgeQuad_eq_sum_nonEdgeLoad, lin, mul_sum, ← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by unfold y; ring
    rw [val, sum_mul_nonEdgeLoad_symm D z x, cross, mul_zero, sub_zero, sub_zero]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) neg)

def MaxFree (q : ℕ) (D : V → V → Prop) : Prop :=
  ∀ H : V → V → Prop, (∀ i j, D i j → H i j) → IsQFree H q → ∀ i j, H i j → D i j

omit [DecidableEq V] [DecidableRel D] in
/-- Use a maximal extension without changing the vertex type. -/
theorem complete {q : ℕ} (free : IsQFree D q) :
    ∃ H : V → V → Prop, (∀ i j, D i j → H i j) ∧ IsQFree H q ∧ MaxFree q H := by
  classical
  let rel := fun (S : Finset (V × V)) (i j : V) => (i,j) ∈ S
  let T := (univ : Finset (V × V)).powerset.filter fun S =>
    (∀ i j, D i j → rel S i j) ∧ IsQFree (rel S) q
  have mem (S : Finset (V × V)) : S ∈ T ↔ (∀ i j, D i j → rel S i j) ∧
      IsQFree (rel S) q := by simp [T]
  let arcs := fun (R : V → V → Prop) => (univ : Finset (V × V)).filter fun ij => R ij.1 ij.2
  have conv (R) : rel (arcs R) = R := by
    funext i j
    simp [rel, arcs]
  obtain ⟨S, hs, high⟩ := exists_max_image T Finset.card
    ⟨arcs D, (mem _).mpr (by rw [conv]; exact ⟨fun _ _ => id, free⟩)⟩
  obtain ⟨sub, hf⟩ := (mem _).mp hs
  refine ⟨rel S, sub, hf, fun H ext ok i j hij => ?_⟩
  have ha : arcs H ∈ T := (mem _).mpr (by
    rw [conv]
    exact ⟨fun u v h => ext u v (sub u v h), ok⟩)
  have inc : S ⊆ arcs H := by
    rintro ⟨u,v⟩ huv
    exact mem_filter.mpr ⟨mem_univ _, ext u v huv⟩
  have equal := eq_of_subset_of_card_le inc (high _ ha)
  rw [equal, conv]
  exact hij


/-- Every nonempty proper subset has an entering arc. -/
def IncomingCuts (D : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V → ∃ i ∈ S, ∃ j ∉ S, D j i

/-- Only the graph and its inclusion-minimal incoming neighborhoods occur
in the open price problem. -/
def ResidualPrices (q : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (R : W → W → Prop) [DecidableRel R], IsQFree R q → MaxFree q R →
    IncomingCuts R → Rigid R → (q = 3 → ¬IsQFree R 4) → Full R (fdnConst q)

omit [DecidableEq V] in
theorem restrict_zero (nn : ∀ i, 0 ≤ x i) (dom : ∀ i, 1 ≤ inLoad D x i)
    (zero : ∃ i, x i = 0) :
    ∃ S : Finset V, S.Nonempty ∧ S.card < Fintype.card V ∧
      ∀ i : S, 1 ≤ inLoad (fun j k : S => D j.1 k.1) (fun j => x j.1) i := by
  obtain ⟨i, hi⟩ := zero
  let S := univ.filter fun j => 0 < x j
  have outside (j) (h : j ∉ S) : x j = 0 :=
    le_antisymm (not_lt.mp fun p => h (mem_filter.mpr ⟨mem_univ _, p⟩)) (nn j)
  have ne : S.Nonempty := by
    by_contra no
    have le : inLoad D x i ≤ 0 := sum_nonpos fun j _ => (outside j fun h => no ⟨j,h⟩).le
    linarith [dom i]
  exact ⟨S, ne, card_lt_univ_of_notMem (fun h => hi.not_gt (mem_filter.mp h).2),
    floor_on S dom (fun _ _ j _ => outside j)⟩

theorem reduce {q : ℕ} (supply : ResidualPrices q)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    {R : W → W → Prop} [DecidableRel R] (free : IsQFree R q) : FracDomNonedge q R := by
  classical
  induction card : Fintype.card W using Nat.strong_induction_on generalizing W with
  | h n ih =>
    intro y yn dy
    obtain ⟨H, inc, hf, completeH⟩ := complete free
    have dh (j) : 1 ≤ inLoad H y j := by
      apply (dy j).trans
      exact sum_le_sum_of_subset_of_nonneg (fun i hi =>
        mem_inN.mpr (inc i j (mem_inN.mp hi))) (fun i _ _ => yn i)
    have le : nonEdgeQuad H y ≤ nonEdgeQuad R y := by
      unfold nonEdgeQuad
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split_ifs with a b b
      · exact le_rfl
      · exact (b ⟨a.1, fun h => a.2.1 (inc i j h), fun h => a.2.2 (inc j i h)⟩).elim
      · exact mul_nonneg (yn _) (yn _)
      exact le_rfl
    apply le_trans _ le
    have sub (w : W → ℝ) (nn : ∀ i, 0 ≤ w i) (S : Finset W) (ne : S.Nonempty)
        (lt : S.card < Fintype.card W)
        (dom : ∀ i : S, 1 ≤ inLoad (fun j k : S => H j.1 k.1) (fun j => w j.1) i) :
        fdnConst q ≤ nonEdgeQuad H w := by
      let _ : Nonempty S := ⟨⟨ne.choose, ne.choose_spec⟩⟩
      have child := ih S.card (lt.trans_eq card) (isQFree_subtype hf (fun i => i ∈ S))
        (Fintype.card_coe S) (fun i => w i.1) (fun i => nn i.1) dom
      exact child.trans (induced nn S)
    by_cases miss : ¬IncomingCuts H
    · have cuts := miss
      unfold IncomingCuts at cuts
      push Not at cuts
      obtain ⟨S, ne, lt, none⟩ := cuts
      exact sub y yn S ne lt (floor_on S dh fun i hi j edge hj => (none i hi j hj edge).elim)
    have cuts := not_not.mp miss
    have drop (w : W → ℝ) (nn : ∀ i, 0 ≤ w i) (dom : ∀ i, 1 ≤ inLoad H w i)
        (zero : ∃ i, w i = 0) : fdnConst q ≤ nonEdgeQuad H w := by
      obtain ⟨S, ne, small, floor⟩ := restrict_zero nn dom zero
      exact sub w nn S ne small floor
    obtain ⟨w, nn, dom, best⟩ := fdnMinimum_exists yn dh
    apply le_trans _ (best y yn dh)
    by_cases fail : ¬∀ i, 0 < w i
    · have pos := fail
      push Not at pos
      obtain ⟨i, hi⟩ := pos
      exact drop w nn dom ⟨i, le_antisymm hi (nn i)⟩
    have pos := not_not.mp fail
    by_cases rig : Rigid H
    · by_cases need : q = 3 → ¬IsQFree H 4
      · exact (supply H hf completeH cuts rig need).at_minimum pos dom best
      push Not at need
      rw [need.1]
      exact fracDomNonedge_three_of_fourFree need.2 w nn dom
    obtain ⟨z, zn, dz, cheaper, zero⟩ := erase_of_not_rigid best pos dom rig
    exact (drop z zn dz zero).trans cheaper

end
end LeanCH.DirectCapstone.DomPrices

namespace LeanCH.DirectCapstone

theorem literal_CH_of_residualPrices (supply : ∀ q, 3 ≤ q → DomPrices.ResidualPrices q) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_fracDomNonedge
  intro q m hq hm R _ hf
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact DomPrices.reduce (supply q hq) hf

end LeanCH.DirectCapstone
