import checkpoints.direct_capstone.DirectCH.PairEnergy

/-! # Exact substitution of the nonedge energy

Contract a module to a label with the sum of its prices. The energy
is the sum of the contracted energy and the energy in the module at
the shift left over by the outgoing neighbors of the contracted label.
For clipped inputs one can also clip the remaining shift at zero.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy
open Finset
noncomputable section

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {D : V → V → Prop} [DecidableRel D] (i : V)
  (H : U → U → Prop) [DecidableRel H]

local notation "L" => {j : V // j ≠ i}

omit [DecidableEq U] in
private lemma outside (D : V → V → Prop) [DecidableRel D]
    (w : (L ⊕ U) → ℝ) (j : L) :
    (∑ y ∈ outN (substAdj D i H) (Sum.inl j), w y) =
      ∑ y ∈ outN D j, substWeight i w y := by
  rw [sum_outN_eq, sum_outN_eq, Fintype.sum_sum_type,
    ← sum_ne_add_at i (fun v => if D j v then substWeight i w v else 0)]
  dsimp only [substAdj]
  congr 1
  · exact sum_congr rfl fun y _ => by simp [substWeight, y.2]
  · by_cases a : D j i <;> simp [a, substWeight]

omit [DecidableEq U] in
private lemma inside (hi : ¬ D i i) (w : (L ⊕ U) → ℝ) (a : U) :
    (∑ y ∈ outN (substAdj D i H) (Sum.inr a), w y) =
      (∑ y ∈ outN D i, substWeight i w y) + ∑ b ∈ outN H a, w (Sum.inr b) := by
  rw [sum_outN_eq, sum_outN_eq, sum_outN_eq, Fintype.sum_sum_type]
  dsimp only [substAdj]
  congr 1
  rw [← sum_ne_add_at i (fun v => if D i v then substWeight i w v else 0)]
  simp only [hi, ↓reduceIte, add_zero]
  exact sum_congr rfl fun y _ => by simp [substWeight, y.2]

omit [DecidableEq U] in
private lemma subst_load (hi : ¬ D i i) (w : (L ⊕ U) → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    let s := t - ∑ y ∈ outN D i, substWeight i w y
    (∑ j, g (t - ∑ y ∈ outN (substAdj D i H) j, w y)) - g t =
      ((∑ j, g (t - ∑ y ∈ outN D j, substWeight i w y)) - g t) +
        ((∑ a, g (s - ∑ b ∈ outN H a, w (Sum.inr b))) - g s) := by
  dsimp only
  rw [Fintype.sum_sum_type, ← sum_ne_add_at i
    (fun j => g (t - ∑ y ∈ outN D j, substWeight i w y))]
  simp_rw [outside i H D w, inside i H hi w, ← sub_sub]
  ring

omit [DecidableEq U] in
private lemma subst_arcs (hi : ¬ D i i) (w : (L ⊕ U) → ℝ) :
    (∑ j, w j * ∑ y ∈ outN (substAdj D i H) j, w y) =
      (∑ j, substWeight i w j * ∑ y ∈ outN D j, substWeight i w y) +
        ∑ a, w (Sum.inr a) * ∑ b ∈ outN H a, w (Sum.inr b) := by
  rw [Fintype.sum_sum_type, ← sum_ne_add_at i
    (fun j => substWeight i w j * ∑ y ∈ outN D j, substWeight i w y)]
  have eq (j : L) : substWeight i w j.val = w (Sum.inl j) := by simp [substWeight, j.2]
  have own : substWeight i w i = ∑ a, w (Sum.inr a) := by simp [substWeight]
  simp_rw [outside i H D w, inside i H hi w, eq, own, mul_add, sum_add_distrib, ← sum_mul]
  ring

private def holes {Z : Type*} (G : Z → Z → Prop) (u v : Z) :=
  u ≠ v ∧ ¬ G u v ∧ ¬ G v u

private instance decHoles {Z : Type*} [DecidableEq Z] (G : Z → Z → Prop)
    [DecidableRel G] : DecidableRel (holes G) :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G u v ∧ ¬ G v u))

private lemma holes_mass {Z : Type*} [Fintype Z] [DecidableEq Z] (G : Z → Z → Prop)
    [DecidableRel G] (w : Z → ℝ) :
    missingMass G w = ∑ j, w j * ∑ y ∈ outN (holes G) j, w y := by
  simp only [missingMass, sum_outN_eq, mul_sum, mul_ite, mul_zero]
  rfl

lemma subst_missing (D : V → V → Prop) [DecidableRel D] (w : (L ⊕ U) → ℝ) :
    missingMass (substAdj D i H) w =
      missingMass D (substWeight i w) + missingMass H (fun a => w (Sum.inr a)) := by
  have eq : holes (substAdj D i H) = substAdj (holes D) i (holes H) := by
    funext a b
    apply propext
    cases a with
    | inl x =>
      cases b with
      | inl y => simp [holes, substAdj, Subtype.ext_iff]
      | inr y => simp [holes, substAdj, x.2]
    | inr x =>
      cases b with
      | inl y => simp [holes, substAdj, Ne.symm y.2]
      | inr y => simp [holes, substAdj]
  have h := subst_arcs i (holes H) (D := holes D) (by simp [holes]) w
  rw [holes_mass, holes_mass, holes_mass]
  simp only [sum_outN_eq] at h ⊢
  simp_rw [eq]
  exact h

theorem value_subst (q : ℕ) (hi : ¬ D i i) (w : (L ⊕ U) → ℝ) (t : ℝ) :
    value q (substAdj D i H) w t =
      value q D (substWeight i w) t +
      value q H (fun a => w (Sum.inr a)) (t - ∑ y ∈ outN D i, substWeight i w y) := by
  unfold value
  rw [subst_missing i H D w, subst_load i H hi w (fun a => a ^ 2) t]
  ring

theorem clipped_subst (q : ℕ) (hi : ¬ D i i) (w : (L ⊕ U) → ℝ) (hw : ∀ j, 0 ≤ w j)
    (t : ℝ) (ht : 0 ≤ t) :
    clipped q (substAdj D i H) w t =
      clipped q D (substWeight i w) t +
      clipped q H (fun a => w (Sum.inr a)) (max (t - ∑ y ∈ outN D i, substWeight i w y) 0) := by
  let s := t - ∑ y ∈ outN D i, substWeight i w y
  have cap (a : U) :
      max (s - ∑ b ∈ outN H a, w (Sum.inr b)) 0 =
        max (max s 0 - ∑ b ∈ outN H a, w (Sum.inr b)) 0 := by
    rcases le_total 0 s with le | le
    · rw [max_eq_left le]
    have nn := sum_nonneg (s := outN H a) fun b _ => hw (Sum.inr b)
    rw [max_eq_right le, max_eq_right (sub_nonpos.mpr (le.trans nn)),
      max_eq_right (sub_nonpos.mpr nn)]
  have h := subst_load i H hi w (fun a => max a 0 ^ 2) t
  dsimp only at h
  unfold s at cap
  simp_rw [max_eq_left ht, cap] at h
  unfold clipped
  rw [subst_missing i H D w, h]
  ring

variable {q : ℕ}

/-- Deleting arcs preserves the bound. Both the pair cost and the
set of constraints change in the favorable direction. -/
theorem PairBound.mono {G : V → V → Prop} [DecidableRel G] (h : PairBound q D)
    (sub : ∀ a b, G a b → D a b) : PairBound q G := by
  intro x z hx hz cov
  have cover : Covers D x z := by
    intro a
    apply (cov a).trans
    exact sum_le_sum_of_subset_of_nonneg (fun b hb =>
      mem_outN.mpr (sub _ _ (mem_outN.mp hb))) (fun b _ _ => hx b)
  apply (h x z hx hz cover).trans
  unfold missingMass
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  split_ifs with f g h'
  · exact le_rfl
  · exact False.elim (g ⟨f.1, fun e => f.2.1 (sub _ _ e), fun e => f.2.2 (sub _ _ e)⟩)
  · exact mul_nonneg (hx _) (hx _)
  exact le_rfl

theorem PairBound.clipped_nonneg [Nonempty V] (h : PairBound q D) (hq : 2 ≤ q)
    (irr : ∀ j, ¬ D j j) (x : V → ℝ) (hx : ∀ j, 0 ≤ x j) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ clipped q D x t := by
  by_cases hm : 2 ≤ Fintype.card V
  · exact (pairBound_iff_clipped hq hm).mp h x hx t ht
  have eq : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
  have none (a b : V) : ¬ D a b := by
    rw [Fintype.card_le_one_iff.mp eq.le a b]
    exact irr b
  have zero (a b : V) : ¬ a ≠ b := not_not.mpr (Fintype.card_le_one_iff.mp eq.le a b)
  simp [clipped, missingMass, sum_outN_eq, none, max_eq_left ht, eq, zero]

variable {H} in
/-- Replace any vertex with a graph satisfying the same bound. -/
theorem PairBound.subst [Nonempty U] (h : PairBound q D) (child : PairBound q H)
    (hq : 2 ≤ q) (irr : ∀ j, ¬ D j j) (irh : ∀ j, ¬ H j j) :
    PairBound q (substAdj D i H) := by
  let _ : Nonempty V := ⟨i⟩
  by_cases hm : 2 ≤ Fintype.card (L ⊕ U)
  · apply (pairBound_iff_clipped hq hm).mpr
    intro x hx t ht
    have hw (j : V) : 0 ≤ substWeight i x j := by
      unfold substWeight
      split
      · exact sum_nonneg fun a _ => hx (Sum.inr a)
      exact hx _
    rw [clipped_subst i H q (irr i) x hx t ht]
    exact add_nonneg (h.clipped_nonneg hq irr _ hw _ ht)
      (child.clipped_nonneg hq irh _ (fun a => hx (Sum.inr a)) _ (le_max_right _ _))
  have eq : Fintype.card (L ⊕ U) = 1 := by
    have := Fintype.card_pos (α := L ⊕ U)
    omega
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp eq
  intro x z hx hz _
  have all : univ = ({a} : Finset (L ⊕ U)) := by ext j; simp [ha j]
  simp [DegreeProduct.pairMass, missingMass, all]

end
end LeanCH.DirectCapstone.NonedgeEnergy

namespace LeanCH.DirectCapstone

/-- A two-price inequality with no free shift suffices. -/
theorem literal_CH_of_pairBound
    (test : ∀ q : ℕ, 3 ≤ q → ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
      ∀ D : V → V → Prop, ∀ [DecidableRel D], IsQFree D q → StronglyConnected D →
      NonedgeEnergy.PairBound q D) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_nonedge_energy
  intro q hq V _ _ _ D _ free strong x hx
  exact (test q hq V D free strong).clipped_nonneg (by omega)
    (isQFree_irrefl (by omega) free) x hx 1 zero_le_one

end LeanCH.DirectCapstone
