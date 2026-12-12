import checkpoints.direct_capstone.DirectCH.EnergySubstitution
import checkpoints.direct_capstone.DirectCH.TriangleFreeEnergy
import checkpoints.direct_capstone.DirectCH.VectorPacking

/-! # Nonedge-only vector inequalities after modular substitution

The nonedge energy composes with independent shifts in the two factors.
It implies the corrected shifted form, every proportional shift in the
admissible interval, and in particular the slice at the total.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy
open Finset
noncomputable section

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {q : ℕ} {D : V → V → Prop} [DecidableRel D]
    {H : U → U → Prop} [DecidableRel H]

structure VectorBound (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop where
  oriented : IsQFree D 2
  good : ∀ (ι : Type) [Fintype ι] (v : V → ι → ℝ) (t : ι → ℝ),
    (∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) →
      0 ≤ ∑ k, value q D (fun i => v i k) (t k)

namespace VectorBound

theorem corrected (ok : VectorBound q D) (hq : 3 ≤ q) {ι : Type} [Fintype ι]
    (v : V → ι → ℝ) (l : ℝ) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l) (t : ι → ℝ)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) :
    0 ≤ AlignedClosed.corrected q D v l t := by
  have pos : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h := corrected_nonneg hq ok.oriented hl hne (fun k => t k / (q : ℝ))
    (ok.good ι v _ hne)
  simpa only [mul_div_cancel₀ _ pos] using h

theorem aligned (ok : VectorBound q D) (hq : 3 ≤ q) : AlignedVector q D := by
  intro ι _ v l hl hne
  rw [← AlignedClosed.at_total]
  exact ok.corrected hq v l hl _ hne

theorem slice (ok : VectorBound q D) (hq : 3 ≤ q) : SliceNonedgeSPN q D :=
  (ok.aligned hq).slice (by omega)

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma of_asym (asym : ∀ i j, D i j → ¬ D j i) : IsQFree D 2 := by
  intro k lo hi i walk
  interval_cases k
  · obtain ⟨j, a, eq⟩ := walk
    change j = i at eq
    subst j
    exact asym i i a a
  obtain ⟨j, a, k, b, eq⟩ := walk
  change k = i at eq
  exact asym i j a (eq ▸ b)

theorem subst (ok : VectorBound q D) (child : VectorBound q H) (i : V) :
    VectorBound q (substAdj D i H) := by
  have asym {a b} : D a b → ¬ D b a := isQFree_asym le_rfl ok.oriented
  constructor
  · apply of_asym
    rintro (a | a) (b | b)
    · exact asym
    · exact asym
    · exact asym
    exact isQFree_asym le_rfl child.oriented
  intro ι _ v t hne
  let w := fun j k => substWeight i (fun x => v x k) j
  have sub (a b : V) (ne : a ≠ b) (f : ¬ D a b) (g : ¬ D b a) :
      0 ≤ ∑ k, w a k * w b k := by
    by_cases ha : a = i
    · subst a
      simp only [w, substWeight, Ne.symm ne, ↓reduceDIte, sum_mul]
      rw [sum_comm]
      exact sum_nonneg fun j _ => hne (Sum.inr j) (Sum.inl ⟨b, Ne.symm ne⟩)
        (by simp) f g
    by_cases hb : b = i
    · subst b
      simp only [w, substWeight, ha, ↓reduceDIte, mul_sum]
      rw [sum_comm]
      exact sum_nonneg fun j _ => hne (Sum.inl ⟨a, ha⟩) (Sum.inr j) (by simp) f g
    simp only [w, substWeight, ha, hb, ↓reduceDIte]
    exact hne (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) (by simp [Subtype.ext_iff, ne]) f g
  have inner (a b : U) (ne : a ≠ b) (f : ¬ H a b) (g : ¬ H b a) :
      0 ≤ ∑ k, v (Sum.inr a) k * v (Sum.inr b) k :=
    hne _ _ (by simp [ne]) f g
  simp_rw [value_subst i H q (isQFree_irrefl (by decide : 1 ≤ 2) ok.oriented i)]
  rw [sum_add_distrib]
  exact add_nonneg (ok.good ι w t sub)
    (child.good ι (fun a => v (Sum.inr a))
      (fun k => t k - ∑ j ∈ outN D i, w j k) inner)

theorem triangle_free [Nonempty V] (hf : IsQFree D 3)
    (ht : ∀ i j k, D i j → D j k → ¬ D i k) : VectorBound 3 D :=
  ⟨fun k lo hi => hf k lo (by omega), fun _ _ => vector_triangle_free hf ht⟩

theorem interval {r n : ℕ} (hq : 3 ≤ q) (hn : q * r + 1 ≤ n) :
    VectorBound q (intervalCirculant n r) := by
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨of_asym ?_, fun _ _ => vector_intervalCirculant hq hn⟩
  have arc (i j : Fin n) (e : intervalCirculant n r i j) :
      1 ≤ (j - i).val ∧ (j - i).val ≤ r := by
    rw [Fin.val_sub, show n - i.val + j.val = j.val + n - i.val by omega]
    exact e
  intro i j a b
  have aa := arc i j a
  have bb := arc j i b
  rw [← neg_sub j i, ← zero_sub, Fin.val_sub, Fin.val_zero, Nat.add_zero,
    Nat.mod_eq_of_lt (by omega)] at bb
  have := Nat.mul_le_mul_right r hq
  omega

end VectorBound

theorem slice_triangle_free [Nonempty V] (hf : IsQFree D 3)
    (ht : ∀ i j k, D i j → D j k → ¬ D i k) : SliceNonedgeSPN 3 D :=
  (VectorBound.triangle_free hf ht).slice le_rfl

theorem slice_interval {r n : ℕ} (hq : 3 ≤ q) (hn : q * r + 1 ≤ n) :
    SliceNonedgeSPN q (intervalCirculant n r) := (VectorBound.interval hq hn).slice hq

end
end LeanCH.DirectCapstone.NonedgeEnergy
