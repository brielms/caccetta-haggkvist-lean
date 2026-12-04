import checkpoints.fisher_ssnc.SeymourHomotopy

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

/-- For the relaxed one-hop cost a child density pays exactly its original cost
on the retained columns. Only the exterior columns need to be tested. -/
theorem mixedLoad_zero_extension_iff (A : J → J → Prop) (f : I ↪ J) (t : ℝ) (p : I → ℝ)
    (child : ∀ i, mixedLoad (fun u v => A (f u) (f v)) t p i ≤ 1) :
    (∀ z, mixedLoad A t (pushWeight f p) z ≤ 1) ↔ ∀ z, (∀ i, f i ≠ z) →
      (2+t)*weight p (fun i => A (f i) z) + (1-t)*weight p (fun i => A z (f i)) ≤ 1 := by
  classical
  have transfer (P : J → Prop) : weight (pushWeight f p) P = weight p (fun i => P (f i)) :=
    sum_push _ _ _
  have exterior (z : J) (h : ∀ i, f i ≠ z) : pushWeight f p z = 0 := by simp [pushWeight,h]
  have interior (i : I) : pushWeight f p (f i) = p i := by simp [pushWeight,f.injective.eq_iff]
  constructor
  · intro all z outside
    simpa only [mixedLoad,exterior z outside,transfer,zero_add] using all z
  · intro new z
    by_cases covered : ∃ i, f i=z
    · obtain ⟨i,rfl⟩ := covered
      simpa only [mixedLoad,interior,transfer] using child i
    · have outside := fun i (e : f i=z) => covered ⟨i,e⟩
      simpa only [mixedLoad,exterior z outside,transfer,zero_add] using new z outside

/-- A density on a terminal induced component extends to the entire host for
every nonnegative t. Exterior vertices can receive a missing-edge or incoming credit. -/
theorem mixedLoad_terminal_extension (A : J → J → Prop) (f : I ↪ J)
    (terminal : ∀ z, (∀ i, f i ≠ z) → ∀ i, ¬ A (f i) z)
    {t : ℝ} (lo : 0 ≤ t) {p : I → ℝ} (hp : p ∈ simplex)
    (child : ∀ i, mixedLoad (fun u v => A (f u) (f v)) t p i ≤ 1) :
    ∀ z, mixedLoad A t (pushWeight f p) z ≤ 1 := by
  apply (mixedLoad_zero_extension_iff A f t p child).mpr
  intro z ext
  have zero : weight p (fun i => A (f i) z) = 0 := by simp [weight,bit,terminal z ext]
  have nn : 0 ≤ weight p (fun i => A z (f i)) := by
    apply sum_nonneg; intro i _
    by_cases h : A z (f i) <;> simp [bit,h,hp.1]
  have atmost : weight p (fun i => A z (f i)) ≤ 1 := by
    rw [← hp.2]
    apply sum_le_sum; intro i _
    by_cases h : A z (f i) <;> simp [bit,h,hp.1]
  rw [zero,mul_zero,zero_add]
  nlinarith only [atmost,mul_nonneg lo nn]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.mixedLoad_zero_extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixedLoad_zero_extension_iff

/-- info: 'LeanCH.Fisher.mixedLoad_terminal_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixedLoad_terminal_extension
