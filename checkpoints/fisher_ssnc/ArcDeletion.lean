import checkpoints.fisher_ssnc.Nash

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*}

/-- Delete the indicated arc from an arbitrary relation. -/
def dropArc (A : I → I → Prop) (a b : I) (u z : I) : Prop :=
  A u z ∧ ¬ (u = a ∧ z = b)

theorem second_drop_off {A : I → I → Prop} {a b u z : I} (hu : u ≠ a) (hz : z ≠ b) :
    Second (dropArc A a b) u z ↔ Second A u z := by
  constructor
  · rintro ⟨ne,no,t,ut,tz⟩
    exact ⟨ne,fun e => no ⟨e,fun h => hu h.1⟩,t,ut.1,tz.1⟩
  · rintro ⟨ne,no,t,ut,tz⟩
    exact ⟨ne,fun h => no h.1,t,⟨ut,fun h => hu h.1⟩,⟨tz,fun h => hz h.2⟩⟩

/-- The corrected difference is supported on one row and one column. -/
def arcCorrection (A : I → I → Prop) (a b : I) (c : ℝ) (u z : I) : ℝ :=
  payoffEntry (dropArc A a b) c u z - payoffEntry A c u z + c * bit (u = b ∧ z = a)

theorem arcCorrection_off {A : I → I → Prop} {a b u z : I} (ab : A a b)
    (c : ℝ) (hu : u ≠ a) (hz : z ≠ b) : arcCorrection A a b c u z = 0 := by
  simp only [arcCorrection,payoffEntry,second_drop_off hu hz]
  by_cases eq : u = b ∧ z = a
  · obtain ⟨rfl,rfl⟩ := eq
    simp [dropArc,bit,hu,ab]
    split_ifs <;> ring
  · have rev : ¬(z=a ∧ u=b) := fun h => eq ⟨h.2,h.1⟩
    simp [dropArc,bit,hu,eq,rev]

/-- The change in payoff is an explicit sum of two outer products for Seymour
and three for Sullivan. The in-neighbor term accounts for the third product. -/
theorem drop_payoff_outer_products {A : I → I → Prop} {a b : I} (ab : A a b)
    (c : ℝ) (u z : I) :
    payoffEntry (dropArc A a b) c u z - payoffEntry A c u z =
      bit (u=a) * arcCorrection A a b c a z +
      (if u=a then 0 else arcCorrection A a b c u b) * bit (z=b) -
      c * bit (u=b) * bit (z=a) := by
  have eq : bit (u=b ∧ z=a) = bit (u=b) * bit (z=a) := by
    by_cases h : u=b <;> by_cases k : z=a <;> simp [bit,h,k]
  have decomp : arcCorrection A a b c u z =
      bit (u=a) * arcCorrection A a b c a z +
      (if u=a then 0 else arcCorrection A a b c u b) * bit (z=b) := by
    by_cases h : u=a
    · subst u; simp [bit]
    · by_cases k : z=b
      · subst z; simp [bit,h]
      · simp [bit,h,k,arcCorrection_off ab c h k]
  unfold arcCorrection at decomp
  unfold arcCorrection
  rw [eq] at decomp
  linarith only [decomp, mul_assoc c (bit (u=b)) (bit (z=a))]

variable {J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- Deleting vertices is sound when each added target column dominates one
retained column on every retained row. Recomputing distances in the child is allowed. -/
theorem law_of_dominated_new_columns {A : J → J → Prop} (f : I ↪ J) {c : ℝ}
    (child : Law (fun i j => A (f i) (f j)) c)
    (dom : ∀ z, (∀ v, f v ≠ z) → ∃ t, ∀ i, payoffEntry (fun u v => A (f u) (f v)) c i t ≤
      payoffEntry A c (f i) z) : Law A c := by
  obtain ⟨p,hp,good⟩ := (law_iff_dual _ _).mp child
  apply (law_iff_dual _ _).mpr
  refine ⟨pushWeight f p,pushWeight_mem_simplex f hp,(zero_extension_iff f hp.1 good).mpr ?_⟩
  intro z hz
  obtain ⟨t,h⟩ := dom z hz
  exact (good t).trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)))

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.second_drop_off' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.second_drop_off

/-- info: 'LeanCH.Fisher.arcCorrection_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.arcCorrection_off

/-- info: 'LeanCH.Fisher.drop_payoff_outer_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.drop_payoff_outer_products

/-- info: 'LeanCH.Fisher.law_of_dominated_new_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_dominated_new_columns
