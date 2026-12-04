import checkpoints.fisher_ssnc.LocalHeads

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

/-- True selects a Seymour column. False selects an original Fisher constraint. -/
def jointEntry (A : I → I → Prop) (i : I) (k : Bool × I) : ℝ :=
  if k.1 then payoffEntry A 0 i k.2 else skew A k.2 i

def CommonFisher (A : I → I → Prop) : Prop :=
  ∃ p ∈ simplex, Losing A p ∧ ∀ z, 0 ≤ col (payoffEntry A 0) p z

private theorem joint_iff (A : I → I → Prop) (p : I → ℝ) :
    (∀ k, 0 ≤ ∑ i, p i*jointEntry A i k) ↔
      Losing A p ∧ ∀ z, 0 ≤ col (payoffEntry A 0) p z := by
  constructor
  · intro h
    refine ⟨fun z => ?_,fun z => h (true,z)⟩
    simpa [jointEntry,skew,mul_sub,sum_sub_distrib,weight] using h (false,z)
  · rintro ⟨hf,hs⟩ ⟨b,z⟩
    cases b
    · simpa [jointEntry,skew,mul_sub,sum_sub_distrib,weight] using hf z
    · exact hs z

theorem law_of_commonFisher [Nonempty I] {A : I → I → Prop} (joint : CommonFisher A)
    {c : ℝ} (hc : 0 ≤ c) : Law A c := by
  obtain ⟨p,hp,lose,sey⟩ := joint
  apply (law_iff_dual _ _).mpr
  refine ⟨p,hp,fun z => ?_⟩
  have h := sey z
  rw [col_entry] at h ⊢
  linarith only [h,mul_nonneg hc (sub_nonneg.mpr (lose z))]

/-- A nonnegative combination of child Fisher and Seymour columns pays each
new column. Thus *every* common density of the induced child extends by zero. -/
theorem joint_deletion_lift {A : J → J → Prop} (f : I ↪ J)
    (dom : ∀ z, (∀ i, f i ≠ z) → ∀ b : Bool, ∃ d : Bool × I → ℝ,
      (∀ k, 0 ≤ d k) ∧ ∀ i, (∑ k, d k*jointEntry (fun x y => A (f x) (f y)) i k) ≤
        jointEntry A (f i) (b,z))
    {p : I → ℝ} (hp : p ∈ simplex) (lose : Losing (fun x y => A (f x) (f y)) p)
    (good : ∀ z, 0 ≤ col (payoffEntry (fun x y => A (f x) (f y)) 0) p z) :
    Losing A (pushWeight f p) ∧ ∀ z, 0 ≤ col (payoffEntry A 0) (pushWeight f p) z := by
  let B := fun x y => A (f x) (f y)
  have child := (joint_iff B p).2 ⟨lose,good⟩
  have outside (z : J) (hz : ∀ i, f i ≠ z) (b : Bool) :
      0 ≤ ∑ i, p i*jointEntry A (f i) (b,z) := by
    obtain ⟨d,hd,h⟩ := dom z hz b
    calc
      0 ≤ ∑ k, d k * ∑ i, p i*jointEntry B i k := sum_nonneg fun k _ => mul_nonneg (hd k) (child k)
      _ = ∑ i, p i * ∑ k, d k*jointEntry B i k := by
        simp only [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro k _
        ring
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
  refine ⟨?_,(zero_extension_iff f hp.1 good).mpr (fun z hz => outside z hz true)⟩
  intro z
  have nonneg : 0 ≤ ∑ i, p i*jointEntry A (f i) (false,z) := by
    by_cases inside : ∃ i, f i = z
    · obtain ⟨i,rfl⟩ := inside
      exact child (false,i)
    · exact outside z (fun i hi => inside ⟨i,hi⟩) false
  change weight (pushWeight f p) (fun i => A i z) ≤ weight (pushWeight f p) (A z)
  unfold weight
  rw [sum_push,sum_push]
  simpa [jointEntry,skew,mul_sub,sum_sub_distrib] using nonneg

/-- A single product density simultaneously preserves the original Fisher
constraint and the Seymour columns under arbitrary nonempty substitution. -/
theorem commonFisher_substitution {F : I → Type*} [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i) (H : ∀ i, F i → F i → Prop)
    (base : CommonFisher A) (blocks : ∀ i, CommonFisher (H i)) : CommonFisher (substGraph A H) := by
  obtain ⟨p,hp,lose,sey⟩ := base
  choose d hd ld sd using blocks
  let m (v : Sigma F) := p v.1*d v.1 v.2
  refine ⟨m,⟨fun v => mul_nonneg (hp.1 _) ((hd _).1 _),?_⟩,?_,?_⟩
  · change (∑ v : Sigma F, p v.1*d v.1 v.2) = 1
    rw [Fintype.sum_sigma]
    simpa only [← mul_sum,(fun i => (hd i).2),mul_one] using hp.2
  · rintro ⟨j,z⟩
    have diff (G : I → I → Prop) (x : I → ℝ) (u : I) :
        col (payoffEntry G 1) x u - col (payoffEntry G 0) x u =
          weight x (G u) - weight x (fun i => G i u) := by rw [col_entry,col_entry]; ring
    have h₁ := col_substitution ori H p d (fun i => (hd i).2) 1 j z
    have h₀ := col_substitution ori H p d (fun i => (hd i).2) 0 j z
    have h : weight m (substGraph A H ⟨j,z⟩) - weight m (fun i => substGraph A H i ⟨j,z⟩) =
        (weight p (A j) - weight p (fun i => A i j)) +
        p j*(weight (d j) (H j z) - weight (d j) (fun i => H j i z)) := by
      rw [← diff A p j]
      simp only [col_entry] at h₀ h₁ ⊢
      dsimp only [m]
      linarith only [h₀,h₁]
    linarith only [h,lose j,mul_nonneg (hp.1 j) (sub_nonneg.mpr (ld j z))]
  · rintro ⟨j,z⟩
    rw [show col (payoffEntry (substGraph A H) 0) m ⟨j,z⟩ = _ from
      col_substitution ori H p d (fun i => (hd i).2) 0 j z]
    exact add_nonneg (sey j) (mul_nonneg (hp.1 j) (sd j z))

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.law_of_commonFisher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_commonFisher

/-- info: 'LeanCH.Fisher.joint_deletion_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.joint_deletion_lift

/-- info: 'LeanCH.Fisher.commonFisher_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.commonFisher_substitution
