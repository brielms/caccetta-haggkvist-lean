import checkpoints.fisher_ssnc.SeymourHomotopy

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section

/-- Add one vertex with sole parent u. Its successors are the other core
vertices that do not point to u. -/
def oneParentExtension {I : Type*} (A : I → I → Prop) (u : I) : Option I → Option I → Prop
  | some i, some j => A i j
  | some i, none => i = u
  | none, some j => j ≠ u ∧ ¬ A j u
  | none, none => False

private theorem oneParentExtension_triangle_free {I : Type*} {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (tri : ∀ i j k, A i j → A j k → ¬ A k i) (u : I) :
    let E := oneParentExtension A u
    (∀ i j, E i j → ¬ E j i) ∧ ∀ i j k, E i j → E j k → ¬ E k i := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp only [oneParentExtension] <;> first | apply ori | tauto
  · intro i j k
    cases i <;> cases j <;> cases k <;> simp only [oneParentExtension]
    all_goals first | apply tri | rintro h₁ h₂ h₃; subst_vars; tauto

/-- The same core density is an opposing pair of strategies of cost exactly
one throughout the homotopy. A regular core of order 3r+1 has m=r/(3r+1). -/
theorem oneParentExtension_mixed_saddle {I : Type*} [Fintype I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (tri : ∀ i j k, A i j → A j k → ¬ A k i)
    {p : I → ℝ} (hp : p ∈ simplex) {m : ℝ}
    (regular : ∀ i, weight p (A i) = m ∧ weight p (fun j => A j i) = m)
    (tight : ∀ i, p i + 3 * m = 1) (u : I) (small : p u ≤ m) {t : ℝ} (lo : 0 ≤ t) :
    let E := oneParentExtension A u
    let d := pushWeight some p
    (∀ i j, E i j → ¬ E j i) ∧ (∀ i j k, E i j → E j k → ¬ E k i) ∧
      d ∈ simplex ∧ ∀ z, mixedLoad E t d z ≤ 1 ∧ 1 ≤ mixedLoad (fun i j => E j i) t d z := by
  let d := pushWeight (@some I) p
  let E := oneParentExtension A u
  have wp (P : Option I → Prop) : weight d P = weight p (fun i => P (some i)) := sum_push _ _ _
  have single (i : I) : d (some i) = p i := by simp [d,pushWeight]
  have none : d .none = 0 := by simp [d,pushWeight]
  have parent : weight p (fun i => i = u) = p u := by simp [weight,bit,mul_ite]
  have exterior : weight p (fun i => i ≠ u ∧ ¬ A i u) = 2*m := by
    have piece (i : I) : p i*bit (i ≠ u ∧ ¬ A i u) + p i*bit (A i u) +
        p i*bit (i = u) = p i := by
      by_cases e : i = u
      · subst i
        simp [bit,show ¬ A u u from fun h => ori _ _ h h]
      · by_cases h : A i u <;> simp [e,h,bit]
    have h := sum_congr (s₁ := univ) rfl (fun i _ => piece i)
    simp only [sum_add_distrib,hp.2] at h
    change weight p (fun i => i ≠ u ∧ ¬ A i u) + weight p (fun i => A i u) + weight p (fun i => i = u) = 1 at h
    rw [parent,(regular u).2] at h
    linarith only [h,tight u]
  have graph := oneParentExtension_triangle_free ori tri u
  refine ⟨graph.1,graph.2,pushWeight_mem_simplex some hp,?_⟩
  intro z
  cases z with
  | some i =>
    change mixedLoad E t d (some i) ≤ 1 ∧ 1 ≤ mixedLoad (fun a b => E b a) t d (some i)
    simp only [mixedLoad,wp,single,E,oneParentExtension,(regular i).1,(regular i).2]
    constructor <;> linarith only [tight i]
  | none =>
    change mixedLoad E t d .none ≤ 1 ∧ 1 ≤ mixedLoad (fun a b => E b a) t d .none
    simp only [mixedLoad,none,wp,E,oneParentExtension,parent,exterior,zero_add]
    have mpos := (hp.1 u).trans small
    constructor <;> nlinarith only [tight u,small,mpos,mul_nonneg lo (sub_nonneg.mpr small),
      mul_nonneg lo mpos]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.oneParentExtension_mixed_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.oneParentExtension_mixed_saddle
