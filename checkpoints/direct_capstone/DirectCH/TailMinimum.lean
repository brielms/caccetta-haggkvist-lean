import checkpoints.direct_capstone.DirectCH.TailVariation

/-! # A compact minimization principle for lower degree tails -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Tail
variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
  {w : V → ℝ} {α : ℝ}

lemma clamp (irr : ∀ i, ¬ D i i) (ap : 0 ≤ α) (al : α ≤ 1)
    (nw : ∀ i, 0 ≤ w i) (tw : ∑ i, w i = 1) (t : ℝ) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, score D α w s ≤ score D α w t := by
  by_cases lt : t < 0
  · refine ⟨0, ⟨le_rfl,zero_le_one⟩,?_⟩
    have null : area D w 0 = 0 := by
      apply sum_eq_zero
      intro i _
      exact ite_eq_left (show 0 ≤ inLoad D w i from sum_nonneg fun j _ => nw j)
    have p : 0 ≤ area D w t := sum_nonneg fun i _ => quadHingeTerm_nonneg (nw i)
    unfold score
    linarith only [null,p,mul_nonpos_of_nonneg_of_nonpos ap lt.le]
  by_cases gt : 1 < t
  · refine ⟨1, ⟨zero_le_one,le_rfl⟩,?_⟩
    have le (i) : inLoad D w i + w i ≤ 1 := by
      have h := sum_le_sum_of_subset_of_nonneg (f := w)
        (subset_univ (insert i (inN D i))) (fun j _ _ => nw j)
      rw [sum_insert (by simp [mem_inN,irr i]),tw] at h
      rw [add_comm]
      exact h
    have eq : area D w t = area D w 1 + 2 * (t - 1) := by
      calc
        _ = area D w 1 + ∑ i, w i * (2 * (t - 1)) := by
          unfold area
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          rw [quadHingeTerm_eq_tail (nw i) ((le i).trans gt.le),
            quadHingeTerm_eq_tail (nw i) (le i)]
          ring
        _ = _ := by rw [← sum_mul,tw,one_mul]
    unfold score
    linarith only [eq,mul_nonneg (sub_nonneg.mpr al) (sub_nonneg.mpr gt.le)]
  exact ⟨t,⟨le_of_not_gt lt,le_of_not_gt gt⟩,le_rfl⟩

def domain (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

lemma compact (V : Type*) [Fintype V] : IsCompact (domain V) := by
  have eq : domain V = Set.Icc (0 : V → ℝ) 1 ∩ {w | ∑ i, w i = 1} := by
    ext w
    constructor
    · intro h
      refine ⟨⟨h.1,fun i => ?_⟩,h.2⟩
      exact (single_le_sum (s := univ) (f := w) (fun j _ => h.1 j) (mem_univ i)).trans h.2.le
    · intro h
      exact ⟨h.1.1,h.2⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ fun i _ =>
    continuous_apply i) continuous_const)

lemma cont (D : V → V → Prop) [DecidableRel D] (α : ℝ) :
    ContinuousOn (fun x : (V → ℝ) × ℝ => score D α x.1 x.2)
      (domain V ×ˢ Set.Icc (0 : ℝ) 1) := by
  let cut (i : V) (x : (V → ℝ) × ℝ) := qhCut D x.1 x.2 i
  let f (x : (V → ℝ) × ℝ) :=
    (∑ i, (2 * cut i x * (x.2 - inLoad D x.1 i) - (cut i x)^2)) - 2 * α * x.2
  have hig (i) : Continuous (fun x : (V → ℝ) × ℝ => inLoad D x.1 i) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst
  have hc (i) : Continuous (cut i) := ((continuous_apply i).comp continuous_fst).min
    (continuous_const.max (continuous_snd.sub (hig i)))
  have hf : Continuous f :=
    (continuous_finsetSum _ fun i _ => ((continuous_const.mul (hc i)).mul
      (continuous_snd.sub (hig i))).sub ((hc i).pow 2)).sub (continuous_const.mul continuous_snd)
  apply hf.continuousOn.congr
  intro x hx
  unfold score area f
  apply congrArg (fun y : ℝ => y - 2 * α * x.2)
  apply sum_congr rfl
  intro i _
  exact (quadHingeTerm_eq_min_max (τ := x.2) (o := inLoad D x.1 i) (hx.1.1 i)).symm

lemma minimum (irr : ∀ i, ¬D i i) (ap : 0 ≤ α) (al : α ≤ 1)
    (nw : ∀ i, 0 ≤ w i) (tw : ∑ i, w i = 1) :
    ∃ p s, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ Best D α p s := by
  obtain ⟨⟨p,s⟩,hp,best⟩ := ((compact V).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_isMinOn
      ⟨(w,0),⟨nw,tw⟩,le_rfl,zero_le_one⟩ (cont D α)
  refine ⟨p,s,hp.1.1,hp.1.2,?_⟩
  intro z u nn tot
  obtain ⟨r,hr,le⟩ := clamp irr ap al nn tot u
  exact le_trans (best (show (z,r) ∈ domain V ×ˢ Set.Icc (0:ℝ) 1 from
    ⟨⟨nn,tot⟩,hr⟩)) le

end Tail

end
end LeanCH.DirectCapstone.SquareLift
