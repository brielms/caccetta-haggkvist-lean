import checkpoints.fisher_ssnc.Substitution
import checkpoints.graph_classes_20261130.NoOutFork

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual
open Classical
noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I]

private theorem invariant_density (f : I → I) :
    ∃ p ∈ simplex, ∀ g : I → ℝ, (∑ u, p u * g (f u)) = ∑ u, p u * g u := by
  let M := fun u z => bit (f u = z) - bit (u = z)
  have good (w : I → ℝ) (_ : ∀ u, 0 ≤ w u) : ∃ u, 0 ≤ row M w u := by
    obtain ⟨u, _, hu⟩ := exists_min_image (univ : Finset I) w univ_nonempty
    refine ⟨u, ?_⟩
    simpa [row, M, bit, sub_mul, sum_sub_distrib, ite_mul] using hu (f u) (mem_univ _)
  obtain ⟨p,hp,h⟩ := (pointwise_iff_dual M).mp good
  have he (z : I) : col M p z = pushWeight f p z - p z := by
    simp [col, M, pushWeight, bit, mul_sub, mul_ite, sum_sub_distrib]
  have parts (z : I) : 0 ≤ pushWeight f p z - p z := he z ▸ h z
  have total : (∑ z, (pushWeight f p z - p z)) = 0 := by
    rw [sum_sub_distrib, (pushWeight_mem_simplex f hp).2, hp.2, sub_self]
  have fixed (z : I) : pushWeight f p z = p z := by
    have lo := single_le_sum (s := univ) (fun i _ => parts i) (mem_univ z)
    linarith only [lo,total,parts z]
  refine ⟨p,hp,fun g => ?_⟩
  have changeVar : (∑ y, pushWeight f p y * g y) = ∑ x, p x * g (f x) := by
    simp only [pushWeight, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp [ite_mul]
  simpa only [fixed] using changeVar.symm

omit [Nonempty I] in
/-- It suffices to select dominated successors on one nonempty invariant set.
The resulting density certifies even the columns outside that set. -/
theorem dual_of_dominated_orbit {J : Type*} [Fintype J] [Nonempty J]
    {A : I → I → Prop} (ori : ∀ x y, A x y → ¬ A y x) (v : J → I) (f : J → J)
    (edge : ∀ u, A (v u) (v (f u)))
    (last : ∀ u z, A (v u) z → z ≠ v (f u) → A z (v (f u))) :
    ∃ p ∈ simplex, Losing A p ∧ ∀ z, weight p (fun u => A u z) ≤ weight p (fun u => Second A u z) := by
  obtain ⟨d,hd,stationary⟩ := invariant_density f
  have changeVar (P : I → Prop) : weight (pushWeight v d) P = ∑ i, d i * bit (P (v i)) :=
    sum_push v d _
  have loop (x : I) : ¬ A x x := fun e => ori _ _ e e
  have second (i : J) (z : I) (e : A (v (f i)) z) : Second A (v i) z := by
    refine ⟨fun h => ori _ _ (edge i) (h ▸ e), ?_, v (f i), edge i, e⟩
    intro h
    exact ori _ _ e (last i z h (fun eq => loop _ (eq ▸ e)))
  refine ⟨pushWeight v d,pushWeight_mem_simplex v hd,fun z => ?_,fun z => ?_⟩
  · have bound (i : J) : bit (A (v i) z) ≤
        bit (A z (v (f i))) + bit (v (f i) = z) - bit (v i = z) := by
      by_cases hu : v i = z
      · subst z
        have hn : v (f i) ≠ v i := fun h => loop _ (by simpa only [h] using edge i)
        simp [bit,loop,edge,hn]
      · by_cases e : A (v i) z
        · by_cases h : v (f i) = z
          · simp [bit,e,hu,h,loop]
          · simp [bit,e,hu,h,last i z e (Ne.symm h)]
        · by_cases h : v (f i) = z <;> by_cases a : A z (v (f i)) <;> norm_num [bit,e,hu,h,a,loop]
    have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (bound i) (hd.1 i))
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at h
    rw [changeVar,changeVar]
    linarith only [h,stationary (fun i => bit (A z (v i))),stationary (fun i => bit (v i = z))]
  · rw [changeVar,changeVar,← stationary (fun i => bit (A (v i) z))]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hd.1 i)
    by_cases h : A (v (f i)) z
    · simp [bit,h,second i z h]
    · by_cases h' : Second A (v i) z <;> simp [bit,h,h']

/-- A deterministic choice of an out-neighbor beaten by every other out-neighbor
gives a stationary distribution satisfying both column inequalities. -/
theorem dual_of_dominated_successors {A : I → I → Prop} (ori : ∀ x y, A x y → ¬ A y x)
    (f : I → I) (edge : ∀ u, A u (f u))
    (last : ∀ u z, A u z → z ≠ f u → A z (f u)) :
    ∃ p ∈ simplex, Losing A p ∧ ∀ z, weight p (fun u => A u z) ≤ weight p (fun u => Second A u z) :=
  dual_of_dominated_orbit ori id f edge last

theorem law_of_dominated_head {A : I → I → Prop} (ori : ∀ x y, A x y → ¬ A y x)
    (heads : ∀ u, (∃ z, A u z) → ∃ t, A u t ∧ ∀ z, A u z → z ≠ t → A z t)
    {c : ℝ} (hc : 0 ≤ c) : Law A c := by
  by_cases all : ∀ u, ∃ z, A u z
  · choose f edge last using fun u => heads u (all u)
    obtain ⟨p,hp,hl,hs⟩ := dual_of_dominated_successors ori f edge last
    apply (law_iff_dual _ _).mpr
    refine ⟨p,hp,fun z => ?_⟩
    rw [col_entry]
    exact add_nonneg (sub_nonneg.mpr (hs z)) (mul_nonneg hc (sub_nonneg.mpr (hl z)))
  · push Not at all
    obtain ⟨s,hs⟩ := all
    intro w hw
    refine ⟨s, ?_⟩
    have hz : weight w (A s) = 0 := by simp [weight,bit,hs]
    rw [hz,mul_zero]
    have nn (P : I → Prop) : 0 ≤ weight w P := by
      apply sum_nonneg
      intro u _
      by_cases h : P u <;> simp [bit,h,hw]
    exact add_nonneg (nn _) (mul_nonneg hc (nn _))

open LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.OutFork in
/-- In a 3-free NoOutFork host every nonempty out-neighborhood has a dominated
head. This gives the two separate weighted laws on the original induced graph. -/
theorem law_of_noOutFork_three {D : CH.Digraph} {V : Finset ℕ} (hV : V.Nonempty)
    (hf : QFree D V 3) (fork : NoOutFork D V) {c : ℝ} (hc : 0 ≤ c) :
    Law (fun x y : V => D x y = true) c := by
  obtain ⟨a,ha⟩ := hV
  let : Nonempty V := ⟨⟨a,ha⟩⟩
  apply law_of_dominated_head (fun u v e r => digonfree hf (by decide) u.2 v.2 e r) _ hc
  intro u h
  obtain ⟨z,ez⟩ := h
  obtain ⟨t,ht,hs⟩ := LeanCH.BR.OutFork.exists_sink hf fork u.2 ⟨z,mem_outN.mpr ⟨z.2,ez⟩⟩
  obtain ⟨htV,ut⟩ := mem_outN.mp ht
  refine ⟨⟨t,htV⟩,ut,fun z e ne => ?_⟩
  exact (fork u u.2 z z.2 t htV (fun eq => ne (Subtype.ext eq)) e ut).resolve_right
    (hs z (mem_outN.mpr ⟨z.2,e⟩))

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.dual_of_dominated_successors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.dual_of_dominated_successors

/-- info: 'LeanCH.Fisher.law_of_dominated_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_dominated_head

/-- info: 'LeanCH.Fisher.law_of_noOutFork_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_noOutFork_three

/-- info: 'LeanCH.Fisher.dual_of_dominated_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.dual_of_dominated_orbit
