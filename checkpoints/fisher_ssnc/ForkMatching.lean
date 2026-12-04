import checkpoints.fisher_ssnc.FisherInduction

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem mate_rotation {A : I → I → Prop} (f : I → I) (inv : Function.Involutive f)
    (ori : ∀ i j, A i j → ¬ A j i)
    (hole : ∀ i, Missing A i (f i)) (unique : ∀ i j, Missing A i j → j = f i)
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u) :
    ∀ i j, A i j ↔ A j (f i) := by
  have flip (i j : I) (e : A i j) : A (f j) i := by
    by_contra h
    have a : i ≠ f j := fun eq => (hole j).2.2 (eq ▸ e)
    have b : ¬ A i (f j) := fun h' =>
      (fork i j (f j) e h' (hole j).1).elim (hole j).2.1 (hole j).2.2
    have same := unique i (f j) ⟨a,b,h⟩
    have ji := inv.injective same
    exact ori i j e (by simpa [ji] using e)

  have rot (i j : I) (h : A i j) : A j (f i) := by
    simpa only [show ∀ x, f (f x) = x from inv] using flip _ _ (flip _ _ (flip _ _ h))
  exact fun i j => ⟨rot i j, fun h => by simpa only [show ∀ x, f (f x) = x from inv] using rot _ _ (rot _ _ (rot _ _ h))⟩

/-- When every vertex has exactly one nonneighbor, the uniform density certifies all
Seymour columns. The possible source among the parents of a target uses the target's mate. -/
theorem commonFisher_noOutFork_perfect_matching [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i)
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u)
    (matching : ∀ i, ∃! j, Missing A i j) : CommonFisher A := by
  classical
  let f (i : I) := (matching i).choose
  have hole (i : I) : Missing A i (f i) := (matching i).choose_spec.1
  have unique (i j : I) (h : Missing A i j) : j = f i := (matching i).choose_spec.2 j h
  have inv : Function.Involutive f := fun i =>
    (unique (f i) i ⟨(hole i).1.symm,(hole i).2.2,(hole i).2.1⟩).symm
  have rot := mate_rotation f inv ori hole unique fork
  let p (_ : I) : ℝ := (Fintype.card I : ℝ)⁻¹
  have hp : p ∈ simplex := by
    refine ⟨fun _ => by dsimp [p]; positivity, ?_⟩
    simp [p, Fintype.card_ne_zero]
  have mass (P : I → Prop) : weight p P = (univ.filter P).card * (Fintype.card I : ℝ)⁻¹ := by
    calc
      _ = ∑ _i ∈ univ.filter P, (Fintype.card I : ℝ)⁻¹ := by simp only [p,weight,bit,mul_ite,mul_one,mul_zero,sum_filter]
      _ = _ := by simp
  have bound {P Q : I → Prop} (g : I → I) (maps : ∀ i, P i → Q (g i))
      (inj : ∀ i j, P i → P j → g i = g j → i = j) : weight p P ≤ weight p Q := by
    rw [mass,mass]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card_of_injOn (s := univ.filter P) (t := univ.filter Q) g
      (fun x hx => mem_filter.mpr ⟨mem_univ _,maps x (mem_filter.mp hx).2⟩)
      (fun x hx y hy => inj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  refine ⟨p,hp, fun z => bound f (fun i e => (rot i z).mp e)
    (fun _ _ _ _ eq => inv.injective eq),fun z => ?_⟩
  rw [col_entry]
  simp only [zero_mul,add_zero,sub_nonneg]
  let P (i : I) := A i z
  let covered (i : I) := ∃ j, P j ∧ A j i
  let g (i : I) := if covered i then f i else f z
  have back (i j : I) (e : A i j) : A (f j) i := by
    simpa only [show ∀ x, f (f x) = x from inv] using (rot _ _).mp ((rot _ _).mp ((rot _ _).mp e))
  have diff (i : I) (hi : P i) : i ≠ z := fun eq => by
    subst i
    exact ori _ _ hi hi
  apply bound g
  · intro i hi
    by_cases h : covered i
    · obtain ⟨j,hj,ji⟩ := h
      have e := (rot i z).mp hi
      rw [show g i = f i from by simp [g,show covered i from ⟨j,hj,ji⟩]]
      exact ⟨fun eq => by subst z; exact ori _ _ e e,ori _ _ e,j,back _ _ ji,hj⟩
    · rw [show g i = f z from by simp [g,h]]
      exact ⟨(hole z).1.symm,(hole z).2.2,i,back i z hi,hi⟩
  · intro i j hi hj eq
    by_cases ci : covered i <;> by_cases cj : covered j
    · exact inv.injective (by simpa [g,ci,cj] using eq)
    · exact ((diff _ hi) (inv.injective (by simpa [g,ci,cj] using eq))).elim
    · exact ((diff _ hj) (inv.injective (by simpa [g,ci,cj] using eq.symm))).elim
    · by_contra ne
      rcases fork (f z) i j (back i z hi) (back j z hj) ne with e|e
      · exact cj ⟨i,hi,e⟩
      · exact ci ⟨j,hj,e⟩

theorem law_noOutFork_perfect_matching [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i)
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u)
    (matching : ∀ i, ∃! j, Missing A i j) {c : ℝ} (hc : 0 ≤ c) : Law A c :=
  law_of_commonFisher (commonFisher_noOutFork_perfect_matching ori fork matching) hc

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.commonFisher_noOutFork_perfect_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.commonFisher_noOutFork_perfect_matching

/-- info: 'LeanCH.Fisher.law_noOutFork_perfect_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_noOutFork_perfect_matching
