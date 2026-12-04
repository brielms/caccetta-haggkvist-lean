import checkpoints.fisher_ssnc.FisherObstructions
import checkpoints.fisher_ssnc.Substitution

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

/-- A positive density both averages the column costs to total mass and is the
unique normalized certificate. The unnormalized form composes across blocks. -/
structure MixedRigidity (A : I → I → Prop) (t : ℝ) (d : I → ℝ) : Prop where
  probability : d ∈ simplex
  positive : ∀ i, 0 < d i
  average : ∀ x, (∑ i, d i * mixedLoad A t x i) = ∑ i, x i
  tight : ∀ i, mixedLoad A t d i = 1
  unique : ∀ x, (∀ i, mixedLoad A t x i ≤ ∑ j, x j) → ∀ i, x i = (∑ j, x j) * d i

/-- Every feasible density on a rigid host has full support. -/
theorem full_support_of_mixedRigidity {A : I → I → Prop} {t : ℝ} {d p : I → ℝ}
    (rigid : MixedRigidity A t d) (hp : p ∈ simplex) (bound : ∀ i, mixedLoad A t p i ≤ 1) :
    p = d ∧ ∀ i, 0 < p i := by
  have eq : p = d := by
    funext i
    have h := rigid.unique p (fun j => (bound j).trans_eq hp.2.symm) i
    simpa only [hp.2,one_mul] using h
  exact ⟨eq,eq ▸ rigid.positive⟩

private theorem scale_load (A : I → I → Prop) (t s : ℝ) (d : I → ℝ) (i : I) :
    mixedLoad A t (fun j => s*d j) i = s*mixedLoad A t d i := by
  simp only [mixedLoad,weight,mul_assoc,← mul_sum]
  ring

/-- A substitution splits each load into its exterior contribution and its
internal load. The measure on a block can be arbitrary. -/
theorem mixedLoad_substitution {F : I → Type*} [∀ i, Fintype (F i)] {A : I → I → Prop}
    (loop : ∀ i, ¬ A i i) (H : ∀ i, F i → F i → Prop) (t : ℝ)
    (x : Sigma F → ℝ) (j : I) (z : F j) :
    let s := fun i => ∑ y, x ⟨i,y⟩
    mixedLoad (substGraph A H) t x ⟨j,z⟩ =
      mixedLoad A t s j - s j + mixedLoad (H j) t (fun y => x ⟨j,y⟩) z := by
  classical
  let s (i : I) := ∑ y, x ⟨i,y⟩
  have slice (P : Sigma F → Prop) (Q : I → Prop) (T : F j → Prop)
      (diag : ¬ Q j) (same : ∀ y, P ⟨j,y⟩ ↔ T y)
      (cross : ∀ i, i ≠ j → ∀ y, P ⟨i,y⟩ ↔ Q i) :
      weight x P = weight s Q + weight (fun y => x ⟨j,y⟩) T := by
    unfold weight
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i, (s i * bit (Q i) + if i=j then (∑ y, x ⟨j,y⟩ * bit (T y)) else 0) := by
        apply sum_congr rfl; intro i _
        by_cases h : i=j
        · subst i; simp [same,bit,diag]
        · simp only [cross i h,h,ite_false,add_zero,s,sum_mul]
      _ = _ := by simp [sum_add_distrib]
  have inn := slice (fun u => substGraph A H u ⟨j,z⟩) (fun i => A i j) (fun u => H j u z)
    (loop j) (fun _ => subst_same ..) (fun _ h _ => subst_cross A H h _ _)
  have out := slice (fun u => substGraph A H ⟨j,z⟩ u) (A j) (H j z)
    (loop j) (fun _ => subst_same ..) (fun _ h _ => subst_cross A H h.symm _ _)
  unfold mixedLoad
  rw [inn,out]
  dsimp only [s]
  ring

/-- Rigidity, hence impossibility of zero-extension from any proper child,
persists under arbitrary nonempty substitution of rigid blocks. -/
theorem mixedRigidity_substitution {F : I → Type*} [∀ i, Fintype (F i)] {A : I → I → Prop}
    (loop : ∀ i, ¬ A i i) (H : ∀ i, F i → F i → Prop) {t : ℝ}
    {d : I → ℝ} {q : ∀ i, F i → ℝ} (base : MixedRigidity A t d)
    (block : ∀ i, MixedRigidity (H i) t (q i)) :
    MixedRigidity (substGraph A H) t (fun v => d v.1*q v.1 v.2) := by
  let m (v : Sigma F) := d v.1*q v.1 v.2
  have totals (i : I) : (∑ y : F i, m ⟨i,y⟩) = d i := by
    simp only [m,← mul_sum,(block i).probability.2,mul_one]
  have avg (x : Sigma F → ℝ) (i : I) :
      (∑ y, q i y * mixedLoad (substGraph A H) t x ⟨i,y⟩) =
        mixedLoad A t (fun k => ∑ z, x ⟨k,z⟩) i := by
    simp only [mixedLoad_substitution loop,mul_add,sum_add_distrib,← sum_mul,
      (block i).probability.2,one_mul,(block i).average]
    ring
  refine ⟨⟨fun v => mul_nonneg (base.probability.1 _) ((block _).probability.1 _),?_⟩,
    fun v => mul_pos (base.positive _) ((block _).positive _),?_,?_,?_⟩
  · change (∑ v, m v) = 1
    rw [Fintype.sum_sigma]; simpa only [totals] using base.probability.2
  · intro x
    rw [Fintype.sum_sigma,Fintype.sum_sigma (f := x)]
    simpa only [mul_assoc,← mul_sum,avg] using base.average (fun i => ∑ y, x ⟨i,y⟩)
  · rintro ⟨i,y⟩
    change mixedLoad (substGraph A H) t m ⟨i,y⟩ = 1
    rw [mixedLoad_substitution loop]
    simp only [totals,m,scale_load,base.tight,(block i).tight]
    ring
  · intro x bounds
    let s (i : I) := ∑ y, x ⟨i,y⟩
    let T := ∑ i, s i
    have sumx : (∑ v, x v) = T := Fintype.sum_sigma x
    have projected (i : I) : mixedLoad A t s i ≤ T := by
      rw [← avg x i]
      calc
        _ ≤ ∑ y, q i y * T := sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left ((bounds ⟨i,y⟩).trans_eq sumx) ((block i).probability.1 _))
        _ = _ := by rw [← sum_mul,(block i).probability.2,one_mul]
    have mass (i : I) : s i = T*d i := base.unique s projected i
    have eq : s = fun i => T*d i := funext mass
    have equal (i : I) : mixedLoad A t s i = T := by rw [eq,scale_load,base.tight,mul_one]
    rintro ⟨i,y⟩
    have h (z : F i) : mixedLoad (H i) t (fun k => x ⟨i,k⟩) z ≤ s i := by
      have b := bounds ⟨i,z⟩
      rw [mixedLoad_substitution loop,sumx] at b
      change mixedLoad A t s i - s i + _ ≤ T at b
      linarith only [b,equal i]
    rw [sumx,(block i).unique _ h y]
    change s i * q i y = _
    rw [mass,mul_assoc]

/-- A singleton block leaves the enclosing four-cycle weights unchanged. -/
theorem singleton_mixedRigidity (t : ℝ) : MixedRigidity (fun _ _ : Unit => False) t (fun _ => 1) := by
  constructor <;> simp [simplex,mixedLoad,weight,bit]

/-- The uniform density is the unique feasible density on the directed
four-cycle for every real parameter. -/
theorem fourCycle_mixedRigidity (t : ℝ) :
    MixedRigidity fourCycleArc t (fun _ => 1/4) := by
  have eval (x : Fin 4 → ℝ) (i : Fin 4) :
      mixedLoad fourCycleArc t x i = x i + (2+t)*x (i-1) + (1-t)*x (i+1) := by
    have pred : ∀ j : Fin 4, fourCycleArc j i ↔ j=i-1 := by
      intro j; unfold fourCycleArc
      exact eq_comm.trans eq_sub_iff_add_eq.symm
    have inn : weight x (fun j => fourCycleArc j i) = x (i-1) := by
      simp only [weight,pred]; simp [bit,mul_ite]
    have out : weight x (fourCycleArc i) = x (i+1) := by
      change weight x (fun j => j=i+1) = _
      simp [weight,bit,mul_ite]
    rw [mixedLoad,inn,out]
  refine ⟨⟨fun _ => by norm_num,by norm_num [Fin.sum_univ_four]⟩,fun _ => by norm_num,?_,?_,?_⟩
  · intro x
    simp only [Fin.sum_univ_four,eval]
    change (1/4)*(x 0+(2+t)*x 3+(1-t)*x 1)+(1/4)*(x 1+(2+t)*x 0+(1-t)*x 2)+
      (1/4)*(x 2+(2+t)*x 1+(1-t)*x 3)+(1/4)*(x 3+(2+t)*x 2+(1-t)*x 0) = _
    ring
  · intro i; rw [eval]; ring
  · intro x b
    let n := ∑ j, x j
    have total : x 0+x 1+x 2+x 3=n := (Fin.sum_univ_four x).symm
    have rr (i : Fin 4) : x i+(2+t)*x (i-1)+(1-t)*x (i+1) ≤ n := eval x i ▸ b i
    have r0 : x 0+(2+t)*x 3+(1-t)*x 1 ≤ n := rr 0
    have r1 : x 1+(2+t)*x 0+(1-t)*x 2 ≤ n := rr 1
    have r2 : x 2+(2+t)*x 1+(1-t)*x 3 ≤ n := rr 2
    have r3 : x 3+(2+t)*x 2+(1-t)*x 0 ≤ n := rr 3
    have E0 : x 0+(2+t)*x 3+(1-t)*x 1=n := by nlinarith only [total,r0,r1,r2,r3]
    have E1 : x 1+(2+t)*x 0+(1-t)*x 2=n := by nlinarith only [total,r0,r1,r2,r3]
    have E2 : x 2+(2+t)*x 1+(1-t)*x 3=n := by nlinarith only [total,r0,r1,r2,r3]
    have E3 : x 3+(2+t)*x 2+(1-t)*x 0=n := by nlinarith only [total,r0,r1,r2,r3]
    let k := 1+2*t
    have a : x 0-x 2=k*(x 1-x 3) := by dsimp [k]; linarith only [E0,E2]
    have b' : x 1-x 3= -k*(x 0-x 2) := by dsimp [k]; linarith only [E1,E3]
    have zero : (1+k^2)*(x 1-x 3)=0 := by linear_combination (norm := ring) b'-k*a
    have diff := (mul_eq_zero.mp zero).resolve_left (by nlinarith only [sq_nonneg k])
    rw [diff,mul_zero] at a
    have ev := sub_eq_zero.mp a
    have od := sub_eq_zero.mp diff
    intro i
    change x i=n*(1/4)
    rw [od] at E0
    have even : x 0=n*(1/4) := by linarith only [E0,total,ev,od]
    have odd : x 1=n*(1/4) := by linarith only [total,ev,od,even]
    fin_cases i
    · exact even
    · exact odd
    · exact ev ▸ even
    · exact od ▸ odd

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.singleton_mixedRigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.singleton_mixedRigidity


/-- info: 'LeanCH.Fisher.full_support_of_mixedRigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.full_support_of_mixedRigidity

/-- info: 'LeanCH.Fisher.mixedLoad_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixedLoad_substitution

/-- info: 'LeanCH.Fisher.mixedRigidity_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixedRigidity_substitution

/-- info: 'LeanCH.Fisher.fourCycle_mixedRigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.fourCycle_mixedRigidity
